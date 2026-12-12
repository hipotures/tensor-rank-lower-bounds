//! Read-only structural closure accounting. Never used to certify a target.
use crate::types::{RecubeTreeEdge, TargetState};
use serde_json::{json, Value};
use std::collections::{HashMap, HashSet};
use std::path::Path;

fn pairwise_disjoint(cubes: &[Vec<i32>]) -> bool {
    cubes.iter().enumerate().all(|(i, a)| {
        cubes.iter().skip(i + 1).all(|b| {
            a.iter()
                .any(|lit| lit.checked_neg().map(|n| b.contains(&n)).unwrap_or(false))
        })
    })
}

#[derive(Default, Clone, Copy)]
struct Progress {
    weight: f64,
    closed: bool,
}

fn visit(
    tag: &str,
    edges: &HashMap<String, RecubeTreeEdge>,
    verified: &HashSet<&str>,
    active: &mut HashSet<String>,
    depth: usize,
) -> Result<Progress, &'static str> {
    if depth > 128 || !active.insert(tag.to_string()) {
        return Err("cyclic_or_overdeep");
    }
    let result = if verified.contains(tag) {
        if edges.contains_key(tag) {
            return Err("split_and_verified");
        }
        Progress {
            weight: 1.0,
            closed: true,
        }
    } else if let Some(e) = edges.get(tag) {
        let mut sum = 0.0;
        let mut all = true;
        for child in &e.child_tags {
            let progress = visit(child, edges, verified, active, depth + 1)?;
            all &= progress.closed;
            sum += progress.weight;
        }
        if !verified.contains(e.ref_tag.as_str()) {
            Progress::default()
        } else if all {
            Progress {
                weight: 1.0,
                closed: true,
            }
        } else if pairwise_disjoint(&e.cubes) {
            // Rounding near one must never certify a missing descendant.
            Progress {
                weight: (sum / e.n_cubes as f64).min(1.0 - f64::EPSILON),
                closed: false,
            }
        } else {
            Progress::default()
        }
    } else {
        Progress::default()
    };
    // This set spans all roots. A second visit is a cycle or shared credit.
    Ok(result)
}

pub fn summarize(run_dir: &Path, target: &TargetState) -> Value {
    let path = run_dir.join(format!("recube_trees_{}.jsonl", target.target_id));
    let mut edges: HashMap<String, RecubeTreeEdge> = HashMap::new();
    let mut invalid = HashSet::new();
    let mut children = HashSet::new();
    let mut refs = HashSet::new();
    let mut malformed = 0usize;
    match std::fs::read_to_string(path) {
        Ok(content) => {
            for line in content.lines().filter(|l| !l.trim().is_empty()) {
                let Ok(e) = serde_json::from_str::<RecubeTreeEdge>(line) else {
                    malformed += 1;
                    continue;
                };
                if !crate::recovery::valid_shape(&e) || e.branch_id >= target.n_base_branches {
                    malformed += 1;
                    continue;
                }
                if edges.contains_key(&e.parent_tag)
                    || e.child_tags
                        .iter()
                        .chain([&e.ref_tag])
                        .any(|t| !children.insert(t.clone()))
                {
                    invalid.insert(e.parent_tag.clone());
                }
                refs.insert(e.ref_tag.clone());
                edges.insert(e.parent_tag.clone(), e);
            }
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
        Err(_) => return json!({"available": false, "reason": "tree_read_error"}),
    }
    if target.n_base_branches == 0
        || malformed > 0
        || !invalid.is_empty()
        || refs.iter().any(|tag| edges.contains_key(tag))
    {
        return json!({"available":false,"reason":"invalid_tree","malformed_edges":malformed,
            "conflicting_parents":invalid.len()});
    }
    let verified: HashSet<&str> = target.verified_tags.iter().map(String::as_str).collect();
    if verified.len() != target.verified_tags.len() {
        return json!({"available":false,"reason":"duplicate_verified"});
    }
    let mut reached = HashSet::new();
    let mut closed = 0usize;
    let mut total_weight = 0.0;
    for bid in 0..target.n_base_branches {
        let root = format!("{}_b{:03}", target.target_id, bid);
        if children.contains(&root) {
            return json!({"available":false,"reason":"root_reused"});
        }
        let progress = match visit(&root, &edges, &verified, &mut reached, 0) {
            Ok(p) => p,
            Err(reason) => return json!({"available":false,"reason":reason}),
        };
        closed += usize::from(progress.closed);
        total_weight += progress.weight;
    }
    if edges.keys().any(|tag| !reached.contains(tag)) {
        return json!({"available":false,"reason":"unreachable_split"});
    }
    let cpu_h = target.total_cpu_sec / 3600.0;
    let imported = target.imported_verified_count > 0 || target.imported_from.is_some();
    json!({
        "available": target.n_base_branches > 0,
        "metric": "structural_equal_child_weight_v1",
        "roots": target.n_base_branches,
        "closed_roots": closed,
        "closed_weight": total_weight,
        "closed_fraction": if target.n_base_branches > 0 {
            Some(total_weight / target.n_base_branches as f64)
        } else { None },
        "closed_weight_per_cpu_h": if cpu_h > 0.0 && !imported {
            Some(total_weight / cpu_h)
        } else { None },
        "malformed_edges": malformed,
        "conflicting_parents": invalid.len(),
        "imported_history": imported,
        "advisory_only": true,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fs;
    #[test]
    fn disjointness_requires_opposite_literals() {
        assert!(pairwise_disjoint(&[vec![1], vec![-1]]));
        assert!(!pairwise_disjoint(&[vec![1], vec![2]]));
    }
    #[test]
    fn coverage_and_children_required_for_closure() {
        let edge = RecubeTreeEdge {
            parent_tag: "p".into(),
            branch_id: 0,
            rec_level: 0,
            next_level: Some(1),
            reason: None,
            used_fallback_cubes: None,
            ref_tag: "r".into(),
            child_tags: vec!["a".into(), "b".into()],
            n_cubes: 2,
            cubes: vec![vec![1], vec![-1]],
            cuber: None,
            ts: None,
        };
        let edges = HashMap::from([("p".into(), edge)]);
        let w = |tags: &[&str]| {
            visit(
                "p",
                &edges,
                &tags.iter().copied().collect(),
                &mut HashSet::new(),
                0,
            )
            .unwrap()
            .weight
        };
        assert_eq!(w(&["a", "b"]), 0.0);
        assert_eq!(w(&["a", "r"]), 0.5);
        assert_eq!(w(&["a", "b", "r"]), 1.0);
    }

    #[test]
    fn corrupted_and_overlapping_partitions() {
        let scratch = crate::storage::Scratch::new(&std::env::temp_dir()).unwrap();
        let log = scratch.0.join("recube_trees_t.jsonl");
        let mut target: TargetState = serde_json::from_value(json!({
            "target_id":"t","n_base_branches":1,"status":"ACTIVE","q":2,"core_rank":1,
            "peel_cost":0,"implied_full_lb_if_unsat":2,"core_dims":[1,1,1],"mode_perm":[0,1,2],
            "aut_meta":{},"total_cpu_sec":3600.0,"verified_tags":["r","a"]
        }))
        .unwrap();
        let measure = |t: &TargetState| summarize(&scratch.0, t);
        assert_eq!(measure(&target)["closed_roots"], 0);
        let mut e = json!({"parent_tag":"t_b000","ref_tag":"r","rec_level":0,"branch_id":0,
            "child_tags":["a","b"],"n_cubes":2,"cubes":[[1],[2]]});
        let write = |v: &Value| fs::write(&log, format!("{v}\n")).unwrap();
        write(&e);
        assert_eq!(measure(&target)["closed_weight"], 0.0);
        target.verified_tags.push("b".into());
        assert_eq!(measure(&target)["closed_roots"], 1);
        target.verified_tags.pop();
        e["cubes"] = json!([[1], [-1]]);
        write(&e);
        assert_eq!(measure(&target)["closed_weight_per_cpu_h"], 0.5);
        target.imported_from = Some("previous".to_string());
        assert!(measure(&target)["closed_weight_per_cpu_h"].is_null());
        crate::types::append_jsonl(&log, &e).unwrap();
        assert_eq!(measure(&target)["available"], false);
        for bad in [
            json!({"n_cubes":0}),
            json!({"ref_tag":"a"}),
            json!({"child_tags":["a","t_b000"]}),
            json!({"cubes":[[1,-1],[2]]}),
            json!({"cubes":[[],[1]]}),
        ] {
            let mut item = e.clone();
            item.as_object_mut()
                .unwrap()
                .extend(bad.as_object().unwrap().clone());
            write(&item);
            assert_eq!(measure(&target)["available"], false);
        }
        let detached = json!({"parent_tag":"orphan","ref_tag":"r1","rec_level":0,"branch_id":0,
            "child_tags":["left","right"],"n_cubes":2,"cubes":[[1],[-1]]});
        write(&detached);
        assert_eq!(measure(&target)["available"], false);
        crate::types::append_jsonl(&log, &json!({"parent_tag":"left","ref_tag":"r2",
            "rec_level":1,"branch_id":0,"child_tags":["orphan","z"],"n_cubes":2,"cubes":[[1],[-1]]})).unwrap();
        assert_eq!(measure(&target)["available"], false);
        fs::write(log, "not json").unwrap();
        assert!(measure(&target)["closed_fraction"].is_null());
    }
}

#[test]
#[ignore = "requires a private run copy"]
fn measure_snapshot_cost() {
    use crate::types::CampaignState;
    let dir = std::path::PathBuf::from(std::env::var("FRONTIER_COPY").unwrap());
    let state: CampaignState =
        serde_json::from_slice(&std::fs::read(dir.join("state.json")).unwrap()).unwrap();
    let target = &state.targets[&state.target_order[0]];
    let mut progress = Value::Null;
    let start = std::time::Instant::now();
    for _ in 0..50 {
        progress = summarize(&dir, target);
        assert_eq!(progress["available"], true);
    }
    let ms = start.elapsed().as_secs_f64() * 20.;
    println!(
        "SNAPSHOT {}",
        json!({"target":target.target_id,"avg_ms":ms,"iterations":50,"summary":progress})
    );
}
