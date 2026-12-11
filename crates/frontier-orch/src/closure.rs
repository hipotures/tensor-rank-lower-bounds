//! Read-only structural closure accounting. Never used to certify a target.
use crate::types::{RecubeTreeEdge, TargetState};
use serde_json::{json, Value};
use std::collections::{HashMap, HashSet};
use std::path::Path;

fn pairwise_disjoint(cubes: &[Vec<i32>]) -> bool {
    cubes.iter().enumerate().all(|(i, a)| {
        cubes.iter().skip(i + 1).all(|b| {
            a.iter().any(|lit| lit.checked_neg().map(|n| b.contains(&n)).unwrap_or(false))
        })
    })
}

fn weight(
    tag: &str,
    edges: &HashMap<String, RecubeTreeEdge>,
    verified: &HashSet<&str>,
    active: &mut HashSet<String>,
    depth: usize,
) -> f64 {
    if depth > 128 || !active.insert(tag.to_string()) {
        return 0.0;
    }
    let result = if verified.contains(tag) {
        1.0
    } else if let Some(e) = edges.get(tag) {
        if !verified.contains(e.ref_tag.as_str()) || e.child_tags.is_empty()
            || e.n_cubes != e.child_tags.len() || e.cubes.len() != e.child_tags.len()
            || e.child_tags.iter().collect::<HashSet<_>>().len() != e.child_tags.len()
        {
            0.0
        } else {
            let weights: Vec<f64> = e.child_tags.iter()
                .map(|child| weight(child, edges, verified, active, depth + 1))
                .collect();
            if weights.iter().all(|&w| w == 1.0) {
                1.0
            } else if pairwise_disjoint(&e.cubes) {
                weights.iter().sum::<f64>() / weights.len() as f64
            } else {
                0.0
            }
        }
    } else {
        0.0
    };
    active.remove(tag);
    result
}

pub fn summarize(run_dir: &Path, target: &TargetState) -> Value {
    let path = run_dir.join(format!("recube_trees_{}.jsonl", target.target_id));
    let mut edges: HashMap<String, RecubeTreeEdge> = HashMap::new();
    let mut invalid = HashSet::new();
    let mut malformed = 0usize;
    match std::fs::read_to_string(path) {
        Ok(content) => {
            for line in content.lines().filter(|l| !l.trim().is_empty()) {
                let Ok(e) = serde_json::from_str::<RecubeTreeEdge>(line) else {
                    malformed += 1;
                    continue;
                };
                if let Some(old) = edges.get(&e.parent_tag) {
                    if old.child_tags != e.child_tags || old.ref_tag != e.ref_tag || old.cubes != e.cubes {
                        invalid.insert(e.parent_tag.clone());
                    }
                }
                edges.insert(e.parent_tag.clone(), e);
            }
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
        Err(_) => return json!({"available": false, "reason": "tree_read_error"}),
    }
    for tag in &invalid {
        edges.remove(tag);
    }
    let verified: HashSet<&str> = target.verified_tags.iter().map(String::as_str).collect();
    let mut closed = 0usize;
    let mut total_weight = 0.0;
    for bid in 0..target.n_base_branches {
        let root = format!("{}_b{:03}", target.target_id, bid);
        let w = weight(&root, &edges, &verified, &mut HashSet::new(), 0);
        closed += usize::from(w == 1.0);
        total_weight += w;
    }
    let cpu_h = target.total_cpu_sec / 3600.0;
    json!({
        "available": target.n_base_branches > 0,
        "metric": "structural_equal_child_weight_v1",
        "roots": target.n_base_branches,
        "closed_roots": closed,
        "closed_weight": total_weight,
        "closed_fraction": if target.n_base_branches > 0 {
            Some(total_weight / target.n_base_branches as f64)
        } else { None },
        "closed_weight_per_cpu_h": if cpu_h > 0.0 && target.imported_verified_count == 0 {
            Some(total_weight / cpu_h)
        } else { None },
        "malformed_edges": malformed,
        "conflicting_parents": invalid.len(),
        "imported_history": target.imported_verified_count > 0,
        "advisory_only": true,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn disjointness_requires_opposite_literals() {
        assert!(pairwise_disjoint(&[vec![1], vec![-1]]));
        assert!(!pairwise_disjoint(&[vec![1], vec![2]]));
    }
    #[test]
    fn coverage_and_children_required_for_closure() {
        let edge = RecubeTreeEdge {
            parent_tag: "p".into(), branch_id: 0, rec_level: 0, next_level: Some(1),
            reason: None, used_fallback_cubes: None, ref_tag: "r".into(),
            child_tags: vec!["a".into(), "b".into()], n_cubes: 2,
            cubes: vec![vec![1], vec![-1]], cuber: None, ts: None,
        };
        let edges = HashMap::from([("p".into(), edge)]);
        let w = |tags: &[&str]| weight("p", &edges, &tags.iter().copied().collect(), &mut HashSet::new(), 0);
        assert_eq!(w(&["a", "b"]), 0.0);
        assert_eq!(w(&["a", "r"]), 0.5);
        assert_eq!(w(&["a", "b", "r"]), 1.0);
    }
}
