//! Replay durable proof and split records that are newer than a checkpoint.
//! A split replaces its pending parent even when its coverage proof was interrupted.
use crate::types::{LeafSpec, RecubeTreeEdge, TargetState, VerifiedRecord};
use serde::de::DeserializeOwned;
use std::collections::{HashMap, HashSet};
use std::fs;
use std::path::Path;

fn records<T: DeserializeOwned>(path: &Path) -> Result<Vec<T>, String> {
    let raw = match fs::read_to_string(path) {
        Ok(s) => s,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(Vec::new()),
        Err(e) => return Err(format!("{}: {e}", path.display())),
    };
    if !raw.is_empty() && !raw.ends_with('\n') {
        return Err(format!(
            "Incomplete append in {}. Preserve the log and recover the last row before resuming.",
            path.display()
        ));
    }
    raw.lines()
        .enumerate()
        .filter(|(_, l)| !l.trim().is_empty())
        .map(|(i, l)| {
            serde_json::from_str(l).map_err(|e| format!("{}:{}: {e}", path.display(), i + 1))
        })
        .collect()
}

pub fn valid_shape(e: &RecubeTreeEdge) -> bool {
    e.n_cubes >= 2
        && e.n_cubes == e.child_tags.len()
        && e.cubes.len() == e.n_cubes
        && !e.ref_tag.is_empty()
        && e.ref_tag != e.parent_tag
        && e.child_tags
            .iter()
            .all(|t| !t.is_empty() && *t != e.parent_tag && *t != e.ref_tag)
        && e.child_tags.iter().collect::<HashSet<_>>().len() == e.n_cubes
        && valid_cubes(&e.cubes, i32::MAX as usize)
}

pub fn valid_cubes(cubes: &[Vec<i32>], n_vars: usize) -> bool {
    cubes.len() >= 2
        && cubes.iter().all(|c| {
            !c.is_empty()
                && c.iter()
                    .all(|&l| l != 0 && l.unsigned_abs() as usize <= n_vars)
                && c.iter()
                    .map(|l| l.unsigned_abs())
                    .collect::<HashSet<_>>()
                    .len()
                    == c.len()
        })
}

#[test]
fn no_empty_or_auxiliary_split() {
    assert!(valid_cubes(&[vec![1], vec![-1]], 1));
    assert!(!valid_cubes(&[], 2));
    assert!(!valid_cubes(&[vec![1]], 2));
    for cube in [vec![], vec![0], vec![i32::MIN], vec![-3], vec![1, -1]] {
        assert!(!valid_cubes(&[vec![1], cube], 2));
    }
}

fn valid_record(tm: &TargetState, rec: &VerifiedRecord) -> bool {
    use crate::cnf::{
        AUTO_ENCODING, F3_SYMBOLIC_ENCODING, F3_SYMBOLIC_V2_ENCODING, KG3_ENCODING, KG3_TARGET,
        SYMBOLIC_ENCODING, SYMBOLIC_V2_ENCODING, SYMBOLIC_V3_ENCODING, SYMBOLIC_V4_ENCODING,
    };
    let eligible = !rec.is_refutation && tm.q == 2;
    let encoding_ok = match rec.cnf_encoding.as_deref() {
        None => true,
        Some(KG3_ENCODING) => {
            eligible && tm.target_id == KG3_TARGET && rec.assume_minimal != Some(false)
        }
        Some(
            SYMBOLIC_ENCODING | SYMBOLIC_V2_ENCODING | SYMBOLIC_V3_ENCODING | SYMBOLIC_V4_ENCODING
            | AUTO_ENCODING,
        ) => eligible,
        Some(F3_SYMBOLIC_ENCODING | F3_SYMBOLIC_V2_ENCODING) => !rec.is_refutation && tm.q == 3,
        _ => false,
    };
    encoding_ok
        && rec.lrat_verified
        && rec.raw_lrat_sha256.len() == 64
        && rec.raw_lrat_sha256.bytes().all(|b| b.is_ascii_hexdigit())
        && rec.branch_id < tm.n_base_branches
}

// An empty work queue is insufficient evidence of native target closure.
// Walk from every base branch and require exact proof roles, including each
// coverage refutation. Historical imports use their separate trusted checkpoint.
pub fn check_complete(dir: &Path, tm: &TargetState) -> Result<(), String> {
    if tm.imported_from.is_some() || tm.imported_verified_count > 0 {
        return Ok(());
    }
    let tid = &tm.target_id;
    let mut verified = HashMap::new();
    for rec in records::<VerifiedRecord>(&dir.join(format!("verified_{tid}.jsonl")))? {
        if !valid_record(tm, &rec)
            || verified
                .insert(rec.branch_tag, (rec.branch_id, rec.is_refutation))
                .is_some()
        {
            return Err(format!("Invalid final proof journal for {tid}"));
        }
    }
    let mut splits = HashMap::new();
    for edge in records::<RecubeTreeEdge>(&dir.join(format!("recube_trees_{tid}.jsonl")))? {
        if !valid_shape(&edge) || splits.insert(edge.parent_tag.clone(), edge).is_some() {
            return Err(format!("Invalid final tree for {tid}"));
        }
    }
    let mut queue: Vec<_> = (0..tm.n_base_branches)
        .map(|id| (format!("{tid}_b{id:03}"), id, false))
        .collect();
    if queue.is_empty()
        || verified.len() != tm.verified_tags.len()
        || tm.verified_tags.iter().any(|t| !verified.contains_key(t))
    {
        return Err(format!("Final checkpoint mismatch for {tid}"));
    }
    while let Some((tag, bid, coverage)) = queue.pop() {
        if let Some(role) = verified.remove(&tag) {
            if role != (bid, coverage) {
                return Err(format!("Incorrect proof role for {tag}"));
            }
        } else {
            let edge = splits
                .remove(&tag)
                .ok_or_else(|| format!("Missing final proof for {tag}"))?;
            if coverage || edge.branch_id != bid {
                return Err(format!("Incorrect split role for {tag}"));
            }
            queue.push((edge.ref_tag, bid, true));
            queue.extend(edge.child_tags.into_iter().map(|t| (t, bid, false)));
        }
    }
    if !verified.is_empty() || !splits.is_empty() {
        return Err(format!("Detached final records for {tid}"));
    }
    Ok(())
}

pub fn reconcile(dir: &Path, tm: &mut TargetState) -> Result<HashSet<String>, String> {
    let tid = tm.target_id.clone();
    let mut verified: HashSet<_> = tm.verified_tags.iter().cloned().collect();
    let mut seen = HashSet::new();
    let mut recovered = HashSet::new();
    let path = dir.join(format!("verified_{tid}.jsonl"));
    for rec in records::<VerifiedRecord>(&path)? {
        let valid = valid_record(tm, &rec);
        let tag = rec.branch_tag;
        if !valid || !seen.insert(tag.clone()) {
            return Err(format!("Invalid or duplicate proof record: {tag}"));
        }
        if verified.insert(tag.clone()) {
            recovered.insert(tag.clone());
            tm.verified_tags.push(tag);
            tm.new_verified_count += 1;
            tm.lrat_zst_bytes += rec.lrat_zst_bytes;
            tm.total_conflicts += rec.conflicts;
            tm.total_cpu_sec += rec.cpu_sec;
        }
    }
    if verified.len() != tm.verified_tags.len()
        || (tm.imported_from.is_none() && tm.imported_verified_count == 0 && verified != seen)
    {
        return Err(format!(
            "Missing or duplicate checkpoint proof tags for {tid}"
        ));
    }
    if tm.status == "SAT" || tm.status == "UNSAT_LRAT" {
        return Ok(verified);
    }
    let mut edges = HashMap::new();
    let mut children = HashSet::new();
    for edge in records::<RecubeTreeEdge>(&dir.join(format!("recube_trees_{tid}.jsonl")))? {
        if edge.branch_id >= tm.n_base_branches
            || !valid_shape(&edge)
            || edges.contains_key(&edge.parent_tag)
            || verified.contains(&edge.parent_tag)
            || edge
                .child_tags
                .iter()
                .chain([&edge.ref_tag])
                .any(|t| !children.insert(t.clone()))
        {
            return Err(format!("Invalid or conflicting split: {}", edge.parent_tag));
        }
        edges.insert(edge.parent_tag.clone(), edge);
    }
    let mut queue = std::mem::take(&mut tm.pending_specs);
    let mut pending = HashSet::new();
    while let Some(spec) = queue.pop() {
        let tag = &spec.branch_tag;
        if !pending.insert(tag.clone()) {
            return Err(format!("Duplicate or cyclic pending node: {tag}"));
        }
        if verified.contains(tag) {
            recovered.remove(tag);
            continue;
        }
        let Some(edge) = edges.get(tag) else {
            tm.pending_specs.push(spec);
            continue;
        };
        if spec.is_refutation
            || edge.branch_id != spec.branch_id
            || edge.rec_level != spec.rec_level
        {
            return Err(format!("Inconsistent split for {tag}"));
        }
        let level = edge.next_level.unwrap_or(spec.rec_level + 1);
        queue.push(LeafSpec {
            branch_tag: edge.ref_tag.clone(),
            is_refutation: true,
            refute_cubes: edge.cubes.clone(),
            rec_level: level,
            ..spec.clone()
        });
        for (child, cube) in edge.child_tags.iter().zip(&edge.cubes) {
            let mut lits = spec.cube_lits.clone();
            lits.extend(cube);
            queue.push(LeafSpec {
                branch_tag: child.clone(),
                rec_level: level,
                cube_lits: lits,
                ..spec.clone()
            });
        }
        tm.recubed_count += 1;
    }
    tm.hard_timeout_specs.retain(|spec| {
        recovered.remove(&spec.branch_tag);
        !verified.contains(&spec.branch_tag)
    });
    tm.hard_timeout_count = tm.hard_timeout_specs.len();
    if let Some(tag) = recovered.iter().next() {
        return Err(format!("Proof outside checkpoint frontier: {tag}"));
    }
    Ok(verified)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::types::append_jsonl;
    use serde_json::json;

    #[test]
    fn native_closure_requires_journal_and_proof_roles() {
        let scratch = crate::storage::Scratch::new(&std::env::temp_dir()).unwrap();
        let dir = &scratch.0;
        let mut tm: TargetState = serde_json::from_value(json!({
            "target_id":"t","n_base_branches":1,"status":"ACTIVE","q":2,"core_rank":1,
            "peel_cost":0,"implied_full_lb_if_unsat":2,"core_dims":[1,1,1],
            "mode_perm":[0,1,2],"aut_meta":{},"verified_tags":["t_b000"]
        }))
        .unwrap();
        assert!(check_complete(dir, &tm).is_err());
        assert!(reconcile(dir, &mut tm).is_err());
        let log = dir.join("verified_t.jsonl");
        let mut proof = json!({"branch_tag":"t_b000","branch_id":0,"is_refutation":false,
                  "lrat_verified":true,"raw_lrat_sha256":"a".repeat(64)});
        append_jsonl(&log, &proof).unwrap();
        check_complete(dir, &tm).unwrap();
        for patch in [
            json!({"is_refutation":true}),
            json!({"cnf_encoding":"future"}),
        ] {
            proof
                .as_object_mut()
                .unwrap()
                .extend(patch.as_object().unwrap().clone());
            fs::write(&log, format!("{proof}\n")).unwrap();
            assert!(check_complete(dir, &tm).is_err());
        }
        // F2 accepts SYMBOLIC_V3_ENCODING (non-refutation only) but rejects F3_SYMBOLIC_ENCODING.
        proof
            .as_object_mut()
            .unwrap()
            .insert("is_refutation".into(), json!(false));
        proof
            .as_object_mut()
            .unwrap()
            .insert("cnf_encoding".into(), json!("f2-contraction-tight-v3"));
        fs::write(&log, format!("{proof}\n")).unwrap();
        check_complete(dir, &tm).unwrap();
        proof
            .as_object_mut()
            .unwrap()
            .insert("cnf_encoding".into(), json!("f2-contraction-tight-v4"));
        fs::write(&log, format!("{proof}\n")).unwrap();
        check_complete(dir, &tm).unwrap();
        proof
            .as_object_mut()
            .unwrap()
            .insert("cnf_encoding".into(), json!("f3-contraction-tight-v1"));
        fs::write(&log, format!("{proof}\n")).unwrap();
        assert!(check_complete(dir, &tm).is_err());
        proof
            .as_object_mut()
            .unwrap()
            .insert("cnf_encoding".into(), json!("f3-contraction-tight-v2"));
        fs::write(&log, format!("{proof}\n")).unwrap();
        assert!(check_complete(dir, &tm).is_err());
        // F3 accepts F3_SYMBOLIC_ENCODING / F3_SYMBOLIC_V2_ENCODING (non-refutation only) and rejects F2 encodings.
        tm.q = 3;
        check_complete(dir, &tm).unwrap();
        proof
            .as_object_mut()
            .unwrap()
            .insert("cnf_encoding".into(), json!("f3-contraction-tight-v1"));
        fs::write(&log, format!("{proof}\n")).unwrap();
        check_complete(dir, &tm).unwrap();
        proof
            .as_object_mut()
            .unwrap()
            .insert("is_refutation".into(), json!(true));
        fs::write(&log, format!("{proof}\n")).unwrap();
        assert!(check_complete(dir, &tm).is_err());
        proof
            .as_object_mut()
            .unwrap()
            .insert("is_refutation".into(), json!(false));
        proof
            .as_object_mut()
            .unwrap()
            .insert("cnf_encoding".into(), json!("f2-contraction-tight-v3"));
        fs::write(&log, format!("{proof}\n")).unwrap();
        assert!(check_complete(dir, &tm).is_err());
        proof
            .as_object_mut()
            .unwrap()
            .insert("cnf_encoding".into(), json!("f2-contraction-tight-v4"));
        fs::write(&log, format!("{proof}\n")).unwrap();
        assert!(check_complete(dir, &tm).is_err());
    }

    #[test]
    fn replay_split_after_last_checkpoint_is_idempotent() {
        let scratch = crate::storage::Scratch::new(&std::env::temp_dir()).unwrap();
        let dir = &scratch.0;
        let mut tm: TargetState = serde_json::from_value(json!({
            "target_id":"t","n_base_branches":1,"status":"ACTIVE","q":2,"core_rank":1,
            "peel_cost":0,"implied_full_lb_if_unsat":2,"core_dims":[1,1,1],
            "mode_perm":[0,1,2],"aut_meta":{},
            "pending_specs":[{"target_id":"t","branch_tag":"p","branch_id":0,
                "cube_lits":[2],"assume_minimal":false}]
        }))
        .unwrap();
        let edge = json!({"parent_tag":"p","ref_tag":"r","rec_level":0,"next_level":1,
            "branch_id":0,"child_tags":["a","b"],"n_cubes":2,"cubes":[[1],[-1]]});
        let log = dir.join("recube_trees_t.jsonl");
        append_jsonl(&log, &edge).unwrap();
        let mut partial = tm.clone();
        reconcile(dir, &mut partial).unwrap();
        assert_eq!(partial.pending_specs.len(), 3);
        assert!(partial
            .pending_specs
            .iter()
            .any(|s| s.is_refutation && s.refute_cubes == [vec![1], vec![-1]]));
        for tag in ["r", "a"] {
            append_jsonl(
                &dir.join("verified_t.jsonl"),
                &json!({"branch_tag":tag,"branch_id":0,
                "is_refutation":tag=="r","lrat_verified":true,"raw_lrat_sha256":"a".repeat(64),
                "cpu_sec":3.0,"conflicts":42}),
            )
            .unwrap();
        }
        for _ in 0..2 {
            assert_eq!(reconcile(dir, &mut tm).unwrap().len(), 2);
            assert_eq!(tm.recubed_count, 1);
            assert_eq!(tm.new_verified_count, 2);
            assert_eq!(tm.pending_specs.len(), 1);
            let remaining = &tm.pending_specs[0];
            assert_eq!(remaining.cube_lits, [2, -1]);
            assert!(!remaining.assume_minimal && !remaining.is_refutation);
            assert_eq!(tm.total_cpu_sec, 6.0);
            assert_eq!(tm.total_conflicts, 84);
        }
        append_jsonl(&log, &edge).unwrap();
        assert!(reconcile(dir, &mut tm).is_err());
        fs::write(&log, b"{").unwrap();
        assert!(reconcile(dir, &mut tm).is_err());
    }
}
