//! Replay durable proof and split records that are newer than a checkpoint.
//! A split replaces its pending parent even when its coverage proof was interrupted.
//!
//! Security & soundness invariants (Audit C3 / H4 / H6):
//! - Imported history (`imported_from` / `imported_verified_count`) and terminal
//!   checkpoint strings (`status == "UNSAT_LRAT"`) are untrusted progress metadata only
//!   and NEVER bypass canonical root-to-frontier reconstruction or establish closure.
//! - On resume, the pending frontier is rebuilt strictly from canonical roots
//!   `0..n_base_branches` and durable split/verified journals, validating ALL semantic
//!   fields (`target_id`, `branch_id`, `assume_minimal`, `is_refutation`, `cube_lits`,
//!   `refute_cubes`, `rec_level`) of every checkpoint spec.
use crate::encoder::verify_decomposition;
use crate::tensor::{build_target_context_fresh, explicit_target_minimality, Mat, TargetContext};
use crate::types::{LeafSpec, RecubeTreeEdge, TargetState, VerifiedRecord};
use serde::de::DeserializeOwned;
use std::collections::{HashMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};

/// Case-insensitive trimmed check for forbidden tag-only `IMP:` import prefixes.
pub fn is_imp_tag(tag: &str) -> bool {
    tag.trim().to_ascii_uppercase().starts_with("IMP:")
}

/// Strict narrow grammar for logical node tags (forbids path separators, traversal, whitespace, NUL).
pub fn is_safe_tag(tag: &str) -> bool {
    !tag.is_empty()
        && tag.len() <= 256
        && !tag.starts_with('.')
        && !tag.contains("..")
        && tag
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'-' | b'.'))
}

/// Mandatory lowercase 64-hex SHA-256 digest validator.
pub fn is_valid_sha256_hex(s: &str) -> bool {
    s.len() == 64
        && s.bytes()
            .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
}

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
        && is_safe_tag(&e.parent_tag)
        && !is_imp_tag(&e.parent_tag)
        && is_safe_tag(&e.ref_tag)
        && !is_imp_tag(&e.ref_tag)
        && e.ref_tag != e.parent_tag
        && e.child_tags.iter().all(|t| {
            is_safe_tag(t) && !is_imp_tag(t) && *t != e.parent_tag && *t != e.ref_tag
        })
        && e.child_tags.iter().collect::<HashSet<_>>().len() == e.n_cubes
        && valid_cubes(&e.cubes, i32::MAX as usize)
}

pub fn valid_cubes(cubes: &[Vec<i32>], n_vars: usize) -> bool {
    cubes.len() >= 2
        && cubes.iter().all(|c| {
            !c.is_empty()
                && c.iter()
                    .all(|&l| l != 0 && l != i32::MIN && l.unsigned_abs() as usize <= n_vars)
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

fn resolve_expected_am(tm: &TargetState, override_am: Option<bool>) -> Result<bool, String> {
    if let Some(explicit) = explicit_target_minimality(&tm.target_id) {
        if let Some(ov) = override_am {
            if ov != explicit {
                return Err(format!(
                    "Target '{}' explicit _m{} conflicts with expected assume_minimal={}",
                    tm.target_id,
                    u8::from(explicit),
                    ov
                ));
            }
        }
        return Ok(explicit);
    }
    if let Some(ov) = override_am {
        return Ok(ov);
    }
    if let Ok(ctx) = build_target_context_fresh(&tm.target_id) {
        return Ok(ctx.default_assume_minimal);
    }
    // Synthetic test target IDs without a registry entry fall back to checkpoint specs or false.
    Ok(tm
        .pending_specs
        .first()
        .or_else(|| tm.hard_timeout_specs.first())
        .map(|s| s.assume_minimal)
        .unwrap_or(false))
}

fn valid_record(tm: &TargetState, rec: &VerifiedRecord, expected_am: Option<bool>) -> bool {
    use crate::cnf::{F3_SYMBOLIC_ENCODING, F3_SYMBOLIC_V2_ENCODING, KG3_ENCODING, KG3_TARGET};
    if !is_safe_tag(&rec.branch_tag) || is_imp_tag(&rec.branch_tag) {
        return false;
    }
    if let Some(exp) = expected_am {
        if let Some(am) = rec.assume_minimal {
            if am != exp {
                return false;
            }
        }
    }
    let eligible = !rec.is_refutation && tm.q == 2;
    let encoding_ok = match rec.cnf_encoding.as_deref() {
        None => true,
        Some(KG3_ENCODING) => {
            eligible && tm.target_id == KG3_TARGET && rec.assume_minimal != Some(false)
        }
        Some(tag) => match crate::cnf::parse_encoding_tag(tag) {
            Ok((Some(F3_SYMBOLIC_ENCODING | F3_SYMBOLIC_V2_ENCODING), _)) => {
                !rec.is_refutation && tm.q == 3
            }
            Ok((Some(_), _)) => eligible,
            Ok((None, true)) => !rec.is_refutation && (tm.q == 2 || tm.q == 3),
            _ => false,
        },
    };
    encoding_ok
        && rec.lrat_verified
        && is_valid_sha256_hex(&rec.raw_lrat_sha256)
        && rec.branch_id < tm.n_base_branches
}

fn checked_edge_next_level(
    edge: &RecubeTreeEdge,
    parent_level: usize,
    ref_rec_level: Option<usize>,
) -> Result<usize, String> {
    if edge.rec_level != parent_level {
        return Err(format!(
            "Edge '{}' rec_level={} != expected parent level {}",
            edge.parent_tag, edge.rec_level, parent_level
        ));
    }
    let inc = parent_level
        .checked_add(1)
        .ok_or_else(|| format!("rec_level overflow at '{}'", edge.parent_tag))?;
    match edge.next_level {
        Some(nl) if nl == inc => Ok(nl),
        Some(nl) => Err(format!(
            "Edge '{}' next_level={} != parent_level+1 ({})",
            edge.parent_tag, nl, inc
        )),
        None => {
            // Legacy initial L0 split compatibility (e.g. kg3_f2_r14_m1):
            if parent_level == 0
                && edge.ref_tag.ends_with("_L0_ref")
                && ref_rec_level == Some(0)
            {
                Ok(0)
            } else {
                Ok(inc)
            }
        }
    }
}

/// Reconstruct the complete canonical node table and open frontier from canonical roots
/// `0..tm.n_base_branches`, durable split edges, and durable verified records.
struct CanonicalTree {
    /// Every node visited during canonical traversal (roots, internal split nodes, leaves, refs).
    all_nodes: HashMap<String, LeafSpec>,
    /// Unproved open nodes remaining on the frontier.
    open_frontier: HashMap<String, LeafSpec>,
    /// Verified tags that were actually consumed by the canonical traversal.
    consumed_verified: HashSet<String>,
}

fn rebuild_canonical_tree(
    tm: &TargetState,
    expected_am: bool,
    verified: &HashMap<String, VerifiedRecord>,
    edges: &HashMap<String, RecubeTreeEdge>,
) -> Result<CanonicalTree, String> {
    if tm.n_base_branches == 0 {
        return Err(format!("Target '{}' has zero canonical roots", tm.target_id));
    }

    // Ensure no canonical root appears as a child/ref of any split edge.
    let mut all_child_tags: HashSet<&str> = HashSet::new();
    let mut all_ref_tags: HashSet<&str> = HashSet::new();
    for edge in edges.values() {
        if edge.branch_id >= tm.n_base_branches {
            return Err(format!(
                "Edge '{}' branch_id {} >= n_base_branches {}",
                edge.parent_tag, edge.branch_id, tm.n_base_branches
            ));
        }
        if verified.contains_key(&edge.parent_tag) {
            return Err(format!(
                "Node '{}' is both split and leaf-verified",
                edge.parent_tag
            ));
        }
        for t in edge.child_tags.iter().chain(std::iter::once(&edge.ref_tag)) {
            if !all_child_tags.insert(t.as_str()) {
                return Err(format!("Node '{t}' appears as child/ref of multiple splits"));
            }
        }
        all_ref_tags.insert(edge.ref_tag.as_str());
    }
    for rtag in &all_ref_tags {
        if edges.contains_key(*rtag) {
            return Err(format!("Refutation node '{rtag}' cannot be split"));
        }
    }

    let mut all_nodes: HashMap<String, LeafSpec> = HashMap::new();
    let mut open_frontier: HashMap<String, LeafSpec> = HashMap::new();
    let mut consumed_verified: HashSet<String> = HashSet::new();
    let mut consumed_edges: HashSet<String> = HashSet::new();

    #[allow(clippy::too_many_arguments)]
    fn walk(
        spec: LeafSpec,
        depth: usize,
        verified: &HashMap<String, VerifiedRecord>,
        edges: &HashMap<String, RecubeTreeEdge>,
        all_nodes: &mut HashMap<String, LeafSpec>,
        open_frontier: &mut HashMap<String, LeafSpec>,
        consumed_verified: &mut HashSet<String>,
        consumed_edges: &mut HashSet<String>,
    ) -> Result<(), String> {
        if depth > 128 {
            return Err(format!("Tree depth exceeds 128 at '{}'", spec.branch_tag));
        }
        if all_nodes.contains_key(&spec.branch_tag) {
            return Err(format!("Cycle or duplicate node '{}' in split tree", spec.branch_tag));
        }
        all_nodes.insert(spec.branch_tag.clone(), spec.clone());

        if let Some(rec) = verified.get(&spec.branch_tag) {
            if rec.branch_id != spec.branch_id
                || rec.is_refutation != spec.is_refutation
                || rec.rec_level != spec.rec_level
            {
                return Err(format!(
                    "Verified record '{}' metadata mismatch (bid={}/{} ref={}/{} lvl={}/{})",
                    spec.branch_tag,
                    rec.branch_id,
                    spec.branch_id,
                    rec.is_refutation,
                    spec.is_refutation,
                    rec.rec_level,
                    spec.rec_level
                ));
            }
            consumed_verified.insert(spec.branch_tag.clone());
            return Ok(());
        }

        if let Some(edge) = edges.get(&spec.branch_tag) {
            if spec.is_refutation || edge.branch_id != spec.branch_id {
                return Err(format!("Incorrect split role for '{}'", spec.branch_tag));
            }
            let ref_rec_level = verified.get(&edge.ref_tag).map(|r| r.rec_level);
            let next_level = checked_edge_next_level(edge, spec.rec_level, ref_rec_level)?;
            consumed_edges.insert(spec.branch_tag.clone());

            let ref_spec = LeafSpec {
                target_id: spec.target_id.clone(),
                branch_id: spec.branch_id,
                branch_tag: edge.ref_tag.clone(),
                a_orbit_idx: None,
                b_orbit_idx: None,
                assume_minimal: spec.assume_minimal,
                is_refutation: true,
                refute_cubes: edge.cubes.clone(),
                rec_level: next_level,
                cube_lits: spec.cube_lits.clone(),
            };
            walk(
                ref_spec,
                depth + 1,
                verified,
                edges,
                all_nodes,
                open_frontier,
                consumed_verified,
                consumed_edges,
            )?;

            for (child_tag, cube) in edge.child_tags.iter().zip(&edge.cubes) {
                let mut lits = spec.cube_lits.clone();
                lits.extend_from_slice(cube);
                let child_spec = LeafSpec {
                    target_id: spec.target_id.clone(),
                    branch_id: spec.branch_id,
                    branch_tag: child_tag.clone(),
                    a_orbit_idx: None,
                    b_orbit_idx: None,
                    assume_minimal: spec.assume_minimal,
                    is_refutation: false,
                    refute_cubes: Vec::new(),
                    rec_level: next_level,
                    cube_lits: lits,
                };
                walk(
                    child_spec,
                    depth + 1,
                    verified,
                    edges,
                    all_nodes,
                    open_frontier,
                    consumed_verified,
                    consumed_edges,
                )?;
            }
            return Ok(());
        }

        open_frontier.insert(spec.branch_tag.clone(), spec);
        Ok(())
    }

    for bid in 0..tm.n_base_branches {
        let root_tag = format!("{}_b{bid:03}", tm.target_id);
        if all_child_tags.contains(root_tag.as_str()) {
            return Err(format!("Canonical root '{root_tag}' appears as child of a split"));
        }
        let root_spec = LeafSpec {
            target_id: tm.target_id.clone(),
            branch_id: bid,
            branch_tag: root_tag,
            a_orbit_idx: None,
            b_orbit_idx: None,
            assume_minimal: expected_am,
            is_refutation: false,
            refute_cubes: Vec::new(),
            rec_level: 0,
            cube_lits: Vec::new(),
        };
        walk(
            root_spec,
            0,
            verified,
            edges,
            &mut all_nodes,
            &mut open_frontier,
            &mut consumed_verified,
            &mut consumed_edges,
        )?;
    }

    if consumed_verified.len() != verified.len() {
        let extra = verified
            .keys()
            .find(|k| !consumed_verified.contains(*k))
            .cloned()
            .unwrap_or_default();
        return Err(format!(
            "Detached verified record outside canonical tree for {}: {extra}",
            tm.target_id
        ));
    }
    if consumed_edges.len() != edges.len() {
        let extra = edges
            .keys()
            .find(|k| !consumed_edges.contains(*k))
            .cloned()
            .unwrap_or_default();
        return Err(format!(
            "Unreachable split edge outside canonical tree for {}: {extra}",
            tm.target_id
        ));
    }

    Ok(CanonicalTree {
        all_nodes,
        open_frontier,
        consumed_verified,
    })
}

fn spec_semantically_matches(actual: &LeafSpec, expected: &LeafSpec) -> bool {
    actual.target_id == expected.target_id
        && actual.branch_id == expected.branch_id
        && actual.branch_tag == expected.branch_tag
        && actual.assume_minimal == expected.assume_minimal
        && actual.is_refutation == expected.is_refutation
        && actual.rec_level == expected.rec_level
        && actual.cube_lits == expected.cube_lits
        && actual.refute_cubes == expected.refute_cubes
}

/// Validate a checkpoint `TargetState` against the requested map key `requested_tid` AND its
/// freshly reconstructed `TargetContext`. Reconstruction errors are ALWAYS propagated (Audit C3:
/// never fall back to trusting a checkpoint root count or skipping fresh geometry/witness checks).
fn validate_checkpoint_identity_and_geometry(
    requested_tid: &str,
    tm: &TargetState,
) -> Result<TargetContext, String> {
    if tm.target_id != requested_tid {
        return Err(format!(
            "Checkpoint embedded target_id '{}' != requested target '{}'",
            tm.target_id, requested_tid
        ));
    }
    let ctx = build_target_context_fresh(requested_tid).map_err(|e| {
        format!("Failed reconstructing TargetContext for checkpoint target '{requested_tid}': {e}")
    })?;
    if tm.n_base_branches != ctx.branch_specs.len() {
        return Err(format!(
            "Checkpoint root count mismatch for '{}': state.json has n_base_branches={}, fresh context requires {}",
            requested_tid,
            tm.n_base_branches,
            ctx.branch_specs.len()
        ));
    }
    if tm.q != ctx.q
        || tm.core_rank != ctx.core_rank
        || tm.peel_cost != ctx.peel_cost
        || tm.implied_full_lb_if_unsat != ctx.implied_full_lb_if_unsat
        || tm.core_dims.as_slice() != ctx.tc.dims.as_slice()
        || tm.mode_perm.as_slice() != ctx.mode_perm.as_slice()
    {
        return Err(format!(
            "Checkpoint geometry mismatch for '{}': state.json differs from freshly reconstructed TargetContext",
            requested_tid
        ));
    }
    Ok(ctx)
}

/// Validate terminal `SAT` checkpoint evidence instead of blindly trusting `status == "SAT"`.
/// Requires a valid witness file matching `requested_tid` and verifies EVERY factor row of
/// `factors_c` against exact `ctx.core_rank` and `ctx.tc` mod `ctx.q` (Audit C3).
pub fn validate_sat_checkpoint_evidence(
    repo_root: Option<&Path>,
    requested_tid: &str,
    tm: &TargetState,
    ctx: &TargetContext,
) -> Result<(), String> {
    let wf = tm
        .witness_file
        .as_deref()
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .ok_or_else(|| {
            format!(
                "Untrusted terminal status SAT for '{requested_tid}': missing witness_file"
            )
        })?;
    let wpath = if Path::new(wf).is_absolute() {
        PathBuf::from(wf)
    } else if let Some(root) = repo_root {
        root.join(wf)
    } else {
        PathBuf::from(wf)
    };
    if !wpath.is_file() {
        return Err(format!(
            "Untrusted terminal status SAT for '{requested_tid}': witness file '{}' does not exist",
            wpath.display()
        ));
    }
    let raw = fs::read_to_string(&wpath)
        .map_err(|e| format!("Failed reading SAT witness {}: {e}", wpath.display()))?;
    let val: serde_json::Value = serde_json::from_str(&raw)
        .map_err(|e| format!("Invalid SAT witness JSON {}: {e}", wpath.display()))?;
    if val.get("target_id").and_then(|v| v.as_str()) != Some(requested_tid) {
        return Err(format!(
            "SAT witness {} target_id mismatch for '{requested_tid}'",
            wpath.display()
        ));
    }
    if val.get("verified_on_core").and_then(|v| v.as_bool()) != Some(true) {
        return Err(format!(
            "SAT witness {} missing verified_on_core=true",
            wpath.display()
        ));
    }
    if let Some(wr) = val.get("core_rank").and_then(|v| v.as_u64()) {
        if wr != ctx.core_rank as u64 {
            return Err(format!(
                "SAT witness {} core_rank={} != required core_rank={} for '{requested_tid}'",
                wpath.display(),
                wr,
                ctx.core_rank
            ));
        }
    }
    let factors_c: [Mat; 3] = serde_json::from_value(
        val.get("factors_c")
            .cloned()
            .ok_or_else(|| format!("SAT witness {} missing factors_c", wpath.display()))?,
    )
    .map_err(|e| format!("Invalid factors_c in SAT witness {}: {e}", wpath.display()))?;
    if !verify_decomposition(&ctx.tc, &factors_c, ctx.core_rank, ctx.q) {
        return Err(format!(
            "SAT witness {} failed exact rank-{} tensor verification on core for '{requested_tid}'",
            wpath.display(),
            ctx.core_rank
        ));
    }
    Ok(())
}

/// An empty work queue or imported history is NEVER sufficient evidence of closure.
/// Walk strictly from every canonical base branch `0..n_base_branches` (validated against the
/// fresh `TargetContext`) and require exact proof roles, consistent levels, and zero remaining
/// open nodes or detached records.
#[cfg(test)]
pub fn check_complete(dir: &Path, tm: &TargetState) -> Result<(), String> {
    check_complete_for_target(dir, &tm.target_id, tm)
}

pub fn check_complete_for_target(
    dir: &Path,
    requested_tid: &str,
    tm: &TargetState,
) -> Result<(), String> {
    let _fresh_ctx = validate_checkpoint_identity_and_geometry(requested_tid, tm)?;
    if tm.imported_from.is_some() || tm.imported_verified_count > 0 {
        return Err(format!(
            "Imported history (imported_from={:?}, imported_verified_count={}) cannot close target '{}'; independent strict verify-closure is required",
            tm.imported_from, tm.imported_verified_count, tm.target_id
        ));
    }
    if tm.status == "SAT" || tm.witness_file.is_some() {
        return Err(format!(
            "Cannot mark target '{}' closed when SAT status/witness is present",
            tm.target_id
        ));
    }
    if let Some(bad) = tm.verified_tags.iter().find(|t| is_imp_tag(t)) {
        return Err(format!("Forbidden IMP: tag '{bad}' in verified_tags"));
    }
    let tid = &tm.target_id;
    let expected_am = resolve_expected_am(tm, None)?;

    let mut verified = HashMap::new();
    for rec in records::<VerifiedRecord>(&dir.join(format!("verified_{tid}.jsonl")))? {
        if !valid_record(tm, &rec, Some(expected_am))
            || verified.insert(rec.branch_tag.clone(), rec).is_some()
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
    let vtag_set: HashSet<&str> = tm.verified_tags.iter().map(String::as_str).collect();
    if vtag_set.len() != tm.verified_tags.len()
        || verified.len() != vtag_set.len()
        || tm.verified_tags.iter().any(|t| !verified.contains_key(t))
    {
        return Err(format!("Final checkpoint mismatch for {tid}"));
    }

    let tree = rebuild_canonical_tree(tm, expected_am, &verified, &splits)?;
    if !tree.open_frontier.is_empty() {
        let missing = tree.open_frontier.keys().next().cloned().unwrap_or_default();
        return Err(format!("Missing final proof for {missing}"));
    }
    if tree.consumed_verified.is_empty() {
        return Err(format!("Zero verified proofs for {tid}"));
    }
    Ok(())
}

/// Rebuild the pending frontier strictly from canonical roots and durable journals on resume,
/// verifying target identity, fresh canonical root count/geometry, terminal SAT/UNSAT_LRAT
/// evidence, and ALL semantic fields (`target_id`, `branch_id`, `assume_minimal`,
/// `is_refutation`, `cube_lits`, `refute_cubes`, `rec_level`) of every checkpoint spec.
pub fn reconcile(dir: &Path, tm: &mut TargetState) -> Result<HashSet<String>, String> {
    let tid = tm.target_id.clone();
    reconcile_for_target(dir, None, &tid, tm)
}

pub fn reconcile_for_target(
    dir: &Path,
    repo_root: Option<&Path>,
    requested_tid: &str,
    tm: &mut TargetState,
) -> Result<HashSet<String>, String> {
    let fresh_ctx = validate_checkpoint_identity_and_geometry(requested_tid, tm)?;
    let tid = tm.target_id.clone();
    if tm.imported_from.is_some() || tm.imported_verified_count > 0 {
        return Err(format!(
            "Refusing to trust imported checkpoint history for '{tid}' (imported_from={:?}, imported_verified_count={}); start a clean native run",
            tm.imported_from, tm.imported_verified_count
        ));
    }
    if let Some(bad) = tm.verified_tags.iter().find(|t| is_imp_tag(t)) {
        return Err(format!("Forbidden IMP: tag '{bad}' in checkpoint verified_tags"));
    }

    let expected_am = resolve_expected_am(tm, None)?;

    let mut verified_tags_set: HashSet<String> = HashSet::with_capacity(tm.verified_tags.len());
    for t in &tm.verified_tags {
        if !verified_tags_set.insert(t.clone()) {
            return Err(format!("Duplicate checkpoint proof tag '{t}' for {tid}"));
        }
    }

    let mut ver_map: HashMap<String, VerifiedRecord> = HashMap::new();
    let path = dir.join(format!("verified_{tid}.jsonl"));
    for rec in records::<VerifiedRecord>(&path)? {
        if !valid_record(tm, &rec, Some(expected_am))
            || ver_map.contains_key(&rec.branch_tag)
        {
            return Err(format!("Invalid or duplicate proof record: {}", rec.branch_tag));
        }
        let tag = rec.branch_tag.clone();
        if verified_tags_set.insert(tag.clone()) {
            tm.verified_tags.push(tag.clone());
            tm.new_verified_count += 1;
            tm.lrat_zst_bytes += rec.lrat_zst_bytes;
            tm.total_conflicts += rec.conflicts;
            tm.total_cpu_sec += rec.cpu_sec;
        }
        ver_map.insert(tag, rec);
    }

    if verified_tags_set.len() != ver_map.len()
        || verified_tags_set.iter().any(|t| !ver_map.contains_key(t))
    {
        return Err(format!(
            "Checkpoint verified_tags do not match durable verified_{tid}.jsonl"
        ));
    }

    // Never bypass validation on terminal SAT status (Audit C3): verify witness evidence!
    if tm.status == "SAT" {
        validate_sat_checkpoint_evidence(repo_root, requested_tid, tm, &fresh_ctx)?;
        return Ok(verified_tags_set);
    }

    let mut edges: HashMap<String, RecubeTreeEdge> = HashMap::new();
    for edge in records::<RecubeTreeEdge>(&dir.join(format!("recube_trees_{tid}.jsonl")))? {
        if !valid_shape(&edge) || edges.insert(edge.parent_tag.clone(), edge).is_some() {
            return Err(format!("Invalid or duplicate split edge in recube_trees_{tid}.jsonl"));
        }
    }

    let tree = rebuild_canonical_tree(tm, expected_am, &ver_map, &edges)?;

    // Validate ALL semantic fields of every checkpoint pending & hard_timeout spec against
    // the canonically reconstructed tree (C3: rejects tampered cubes, modes, targets, residuals).
    let mut seen_ckpt_tags: HashSet<String> = HashSet::new();
    for spec in tm.pending_specs.iter().chain(tm.hard_timeout_specs.iter()) {
        if !seen_ckpt_tags.insert(spec.branch_tag.clone()) {
            return Err(format!(
                "Duplicate checkpoint spec '{}' for {tid}",
                spec.branch_tag
            ));
        }
        let Some(canonical) = tree.all_nodes.get(&spec.branch_tag) else {
            return Err(format!(
                "Checkpoint spec '{}' does not exist in canonical tree for {tid}",
                spec.branch_tag
            ));
        };
        if !spec_semantically_matches(spec, canonical) {
            return Err(format!(
                "Checkpoint semantic mismatch on '{}': checkpoint(target={}, bid={}, am={}, ref={}, lvl={}, cube={:?}, refute_len={}) != canonical(target={}, bid={}, am={}, ref={}, lvl={}, cube={:?}, refute_len={})",
                spec.branch_tag,
                spec.target_id,
                spec.branch_id,
                spec.assume_minimal,
                spec.is_refutation,
                spec.rec_level,
                spec.cube_lits,
                spec.refute_cubes.len(),
                canonical.target_id,
                canonical.branch_id,
                canonical.assume_minimal,
                canonical.is_refutation,
                canonical.rec_level,
                canonical.cube_lits,
                canonical.refute_cubes.len(),
            ));
        }
    }

    // Terminal UNSAT_LRAT checkpoint status is untrusted metadata: reject if canonical frontier is non-empty!
    if tm.status == "UNSAT_LRAT" {
        if !tree.open_frontier.is_empty() || !tm.hard_timeout_specs.is_empty() {
            return Err(format!(
                "Untrusted terminal status UNSAT_LRAT for {tid}: canonical tree still has {} open nodes",
                tree.open_frontier.len()
            ));
        }
        tm.pending_specs.clear();
        tm.hard_timeout_count = 0;
        return Ok(verified_tags_set);
    }

    // Preserve hard_timeout classification only for verified-matching still-open canonical nodes.
    let mut hard_tags: HashSet<String> = HashSet::new();
    let mut rebuilt_hard: Vec<LeafSpec> = Vec::new();
    for spec in &tm.hard_timeout_specs {
        if let Some(canonical_open) = tree.open_frontier.get(&spec.branch_tag) {
            let mut merged = canonical_open.clone();
            merged.a_orbit_idx = spec.a_orbit_idx;
            merged.b_orbit_idx = spec.b_orbit_idx;
            hard_tags.insert(merged.branch_tag.clone());
            rebuilt_hard.push(merged);
        }
    }

    // Preserve orbit index hints from matching checkpoint specs while sourcing ALL semantic
    // fields strictly from the canonical open frontier.
    let ckpt_hints: HashMap<String, (Option<usize>, Option<usize>)> = tm
        .pending_specs
        .iter()
        .map(|s| (s.branch_tag.clone(), (s.a_orbit_idx, s.b_orbit_idx)))
        .collect();

    let mut rebuilt_pending: Vec<LeafSpec> = Vec::new();
    for (tag, canonical_open) in tree.open_frontier {
        if hard_tags.contains(&tag) {
            continue;
        }
        let mut spec = canonical_open;
        if let Some(&(ao, bo)) = ckpt_hints.get(&tag) {
            spec.a_orbit_idx = ao;
            spec.b_orbit_idx = bo;
        }
        rebuilt_pending.push(spec);
    }

    tm.recubed_count = edges.len();
    tm.pending_specs = rebuilt_pending;
    tm.hard_timeout_specs = rebuilt_hard;
    tm.hard_timeout_count = tm.hard_timeout_specs.len();
    Ok(verified_tags_set)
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
        let tid_f2 = "rect1x1x1_f2_r1_m0";
        let tag_f2 = "rect1x1x1_f2_r1_m0_b000";
        let mut tm: TargetState = serde_json::from_value(json!({
            "target_id": tid_f2,"n_base_branches":1,"status":"ACTIVE","q":2,"core_rank":1,
            "peel_cost":0,"implied_full_lb_if_unsat":2,"core_dims":[1,1,1],
            "mode_perm":[0,1,2],"aut_meta":{},"verified_tags":[tag_f2]
        }))
        .unwrap();
        assert!(check_complete(dir, &tm).is_err());
        assert!(reconcile(dir, &mut tm).is_err());
        let log = dir.join(format!("verified_{tid_f2}.jsonl"));
        let mut proof = json!({"branch_tag":tag_f2,"branch_id":0,"is_refutation":false,
                  "assume_minimal":false,"lrat_verified":true,"raw_lrat_sha256":"a".repeat(64)});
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
        // F2 accepts SYMBOLIC_V3_ENCODING / SYMBOLIC_V4_ENCODING (non-refutation only) but rejects F3 encodings.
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
        let tid_f3 = "rect1x1x1_f3_r1_m0";
        let tag_f3 = "rect1x1x1_f3_r1_m0_b000";
        let tm_f3: TargetState = serde_json::from_value(json!({
            "target_id": tid_f3,"n_base_branches":1,"status":"ACTIVE","q":3,"core_rank":1,
            "peel_cost":0,"implied_full_lb_if_unsat":2,"core_dims":[1,1,1],
            "mode_perm":[0,1,2],"aut_meta":{},"verified_tags":[tag_f3]
        }))
        .unwrap();
        let log_f3 = dir.join(format!("verified_{tid_f3}.jsonl"));
        let mut proof_f3 = json!({"branch_tag":tag_f3,"branch_id":0,"is_refutation":false,
                  "assume_minimal":false,"cnf_encoding":"f3-contraction-tight-v2",
                  "lrat_verified":true,"raw_lrat_sha256":"a".repeat(64)});
        fs::write(&log_f3, format!("{proof_f3}\n")).unwrap();
        check_complete(dir, &tm_f3).unwrap();
        proof_f3
            .as_object_mut()
            .unwrap()
            .insert("cnf_encoding".into(), json!("f3-contraction-tight-v1"));
        fs::write(&log_f3, format!("{proof_f3}\n")).unwrap();
        check_complete(dir, &tm_f3).unwrap();
        proof_f3
            .as_object_mut()
            .unwrap()
            .insert("is_refutation".into(), json!(true));
        fs::write(&log_f3, format!("{proof_f3}\n")).unwrap();
        assert!(check_complete(dir, &tm_f3).is_err());
        proof_f3
            .as_object_mut()
            .unwrap()
            .insert("is_refutation".into(), json!(false));
        proof_f3
            .as_object_mut()
            .unwrap()
            .insert("cnf_encoding".into(), json!("f2-contraction-tight-v3"));
        fs::write(&log_f3, format!("{proof_f3}\n")).unwrap();
        assert!(check_complete(dir, &tm_f3).is_err());
        proof_f3
            .as_object_mut()
            .unwrap()
            .insert("cnf_encoding".into(), json!("f2-contraction-tight-v4"));
        fs::write(&log_f3, format!("{proof_f3}\n")).unwrap();
        assert!(check_complete(dir, &tm_f3).is_err());
    }

    #[test]
    fn replay_split_after_last_checkpoint_is_idempotent() {
        let scratch = crate::storage::Scratch::new(&std::env::temp_dir()).unwrap();
        let dir = &scratch.0;
        let tid = "rect1x1x1_f2_r1_m0";
        let root = format!("{tid}_b000");
        let mut tm: TargetState = serde_json::from_value(json!({
            "target_id":tid,"n_base_branches":1,"status":"ACTIVE","q":2,"core_rank":1,
            "peel_cost":0,"implied_full_lb_if_unsat":2,"core_dims":[1,1,1],
            "mode_perm":[0,1,2],"aut_meta":{},
            "pending_specs":[{"target_id":tid,"branch_tag":root,"branch_id":0,
                "cube_lits":[],"assume_minimal":false,"rec_level":0}]
        }))
        .unwrap();
        let edge1 = json!({"parent_tag":root,"ref_tag":format!("{root}_r1"),"rec_level":0,"next_level":1,
            "branch_id":0,"child_tags":[format!("{root}_p"),format!("{root}_q")],"n_cubes":2,"cubes":[[2],[-2]]});
        let edge2 = json!({"parent_tag":format!("{root}_p"),"ref_tag":format!("{root}_r2"),"rec_level":1,"next_level":2,
            "branch_id":0,"child_tags":[format!("{root}_a"),format!("{root}_b")],"n_cubes":2,"cubes":[[1],[-1]]});
        let log = dir.join(format!("recube_trees_{tid}.jsonl"));
        append_jsonl(&log, &edge1).unwrap();
        append_jsonl(&log, &edge2).unwrap();
        let mut partial = tm.clone();
        reconcile(dir, &mut partial).unwrap();
        // Open nodes: r1, q, r2, a, b => 5 nodes
        assert_eq!(partial.pending_specs.len(), 5);
        assert!(partial
            .pending_specs
            .iter()
            .any(|s| s.branch_tag == format!("{root}_r2") && s.is_refutation && s.refute_cubes == [vec![1], vec![-1]]));
        for (tag, is_ref, lvl) in [
            (format!("{root}_r1"), true, 1usize),
            (format!("{root}_q"), false, 1usize),
            (format!("{root}_r2"), true, 2usize),
            (format!("{root}_a"), false, 2usize),
        ] {
            append_jsonl(
                &dir.join(format!("verified_{tid}.jsonl")),
                &json!({"branch_tag":tag,"branch_id":0,"rec_level":lvl,"assume_minimal":false,
                "is_refutation":is_ref,"lrat_verified":true,"raw_lrat_sha256":"a".repeat(64),
                "cpu_sec":3.0,"conflicts":42}),
            )
            .unwrap();
        }
        for _ in 0..2 {
            assert_eq!(reconcile(dir, &mut tm).unwrap().len(), 4);
            assert_eq!(tm.recubed_count, 2);
            assert_eq!(tm.new_verified_count, 4);
            assert_eq!(tm.pending_specs.len(), 1);
            let remaining = &tm.pending_specs[0];
            assert_eq!(remaining.branch_tag, format!("{root}_b"));
            assert_eq!(remaining.cube_lits, [2, -1]);
            assert!(!remaining.assume_minimal && !remaining.is_refutation);
            assert_eq!(tm.total_cpu_sec, 12.0);
            assert_eq!(tm.total_conflicts, 168);
        }
        append_jsonl(&log, &edge2).unwrap();
        assert!(reconcile(dir, &mut tm).is_err());
        fs::write(&log, b"{").unwrap();
        assert!(reconcile(dir, &mut tm).is_err());
    }

    /// Regression test for Audit C3 attack #1:
    /// Hostile checkpoint for `rect1x1x1_f2_r1_m0` (SAT scalar 1) with `status="ACTIVE"`,
    /// `imported_verified_count=1`, empty pending/hard/verified lists, and empty journals
    /// MUST be rejected by BOTH `reconcile` and `check_complete` (and terminal `UNSAT_LRAT`
    /// checkpoint with empty journals MUST also be rejected).
    #[test]
    fn c3_hostile_imported_count_and_terminal_status_rejected() {
        let scratch = crate::storage::Scratch::new(&std::env::temp_dir()).unwrap();
        let dir = &scratch.0;

        let mut hostile_import: TargetState = serde_json::from_value(json!({
            "target_id":"rect1x1x1_f2_r1_m0","n_base_branches":1,"status":"ACTIVE","q":2,
            "core_rank":1,"peel_cost":0,"implied_full_lb_if_unsat":2,"core_dims":[1,1,1],
            "mode_perm":[0,1,2],"aut_meta":{},
            "imported_verified_count":1,"verified_tags":[],"pending_specs":[],"hard_timeout_specs":[]
        }))
        .unwrap();
        assert!(
            reconcile(dir, &mut hostile_import).is_err(),
            "reconcile MUST reject imported_verified_count=1 with empty journals"
        );
        assert!(
            check_complete(dir, &hostile_import).is_err(),
            "check_complete MUST reject imported_verified_count=1 with empty journals"
        );

        let mut hostile_terminal: TargetState = serde_json::from_value(json!({
            "target_id":"rect1x1x1_f2_r1_m0","n_base_branches":1,"status":"UNSAT_LRAT","q":2,
            "core_rank":1,"peel_cost":0,"implied_full_lb_if_unsat":2,"core_dims":[1,1,1],
            "mode_perm":[0,1,2],"aut_meta":{},
            "imported_verified_count":0,"verified_tags":[],"pending_specs":[],"hard_timeout_specs":[]
        }))
        .unwrap();
        assert!(
            reconcile(dir, &mut hostile_terminal).is_err(),
            "reconcile MUST reject forged terminal UNSAT_LRAT checkpoint with empty journals"
        );
    }

    /// Regression test for Audit C3 attack #2:
    /// Hostile native checkpoint for `rect1x1x1_f2_r1_m0` without imports, giving its sole
    /// canonical root `rect1x1x1_f2_r1_m0_b000` a tampered `cube_lits = [-1]` (which would
    /// make the restricted CNF trivially UNSAT against the anchor unit `[1]`) MUST be
    /// rejected on resume by `reconcile`.
    #[test]
    fn c3_hostile_tampered_root_cube_rejected_on_resume() {
        let scratch = crate::storage::Scratch::new(&std::env::temp_dir()).unwrap();
        let dir = &scratch.0;
        let mut hostile_cube: TargetState = serde_json::from_value(json!({
            "target_id":"rect1x1x1_f2_r1_m0","n_base_branches":1,"status":"ACTIVE","q":2,
            "core_rank":1,"peel_cost":0,"implied_full_lb_if_unsat":2,"core_dims":[1,1,1],
            "mode_perm":[0,1,2],"aut_meta":{},
            "verified_tags":[],
            "pending_specs":[{
                "target_id":"rect1x1x1_f2_r1_m0",
                "branch_tag":"rect1x1x1_f2_r1_m0_b000",
                "branch_id":0,
                "assume_minimal":false,
                "is_refutation":false,
                "rec_level":0,
                "cube_lits":[-1]
            }],
            "hard_timeout_specs":[]
        }))
        .unwrap();
        let err = reconcile(dir, &mut hostile_cube)
            .expect_err("reconcile MUST reject root b000 with tampered cube_lits=[-1]");
        assert!(
            err.contains("Checkpoint semantic mismatch"),
            "Expected semantic mismatch error, got: {err}"
        );
    }

    /// Regression test for Astra v2 Audit C3 counterexample:
    /// Tamper `ss3_f2_r12_m0` (which canonically has 37 roots) to `n_base_branches = 1`,
    /// keep only `ss3_f2_r12_m0_b000` in `verified_tags` and journal, and mark terminal
    /// `status = "UNSAT_LRAT"`. Both `reconcile` and `check_complete` MUST reject it!
    /// Also verifies mismatched target map key and forged `SAT` status without witness fail.
    #[test]
    fn c3_astra_ss3_r12_m0_truncated_root_count_and_forged_sat_rejected() {
        let scratch = crate::storage::Scratch::new(&std::env::temp_dir()).unwrap();
        let dir = &scratch.0;
        let tid = "ss3_f2_r12_m0";
        let tag = "ss3_f2_r12_m0_b000";
        append_jsonl(
            &dir.join(format!("verified_{tid}.jsonl")),
            &json!({
                "branch_tag": tag,
                "branch_id": 0,
                "rec_level": 0,
                "assume_minimal": false,
                "is_refutation": false,
                "lrat_verified": true,
                "raw_lrat_sha256": "a".repeat(64),
                "lrat_zst_sha256": "b".repeat(64),
                "raw_lrat_bytes": 64,
                "lrat_zst_bytes": 32
            }),
        )
        .unwrap();

        let mut truncated: TargetState = serde_json::from_value(json!({
            "target_id": tid,
            "n_base_branches": 1, // Tampered! Fresh ss3_f2_r12_m0 requires 37 canonical roots.
            "status": "UNSAT_LRAT",
            "q": 2,
            "core_rank": 12,
            "peel_cost": 0,
            "implied_full_lb_if_unsat": 13,
            "core_dims": [6, 6, 9],
            "mode_perm": [0, 1, 2],
            "aut_meta": {},
            "verified_tags": [tag],
            "pending_specs": [],
            "hard_timeout_specs": []
        }))
        .unwrap();

        let err_rec = reconcile(dir, &mut truncated)
            .expect_err("reconcile MUST reject ss3_f2_r12_m0 truncated to n_base_branches=1");
        assert!(err_rec.contains("root count mismatch"), "Unexpected err: {err_rec}");
        let err_chk = check_complete(dir, &truncated)
            .expect_err("check_complete MUST reject ss3_f2_r12_m0 truncated to n_base_branches=1");
        assert!(err_chk.contains("root count mismatch"), "Unexpected err: {err_chk}");

        // Mismatched requested target key vs embedded target_id MUST fail!
        let err_key = reconcile_for_target(dir, None, "ss3_f2_r11_m0", &mut truncated)
            .expect_err("reconcile_for_target MUST reject key/target_id mismatch");
        assert!(err_key.contains("target_id"), "Unexpected err: {err_key}");

        // Forged terminal SAT status without valid witness MUST fail!
        let mut forged_sat: TargetState = serde_json::from_value(json!({
            "target_id": "rect1x1x1_f2_r1_m0",
            "n_base_branches": 1,
            "status": "SAT",
            "q": 2,
            "core_rank": 1,
            "peel_cost": 0,
            "implied_full_lb_if_unsat": 2,
            "core_dims": [1, 1, 1],
            "mode_perm": [0, 1, 2],
            "aut_meta": {},
            "verified_tags": [],
            "pending_specs": [],
            "hard_timeout_specs": []
        }))
        .unwrap();
        let err_sat = reconcile(dir, &mut forged_sat)
            .expect_err("reconcile MUST reject terminal SAT checkpoint without valid witness");
        assert!(err_sat.contains("missing witness_file"), "Unexpected err: {err_sat}");
    }

    /// Regression test for Round-3 Audit C3:
    /// (a) Unreconstructible target ID MUST propagate Err (never fall back to trusting n_base_branches).
    /// (b) Oversized 15-column SS3 witness relabeled to `ss3_f2_r14_m1` MUST be rejected.
    /// (c) Short/jagged witness row MUST return Err cleanly without panicking.
    #[test]
    fn c3_r3_reconstruction_error_and_oversized_or_jagged_sat_witness_rejected() {
        let scratch = crate::storage::Scratch::new(&std::env::temp_dir()).unwrap();
        let dir = &scratch.0;

        // (a) Reconstruction error propagation (no fallback even with valid journal or SAT status).
        let bad_tid = "unknown_unreconstructible_target_xyz";
        append_jsonl(
            &dir.join(format!("verified_{bad_tid}.jsonl")),
            &json!({
                "branch_tag": format!("{bad_tid}_b000"),
                "branch_id": 0,
                "rec_level": 0,
                "is_refutation": false,
                "lrat_verified": true,
                "raw_lrat_sha256": "a".repeat(64)
            }),
        )
        .unwrap();
        let mut bad_tm: TargetState = serde_json::from_value(json!({
            "target_id": bad_tid,
            "n_base_branches": 1,
            "status": "UNSAT_LRAT",
            "q": 2,
            "core_rank": 1,
            "peel_cost": 0,
            "implied_full_lb_if_unsat": 2,
            "core_dims": [1, 1, 1],
            "mode_perm": [0, 1, 2],
            "aut_meta": {},
            "verified_tags": [format!("{bad_tid}_b000")],
            "pending_specs": [],
            "hard_timeout_specs": []
        }))
        .unwrap();
        let err_rec = reconcile_for_target(dir, None, bad_tid, &mut bad_tm)
            .expect_err("reconcile_for_target MUST propagate reconstruction error");
        assert!(err_rec.contains("Failed reconstructing TargetContext"), "got: {err_rec}");
        let err_chk = check_complete_for_target(dir, bad_tid, &bad_tm)
            .expect_err("check_complete_for_target MUST propagate reconstruction error");
        assert!(err_chk.contains("Failed reconstructing TargetContext"), "got: {err_chk}");

        // (b) Astra's exact v3 counterexample: 15-column SS3 witness relabeled to `ss3_f2_r14_m1`
        //     (both with core_rank=14 forged and omitted) MUST be rejected!
        let repo_root = Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .unwrap()
            .parent()
            .unwrap();
        let real_r15_path = repo_root
            .join("certificates/2026-12-28/witnesses/witness_ss3_f2_r15_m1.json");
        let mut r15_json: serde_json::Value =
            serde_json::from_str(&fs::read_to_string(&real_r15_path).unwrap()).unwrap();
        r15_json["target_id"] = json!("ss3_f2_r14_m1");
        r15_json["core_rank"] = json!(14);
        let relabeled_path = dir.join("witness_ss3_f2_r14_m1_relabeled.json");
        fs::write(
            &relabeled_path,
            serde_json::to_string_pretty(&r15_json).unwrap(),
        )
        .unwrap();

        let ctx_r14 = build_target_context_fresh("ss3_f2_r14_m1").unwrap();
        let mut forged_r14_sat: TargetState = serde_json::from_value(json!({
            "target_id": "ss3_f2_r14_m1",
            "n_base_branches": ctx_r14.branch_specs.len(),
            "status": "SAT",
            "q": ctx_r14.q,
            "core_rank": ctx_r14.core_rank,
            "peel_cost": ctx_r14.peel_cost,
            "implied_full_lb_if_unsat": ctx_r14.implied_full_lb_if_unsat,
            "core_dims": ctx_r14.tc.dims,
            "mode_perm": ctx_r14.mode_perm,
            "aut_meta": {},
            "witness_file": relabeled_path.to_str().unwrap(),
            "verified_tags": [],
            "pending_specs": [],
            "hard_timeout_specs": []
        }))
        .unwrap();
        let err_oversized = reconcile_for_target(dir, None, "ss3_f2_r14_m1", &mut forged_r14_sat)
            .expect_err("Relabeled 15-column SS3 witness MUST be rejected for ss3_f2_r14_m1");
        assert!(
            err_oversized.contains("failed exact rank-14 tensor verification"),
            "Unexpected error: {err_oversized}"
        );

        // (c) Jagged / short witness row MUST return Err cleanly without panicking!
        let jagged_path = dir.join("witness_jagged.json");
        fs::write(
            &jagged_path,
            serde_json::to_string(&json!({
                "target_id": "ss3_f2_r14_m1",
                "verified_on_core": true,
                "core_rank": 14,
                "factors_c": [
                    [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1], [0], [0], [0], [0]],
                    [[0], [0], [0], [0], [0], [0]],
                    [[0], [0], [0], [0], [0], [0], [0], [0], [0]]
                ]
            }))
            .unwrap(),
        )
        .unwrap();
        forged_r14_sat.witness_file = Some(jagged_path.to_string_lossy().into_owned());
        let err_jagged = reconcile_for_target(dir, None, "ss3_f2_r14_m1", &mut forged_r14_sat)
            .expect_err("Jagged/short witness row MUST return Err without panicking");
        assert!(
            err_jagged.contains("failed exact rank-14 tensor verification"),
            "Unexpected error: {err_jagged}"
        );
    }
}
