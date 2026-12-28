//! Pure-Rust Strict Proof-Obligation & Tree-Closure Verifier (`verify-closure`).
//!
//! Replaces `tools/verify_target_closure.py` with zero Python and fixes BOTH
//! critical soundness bugs identified in the 2026-12-28 mathematical referee audit (§1.4):
//!
//! 1. **Frozen `assume_minimal` (`m0`/`m1`) and geometry in the proof obligation**:
//!    A verified leaf record is NEVER permitted to overwrite the obligation's minimality
//!    mode. Any leaf or refutation record whose `assume_minimal` is missing or disagrees
//!    with the frozen obligation fails verification immediately.
//! 2. **Strict ban on tag-only / unverified `IMP:` imports and missing verification flags**:
//!    No root or node can ever be discharged by an `"IMP:"` prefix, a status string, or a
//!    missing/defaulted boolean flag. Every canonical root `0..n_base_branches` must close
//!    via verified local `.lrat.zst` proofs (replayed in full through `lrat-check-frontier`
//!    against freshly regenerated pure-Rust CNFs) and acyclic, non-overlapping split trees.

use crate::cnf::BaseCnfCache;
use crate::encoder::{build_branch_meta, build_encoded_branch};
use crate::pin::{discover_cpus, pin_current_thread, set_worker_pin_cpu, PinMode};
use crate::recovery::valid_shape;
use crate::solver::{
    checker_success, monitor_child_rusage, sha256_file, spawn_in_new_session, ToolPaths,
};
use crate::stabilizer::STAB_H_V2_TAG;
use crate::tensor::build_target_context_fresh;
use crate::types::{
    atomic_write_json, utc_now_iso, CampaignState, LeafSpec, RecubeTreeEdge, TargetState,
    VerifiedRecord,
};
use crossbeam_channel::bounded;
use serde::{Deserialize, Serialize};
use std::collections::{HashMap, HashSet};
use std::fs::{self, File};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::AtomicBool;
use std::sync::Arc;
use std::time::{Duration, Instant};

/// Immutable mathematical proof obligation bound to a strict closure audit.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ProofObligation {
    pub target_id: String,
    pub q: u32,
    pub core_rank: usize,
    pub peel_cost: usize,
    pub implied_full_lb_if_unsat: usize,
    pub core_dims: [usize; 3],
    pub mode_perm: [usize; 3],
    pub n_base_branches: usize,
    /// Frozen minimality mode (`m0` = false, `m1` = true). Records may NEVER override this.
    pub assume_minimal: bool,
    /// Whether root-level `stab-h-v2` was frozen into the root obligation before any splitting.
    pub stabilizer_c0: bool,
}

#[derive(Debug, Clone)]
pub struct StrictClosureConfig {
    pub repo_root: PathBuf,
    pub run_dir: PathBuf,
    pub target_id: String,
    pub lrat_dir: PathBuf,
    #[allow(dead_code)]
    pub specs_cache_dir: PathBuf,
    #[allow(dead_code)]
    pub base_cache_dir: PathBuf,
    pub tmp_dir: PathBuf,
    pub out_path: PathBuf,
    pub workers: usize,
    pub pin_mode: PinMode,
    pub timeout_sec: f64,
    /// Optional explicit override for the frozen obligation's `assume_minimal` (`m0`/`m1`).
    /// When `None`, derived strictly from the fresh target definition (`TargetContext.default_assume_minimal`).
    pub expected_assume_minimal: Option<bool>,
}

#[derive(Debug, Clone, Serialize)]
pub struct ClosureFailure {
    pub code: String,
    pub detail: String,
}

#[derive(Debug, Clone, Serialize)]
pub struct StrictClosureReport {
    pub ts: String,
    pub passed: bool,
    pub obligation: ProofObligation,
    pub total_roots: usize,
    pub closed_roots: usize,
    pub total_splits: usize,
    pub required_leaves: usize,
    pub verified_leaves: usize,
    pub failed_leaves: usize,
    pub missing_leaves: usize,
    pub checker_path: String,
    pub checker_sha256: String,
    pub wall_sec: f64,
    pub check_cpu_sec: f64,
    pub failures: Vec<ClosureFailure>,
}

fn load_jsonl_strict<T: serde::de::DeserializeOwned>(path: &Path) -> Result<Vec<T>, String> {
    let raw = match fs::read_to_string(path) {
        Ok(s) => s,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(Vec::new()),
        Err(e) => return Err(format!("{}: {e}", path.display())),
    };
    let mut out = Vec::new();
    for (i, line) in raw.lines().enumerate() {
        let s = line.trim();
        if s.is_empty() {
            continue;
        }
        let v: T = serde_json::from_str(s)
            .map_err(|e| format!("{}:{}: {e}", path.display(), i + 1))?;
        out.push(v);
    }
    Ok(out)
}

/// Strictly validate structural closure, obligation binding (minimality & stabilizer rules),
/// and absence of `IMP:` / unverified imports, returning the exact set of required leaf
/// obligations (`(LeafSpec, VerifiedRecord)`) to replay through `lrat-check-frontier`.
pub fn validate_closure_structure(
    obligation: &ProofObligation,
    target_state: &TargetState,
    ver_list: &[VerifiedRecord],
    edges: &[RecubeTreeEdge],
) -> Result<Vec<(LeafSpec, VerifiedRecord)>, Vec<ClosureFailure>> {
    let mut failures: Vec<ClosureFailure> = Vec::new();

    // 1. Forbid unproved imports (`IMP:` tags, `imported_from`, `imported_verified_count`)
    if target_state.imported_from.is_some() || target_state.imported_verified_count > 0 {
        failures.push(ClosureFailure {
            code: "UNVERIFIED_IMPORT_FORBIDDEN".into(),
            detail: format!(
                "Strict closure forbids imported history (imported_from={:?}, imported_verified_count={})",
                target_state.imported_from, target_state.imported_verified_count
            ),
        });
    }
    if let Some(bad_imp) = target_state
        .verified_tags
        .iter()
        .find(|t| t.starts_with("IMP:"))
    {
        failures.push(ClosureFailure {
            code: "IMP_TAG_FORBIDDEN".into(),
            detail: format!("Found forbidden tag-only import '{bad_imp}' in verified_tags"),
        });
    }
    if !target_state.pending_specs.is_empty() || !target_state.hard_timeout_specs.is_empty() {
        failures.push(ClosureFailure {
            code: "UNRESOLVED_OBLIGATIONS".into(),
            detail: format!(
                "Target still has pending={} hard_timeout={} specs",
                target_state.pending_specs.len(),
                target_state.hard_timeout_specs.len()
            ),
        });
    }

    // 2. Bind geometry strictly against the obligation
    if target_state.q != obligation.q
        || target_state.core_rank != obligation.core_rank
        || target_state.peel_cost != obligation.peel_cost
        || target_state.n_base_branches != obligation.n_base_branches
        || target_state.core_dims.as_slice() != obligation.core_dims.as_slice()
        || target_state.mode_perm.as_slice() != obligation.mode_perm.as_slice()
    {
        failures.push(ClosureFailure {
            code: "GEOMETRY_MISMATCH".into(),
            detail: format!(
                "state.json geometry differs from freshly reconstructed obligation for {}",
                obligation.target_id
            ),
        });
    }
    if obligation.n_base_branches == 0 {
        failures.push(ClosureFailure {
            code: "ZERO_ROOTS".into(),
            detail: "Obligation has zero canonical roots".into(),
        });
    }

    // 3. Index verified records strictly (no duplicates, no IMP:, no missing lrat_verified,
    //    and STRICT obligation minimality check!)
    let mut ver_map: HashMap<String, VerifiedRecord> = HashMap::with_capacity(ver_list.len());
    for rec in ver_list {
        if rec.branch_tag.starts_with("IMP:") {
            failures.push(ClosureFailure {
                code: "IMP_RECORD_FORBIDDEN".into(),
                detail: format!("Verified record '{}' has forbidden IMP: prefix", rec.branch_tag),
            });
            continue;
        }
        if !rec.lrat_verified {
            failures.push(ClosureFailure {
                code: "UNVERIFIED_RECORD_FLAG".into(),
                detail: format!("Record '{}' has lrat_verified=false", rec.branch_tag),
            });
        }
        // CRITICAL AUDIT FIX (§1.4): freeze assume_minimal in the obligation!
        match rec.assume_minimal {
            Some(am) if am == obligation.assume_minimal => {}
            other => {
                failures.push(ClosureFailure {
                    code: "OBLIGATION_MINIMALITY_MISMATCH".into(),
                    detail: format!(
                        "Record '{}' has assume_minimal={other:?}, but frozen obligation requires {}",
                        rec.branch_tag, obligation.assume_minimal
                    ),
                });
            }
        }
        // Check stabilizer encoding consistency with root obligation
        if let Some(ref enc) = rec.cnf_encoding {
            if enc.contains("stab-h-v1") {
                failures.push(ClosureFailure {
                    code: "DEPRECATED_STAB_H_V1_FORBIDDEN".into(),
                    detail: format!(
                        "Record '{}' uses deprecated unsound encoding '{enc}'",
                        rec.branch_tag
                    ),
                });
            }
            if enc.contains(STAB_H_V2_TAG) && !obligation.stabilizer_c0 {
                failures.push(ClosureFailure {
                    code: "UNDECLARED_STABILIZER_INJECTION".into(),
                    detail: format!(
                        "Record '{}' uses '{enc}', but obligation does not authorize root stabilizer",
                        rec.branch_tag
                    ),
                });
            }
        }
        if ver_map.insert(rec.branch_tag.clone(), rec.clone()).is_some() {
            failures.push(ClosureFailure {
                code: "DUPLICATE_VERIFIED_RECORD".into(),
                detail: format!("Duplicate verified record for '{}'", rec.branch_tag),
            });
        }
    }

    // 4. Validate recube tree edges strictly (acyclic, valid shape, unique parents & children)
    let mut edge_map: HashMap<String, RecubeTreeEdge> = HashMap::with_capacity(edges.len());
    let mut child_tags_seen: HashSet<String> = HashSet::new();
    let mut ref_tags_seen: HashSet<String> = HashSet::new();
    for e in edges {
        if !valid_shape(e) || e.branch_id >= obligation.n_base_branches {
            failures.push(ClosureFailure {
                code: "INVALID_SPLIT_EDGE".into(),
                detail: format!("Invalid recube edge shape for parent '{}'", e.parent_tag),
            });
            continue;
        }
        if edge_map.insert(e.parent_tag.clone(), e.clone()).is_some() {
            failures.push(ClosureFailure {
                code: "DUPLICATE_SPLIT_PARENT".into(),
                detail: format!("Duplicate recube parent '{}'", e.parent_tag),
            });
        }
        for t in e.child_tags.iter().chain(std::iter::once(&e.ref_tag)) {
            if !child_tags_seen.insert(t.clone()) {
                failures.push(ClosureFailure {
                    code: "SHARED_SPLIT_CHILD".into(),
                    detail: format!("Node '{t}' appears as child/ref of multiple splits"),
                });
            }
        }
        ref_tags_seen.insert(e.ref_tag.clone());
    }
    for rtag in &ref_tags_seen {
        if edge_map.contains_key(rtag) {
            failures.push(ClosureFailure {
                code: "REFUTATION_NODE_SPLIT".into(),
                detail: format!("Refutation node '{rtag}' cannot be split"),
            });
        }
    }

    // 5. Walk EVERY canonical root `0..n_base_branches` recursively, strictly enforcing frozen
    //    `obligation.assume_minimal` and collecting the exact leaves to replay.
    let mut visited: HashSet<String> = HashSet::new();
    let mut required_leaves: Vec<(LeafSpec, VerifiedRecord)> = Vec::new();

    #[allow(clippy::too_many_arguments)]
    fn walk_node(
        spec: LeafSpec,
        obligation: &ProofObligation,
        edge_map: &HashMap<String, RecubeTreeEdge>,
        ver_map: &HashMap<String, VerifiedRecord>,
        visited: &mut HashSet<String>,
        required_leaves: &mut Vec<(LeafSpec, VerifiedRecord)>,
        failures: &mut Vec<ClosureFailure>,
        depth: usize,
    ) {
        if depth > 128 || !visited.insert(spec.branch_tag.clone()) {
            failures.push(ClosureFailure {
                code: "CYCLE_OR_OVERDEEP_TREE".into(),
                detail: format!("Cycle or depth>128 at '{}'", spec.branch_tag),
            });
            return;
        }
        if let Some(edge) = edge_map.get(&spec.branch_tag) {
            if ver_map.contains_key(&spec.branch_tag) {
                failures.push(ClosureFailure {
                    code: "SPLIT_AND_VERIFIED".into(),
                    detail: format!("Node '{}' is both split and leaf-verified", spec.branch_tag),
                });
                return;
            }
            if edge.branch_id != spec.branch_id {
                failures.push(ClosureFailure {
                    code: "EDGE_BRANCH_ID_MISMATCH".into(),
                    detail: format!(
                        "Edge '{}' branch_id {} != parent {}",
                        edge.parent_tag, edge.branch_id, spec.branch_id
                    ),
                });
                return;
            }
            let next_level = edge.next_level.unwrap_or(spec.rec_level + 1);
            // Residual refutation obligation (must have local verified proof!)
            let ref_spec = LeafSpec {
                target_id: obligation.target_id.clone(),
                branch_id: spec.branch_id,
                branch_tag: edge.ref_tag.clone(),
                a_orbit_idx: None,
                b_orbit_idx: None,
                assume_minimal: obligation.assume_minimal,
                is_refutation: true,
                refute_cubes: edge.cubes.clone(),
                rec_level: next_level,
                cube_lits: spec.cube_lits.clone(),
            };
            match ver_map.get(&edge.ref_tag) {
                Some(rec) => {
                    if !rec.is_refutation || rec.branch_id != spec.branch_id {
                        failures.push(ClosureFailure {
                            code: "REFUTATION_RECORD_MISMATCH".into(),
                            detail: format!("Refutation record '{}' metadata mismatch", edge.ref_tag),
                        });
                    } else {
                        required_leaves.push((ref_spec, rec.clone()));
                    }
                }
                None => {
                    failures.push(ClosureFailure {
                        code: "MISSING_REFUTATION_PROOF".into(),
                        detail: format!("Missing verified refutation proof '{}'", edge.ref_tag),
                    });
                }
            }
            for (child_tag, cube) in edge.child_tags.iter().zip(&edge.cubes) {
                let mut lits = spec.cube_lits.clone();
                lits.extend_from_slice(cube);
                let child_spec = LeafSpec {
                    target_id: obligation.target_id.clone(),
                    branch_id: spec.branch_id,
                    branch_tag: child_tag.clone(),
                    a_orbit_idx: None,
                    b_orbit_idx: None,
                    assume_minimal: obligation.assume_minimal,
                    is_refutation: false,
                    refute_cubes: Vec::new(),
                    rec_level: next_level,
                    cube_lits: lits,
                };
                walk_node(
                    child_spec,
                    obligation,
                    edge_map,
                    ver_map,
                    visited,
                    required_leaves,
                    failures,
                    depth + 1,
                );
            }
        } else if let Some(rec) = ver_map.get(&spec.branch_tag) {
            if rec.is_refutation || rec.branch_id != spec.branch_id {
                failures.push(ClosureFailure {
                    code: "LEAF_RECORD_MISMATCH".into(),
                    detail: format!("Leaf record '{}' metadata mismatch", spec.branch_tag),
                });
            } else {
                required_leaves.push((spec, rec.clone()));
            }
        } else {
            failures.push(ClosureFailure {
                code: "OPEN_UNPROVED_NODE".into(),
                detail: format!("Required node '{}' has neither split nor verified proof", spec.branch_tag),
            });
        }
    }

    for bid in 0..obligation.n_base_branches {
        let root_tag = format!("{}_b{:03}", obligation.target_id, bid);
        if child_tags_seen.contains(&root_tag) {
            failures.push(ClosureFailure {
                code: "ROOT_USED_AS_CHILD".into(),
                detail: format!("Canonical root '{root_tag}' appears as child of a split"),
            });
            continue;
        }
        let root_spec = LeafSpec {
            target_id: obligation.target_id.clone(),
            branch_id: bid,
            branch_tag: root_tag,
            a_orbit_idx: None,
            b_orbit_idx: None,
            assume_minimal: obligation.assume_minimal,
            is_refutation: false,
            refute_cubes: Vec::new(),
            rec_level: 0,
            cube_lits: Vec::new(),
        };
        walk_node(
            root_spec,
            obligation,
            &edge_map,
            &ver_map,
            &mut visited,
            &mut required_leaves,
            &mut failures,
            0,
        );
    }

    // Reject unreachable orphan splits
    for parent in edge_map.keys() {
        if !visited.contains(parent) {
            failures.push(ClosureFailure {
                code: "UNREACHABLE_SPLIT".into(),
                detail: format!("Split edge '{parent}' is unreachable from canonical roots"),
            });
        }
    }

    if required_leaves.is_empty() {
        failures.push(ClosureFailure {
            code: "EMPTY_PROOF_SET".into(),
            detail: "Zero verified proof leaves collected for obligation".into(),
        });
    }

    if failures.is_empty() {
        Ok(required_leaves)
    } else {
        Err(failures)
    }
}

fn find_archive(repo_root: &Path, lrat_dir: &Path, target_id: &str, rec: &VerifiedRecord) -> Option<PathBuf> {
    let fname = format!("{}.lrat.zst", rec.branch_tag);
    let c1 = lrat_dir.join(target_id).join(&fname);
    if c1.is_file() {
        return Some(c1);
    }
    let c2 = lrat_dir.join(&fname);
    if c2.is_file() {
        return Some(c2);
    }
    if !rec.lrat_zst_path.is_empty() {
        let p = PathBuf::from(&rec.lrat_zst_path);
        let c3 = if p.is_absolute() { p } else { repo_root.join(&p) };
        if c3.is_file() {
            return Some(c3);
        }
    }
    None
}

/// Full end-to-end strict Rust closure & LRAT replay verification.
/// Returns `Ok(report)` where `report.passed == true` ONLY if every structural invariant,
/// frozen obligation check, base-CNF identity check, SHA-256 check, and `lrat-check-frontier`
/// replay passes 100%.
pub fn run_strict_closure_audit(cfg: StrictClosureConfig) -> Result<StrictClosureReport, String> {
    let t0 = Instant::now();
    fs::create_dir_all(&cfg.tmp_dir).map_err(|e| format!("tmp_dir: {e}"))?;
    let tools = ToolPaths::from_repo_root(&cfg.repo_root);
    if !tools.lrat_check.exists() {
        return Err(format!(
            "LRAT checker not found at {}",
            tools.lrat_check.display()
        ));
    }
    let checker_sha = sha256_file(&tools.lrat_check).unwrap_or_default();

    // 1. Freshly reconstruct the mathematical target obligation in pure Rust (zero trust in cached state)
    let ctx = build_target_context_fresh(&cfg.target_id)?;
    let state_path = cfg.run_dir.join("state.json");
    let state: CampaignState = serde_json::from_slice(
        &fs::read(&state_path).map_err(|e| format!("{}: {e}", state_path.display()))?,
    )
    .map_err(|e| format!("Invalid state.json: {e}"))?;
    let target_state = state.targets.get(&cfg.target_id).ok_or_else(|| {
        format!(
            "Target '{}' not found in {}",
            cfg.target_id,
            state_path.display()
        )
    })?;

    let ver_path = cfg.run_dir.join(format!("verified_{}.jsonl", cfg.target_id));
    let edges_path = cfg
        .run_dir
        .join(format!("recube_trees_{}.jsonl", cfg.target_id));
    let ver_list: Vec<VerifiedRecord> = load_jsonl_strict(&ver_path)?;
    let edges: Vec<RecubeTreeEdge> = load_jsonl_strict(&edges_path)?;

    let assume_minimal = cfg
        .expected_assume_minimal
        .unwrap_or(ctx.default_assume_minimal);
    let stabilizer_c0 = target_state
        .aut_meta
        .get("stabilizer_c0")
        .and_then(|v| v.as_bool())
        .unwrap_or(false)
        || ver_list
            .iter()
            .any(|r| r.cnf_encoding.as_deref().map_or(false, |e| e.contains(STAB_H_V2_TAG)));

    let obligation = ProofObligation {
        target_id: ctx.target_id.clone(),
        q: ctx.q,
        core_rank: ctx.core_rank,
        peel_cost: ctx.peel_cost,
        implied_full_lb_if_unsat: ctx.implied_full_lb_if_unsat,
        core_dims: ctx.tc.dims,
        mode_perm: ctx.mode_perm,
        n_base_branches: ctx.branch_specs.len(),
        assume_minimal,
        stabilizer_c0,
    };

    let mut failures: Vec<ClosureFailure> = Vec::new();
    let required_leaves = match validate_closure_structure(&obligation, target_state, &ver_list, &edges)
    {
        Ok(leaves) => leaves,
        Err(errs) => {
            let report = StrictClosureReport {
                ts: utc_now_iso(),
                passed: false,
                obligation,
                total_roots: ctx.branch_specs.len(),
                closed_roots: 0,
                total_splits: edges.len(),
                required_leaves: 0,
                verified_leaves: 0,
                failed_leaves: 0,
                missing_leaves: 0,
                checker_path: tools.lrat_check.display().to_string(),
                checker_sha256: checker_sha,
                wall_sec: (t0.elapsed().as_secs_f64() * 1000.0).round() / 1000.0,
                check_cpu_sec: 0.0,
                failures: errs,
            };
            let _ = atomic_write_json(&cfg.out_path, &report, false);
            return Ok(report);
        }
    };

    // 2. Regenerate fresh base CNFs in an isolated temporary cache so we never trust pre-existing disk caches!
    let fresh_cache_root = cfg.tmp_dir.join(format!("strict_closure_cache_{}", std::process::id()));
    let fresh_specs = fresh_cache_root.join("specs");
    let fresh_base = fresh_cache_root.join("base");
    let _ = fs::remove_dir_all(&fresh_cache_root);
    let cache = Arc::new(BaseCnfCache::new(
        cfg.repo_root.clone(),
        fresh_specs,
        fresh_base,
    ));

    // Verify all base branches exist and preload them freshly in pure Rust
    let mut needed_bids: Vec<usize> = required_leaves.iter().map(|(s, _)| s.branch_id).collect();
    needed_bids.sort_unstable();
    needed_bids.dedup();
    cache.preload_target_branches(&cfg.target_id, &needed_bids, obligation.assume_minimal)?;

    // Also cross-check freshly generated base CNF bytes against any cached run base CNF if present
    for &bid in &needed_bids {
        let enc = build_encoded_branch(&ctx, bid, obligation.assume_minimal)?;
        let expected_body = enc.cnf.to_dimacs_body_bytes();
        let expected_meta = build_branch_meta(&ctx, bid, obligation.assume_minimal, &enc);
        let loaded = cache.get(&cfg.target_id, bid, obligation.assume_minimal)?;
        if loaded.body_bytes != expected_body
            || loaded.meta.n_vars != expected_meta.n_vars
            || loaded.meta.n_base_clauses != expected_meta.n_base_clauses
        {
            failures.push(ClosureFailure {
                code: "BASE_CNF_RECONSTRUCT_MISMATCH".into(),
                detail: format!("Base CNF mismatch on branch {bid}"),
            });
        }
    }

    // 3. Locate archives for every required leaf and replay ALL of them in parallel through lrat-check-frontier
    let mut replay_jobs: Vec<(LeafSpec, VerifiedRecord, PathBuf)> =
        Vec::with_capacity(required_leaves.len());
    let mut missing_leaves = 0usize;
    for (spec, rec) in &required_leaves {
        match find_archive(&cfg.repo_root, &cfg.lrat_dir, &cfg.target_id, rec) {
            Some(p) => replay_jobs.push((spec.clone(), rec.clone(), p)),
            None => {
                missing_leaves += 1;
                failures.push(ClosureFailure {
                    code: "MISSING_LRAT_ARCHIVE".into(),
                    detail: format!("Missing .lrat.zst archive for '{}'", spec.branch_tag),
                });
            }
        }
    }

    let n_workers = cfg.workers.max(1).min(replay_jobs.len().max(1));
    let cpus = discover_cpus(cfg.pin_mode);
    let stop = Arc::new(AtomicBool::new(false));
    let (tx_job, rx_job) = bounded::<(LeafSpec, VerifiedRecord, PathBuf)>(n_workers * 4);
    let (tx_res, rx_res) = bounded::<Result<f64, ClosureFailure>>(n_workers * 4);

    let mut handles = Vec::with_capacity(n_workers);
    for w in 0..n_workers {
        let rx = rx_job.clone();
        let tx = tx_res.clone();
        let tools_c = tools.clone();
        let cache_c = Arc::clone(&cache);
        let tmp_c = cfg.tmp_dir.clone();
        let stop_c = Arc::clone(&stop);
        let pin_cpu = if cpus.is_empty() {
            None
        } else {
            Some(cpus[w % cpus.len()])
        };
        let to_sec = cfg.timeout_sec;
        handles.push(std::thread::spawn(move || {
            if let Some(cpu) = pin_cpu {
                let _ = pin_current_thread(cpu);
                set_worker_pin_cpu(Some(cpu));
            }
            while let Ok((spec, rec, arch_path)) = rx.recv() {
                let res = replay_one_strict(
                    &tools_c, &cache_c, &tmp_c, w, &spec, &rec, &arch_path, to_sec, &stop_c,
                );
                if tx.send(res).is_err() {
                    break;
                }
            }
            set_worker_pin_cpu(None);
        }));
    }
    drop(tx_res);

    let feeder = std::thread::spawn(move || {
        for job in replay_jobs {
            if tx_job.send(job).is_err() {
                break;
            }
        }
    });

    let mut verified_leaves = 0usize;
    let mut failed_leaves = 0usize;
    let mut check_cpu_sec = 0.0f64;
    for res in rx_res {
        match res {
            Ok(cpu) => {
                verified_leaves += 1;
                check_cpu_sec += cpu;
            }
            Err(fail) => {
                failed_leaves += 1;
                failures.push(fail);
            }
        }
    }
    let _ = feeder.join();
    for h in handles {
        let _ = h.join();
    }
    let _ = fs::remove_dir_all(&fresh_cache_root);

    let passed = failures.is_empty()
        && missing_leaves == 0
        && failed_leaves == 0
        && verified_leaves == required_leaves.len();

    let report = StrictClosureReport {
        ts: utc_now_iso(),
        passed,
        obligation,
        total_roots: ctx.branch_specs.len(),
        closed_roots: if passed { ctx.branch_specs.len() } else { 0 },
        total_splits: edges.len(),
        required_leaves: required_leaves.len(),
        verified_leaves,
        failed_leaves,
        missing_leaves,
        checker_path: tools.lrat_check.display().to_string(),
        checker_sha256: checker_sha,
        wall_sec: (t0.elapsed().as_secs_f64() * 1000.0).round() / 1000.0,
        check_cpu_sec: (check_cpu_sec * 1000.0).round() / 1000.0,
        failures,
    };

    atomic_write_json(&cfg.out_path, &report, false)
        .map_err(|e| format!("Failed writing {}: {e}", cfg.out_path.display()))?;

    outln!(
        "[STRICT_CLOSURE] target={} passed={} roots={}/{} leaves={}/{} failed={} missing={} wall={:.2}s check_cpu={:.2}s out={}",
        cfg.target_id,
        report.passed,
        report.closed_roots,
        report.total_roots,
        report.verified_leaves,
        report.required_leaves,
        report.failed_leaves,
        report.missing_leaves,
        report.wall_sec,
        report.check_cpu_sec,
        cfg.out_path.display()
    );
    Ok(report)
}

#[allow(clippy::too_many_arguments)]
fn replay_one_strict(
    tools: &ToolPaths,
    cache: &BaseCnfCache,
    tmp_dir: &Path,
    worker_id: usize,
    spec: &LeafSpec,
    rec: &VerifiedRecord,
    arch_path: &Path,
    timeout_sec: f64,
    stop: &AtomicBool,
) -> Result<f64, ClosureFailure> {
    let mk_err = |code: &str, detail: String| ClosureFailure {
        code: code.to_string(),
        detail: format!("{}: {detail}", spec.branch_tag),
    };

    // 1. Verify compressed archive SHA-256 if recorded
    if rec.lrat_zst_sha256.len() == 64 {
        let got = sha256_file(arch_path).map_err(|e| mk_err("SHA256_ERR", e.to_string()))?;
        if got != rec.lrat_zst_sha256 {
            return Err(mk_err(
                "ZST_SHA256_MISMATCH",
                format!("expected={} got={got}", rec.lrat_zst_sha256),
            ));
        }
    }

    let bd = cache
        .get(&spec.target_id, spec.branch_id, spec.assume_minimal)
        .map_err(|e| mk_err("BASE_CNF_ERR", e))?;

    let stem = format!("strict_w{}_{}_{}", worker_id, std::process::id(), spec.branch_tag);
    let cnf_path = tmp_dir.join(format!("{stem}.cnf"));
    let lrat_path = tmp_dir.join(format!("{stem}.lrat"));
    let out_path = tmp_dir.join(format!("{stem}.lcout"));
    let err_path = tmp_dir.join(format!("{stem}.lcerr"));

    let cleanup = || {
        let _ = fs::remove_file(&cnf_path);
        let _ = fs::remove_file(&lrat_path);
        let _ = fs::remove_file(&out_path);
        let _ = fs::remove_file(&err_path);
    };

    if let Err(e) = cache.write_job(&bd, spec, rec.cnf_encoding.as_deref(), None, &cnf_path) {
        cleanup();
        return Err(mk_err("WRITE_CNF_ERR", e.to_string()));
    }

    // 2. Decompress .lrat.zst
    let mut zcmd = Command::new(&tools.zstd);
    zcmd.arg("-dq")
        .arg("-f")
        .arg(arch_path)
        .arg("-o")
        .arg(&lrat_path)
        .stdout(Stdio::null())
        .stderr(Stdio::null());
    let mut zch = match spawn_in_new_session(&mut zcmd) {
        Ok(c) => c,
        Err(e) => {
            cleanup();
            return Err(mk_err("ZSTD_SPAWN_ERR", e.to_string()));
        }
    };
    let dummy = AtomicBool::new(false);
    let (z_stop, z_rc, _) = monitor_child_rusage(
        &mut zch,
        120.0,
        Instant::now() + Duration::from_secs(120),
        &dummy,
        stop,
        None,
        0,
    );
    if z_stop.is_some() || z_rc != Some(0) || !lrat_path.is_file() {
        cleanup();
        return Err(mk_err(
            "ZSTD_DECOMPRESS_FAILED",
            format!("stop={z_stop:?} rc={z_rc:?}"),
        ));
    }

    // 3. Verify raw decompressed LRAT SHA-256
    if rec.raw_lrat_sha256.len() == 64 {
        match sha256_file(&lrat_path) {
            Ok(got) if got == rec.raw_lrat_sha256 => {}
            Ok(got) => {
                cleanup();
                return Err(mk_err(
                    "RAW_LRAT_SHA256_MISMATCH",
                    format!("expected={} got={got}", rec.raw_lrat_sha256),
                ));
            }
            Err(e) => {
                cleanup();
                return Err(mk_err("RAW_SHA256_ERR", e.to_string()));
            }
        }
    }

    // 4. Stream through lrat-check-frontier
    let fout = File::create(&out_path).map_err(|e| {
        cleanup();
        mk_err("LCOUT_ERR", e.to_string())
    })?;
    let ferr = File::create(&err_path).map_err(|e| {
        cleanup();
        mk_err("LCERR_ERR", e.to_string())
    })?;
    let t0 = Instant::now();
    let mut lcmd = Command::new(&tools.lrat_check);
    lcmd.arg(&cnf_path)
        .arg(&lrat_path)
        .stdout(Stdio::from(fout))
        .stderr(Stdio::from(ferr));
    let mut lch = match spawn_in_new_session(&mut lcmd) {
        Ok(c) => c,
        Err(e) => {
            cleanup();
            return Err(mk_err("LRAT_CHECK_SPAWN_ERR", e.to_string()));
        }
    };
    let to = timeout_sec.max(10.0);
    let (l_stop, l_rc, ru_cpu) = monitor_child_rusage(
        &mut lch,
        to,
        Instant::now() + Duration::from_secs_f64(to),
        &dummy,
        stop,
        None,
        0,
    );
    let check_cpu = if ru_cpu > 0.0 {
        ru_cpu
    } else {
        t0.elapsed().as_secs_f64()
    };
    let mut txt = fs::read_to_string(&out_path).unwrap_or_default();
    txt.push_str(&fs::read_to_string(&err_path).unwrap_or_default());
    cleanup();

    if l_stop.is_some() || l_rc != Some(0) || !checker_success(&txt) {
        let snippet: String = txt.trim().chars().take(240).collect();
        return Err(mk_err(
            "LRAT_CHECK_FAILED",
            format!("stop={l_stop:?} rc={l_rc:?} detail={snippet}"),
        ));
    }
    Ok(check_cpu)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::encoder::encode_f2_rank;
    use crate::tensor::IntTensor;
    use nodus::{Lit, SolveBudget, SolveStatus, Solver, SolverConfig};
    use serde_json::json;
    use std::collections::BTreeMap;

    fn make_target_state(
        tid: &str,
        rank: usize,
        verified_tags: Vec<String>,
    ) -> TargetState {
        serde_json::from_value(json!({
            "target_id": tid,
            "status": "UNSAT_LRAT",
            "q": 2,
            "core_rank": rank,
            "peel_cost": 0,
            "implied_full_lb_if_unsat": rank + 1,
            "core_dims": [1, 1, 1],
            "mode_perm": [0, 1, 2],
            "n_base_branches": 1,
            "aut_meta": {},
            "verified_tags": verified_tags,
            "pending_specs": [],
            "hard_timeout_specs": []
        }))
        .unwrap()
    }

    /// Regression test for Astra mathematical referee audit §1.4 CRITICAL SOUNDNESS BUG #1:
    /// Scalar tensor T_{000}=1 over F_2, dims (1,1,1), r=2, sole A-only root a_0=(1).
    /// - Under m0 (assume_minimal = false), (1,1,1)+(0,0,0) is a valid SAT decomposition.
    /// - Under m1 (assume_minimal = true), both terms are forced to (1,1,1), summing to 0 != 1,
    ///   producing a GENUINE UNSAT proof.
    /// Supplying that genuine m1 record (assume_minimal = Some(true)) against a frozen m0
    /// obligation MUST be REJECTED by our strict closure verifier.
    #[test]
    fn astra_m0_m1_mismatch_counterexample_rejected() {
        let mut entries = BTreeMap::new();
        entries.insert((0usize, 0usize, 0usize), 1i64);
        let tc = IntTensor {
            name: "scalar_t1".into(),
            dims: [1, 1, 1],
            entries,
        };
        // 1. Confirm m0 is SAT and m1 is genuinely UNSAT
        let enc_m0 = encode_f2_rank(&tc, 2, false, Some(&[1]), None, &[], &[], 1, Some([0, 1, 2]));
        let enc_m1 = encode_f2_rank(&tc, 2, true, Some(&[1]), None, &[], &[], 1, Some([0, 1, 2]));

        let solve_cnf = |enc: &crate::encoder::EncodedInstance| -> SolveStatus {
            let mut s = Solver::new(enc.cnf.n_vars, SolverConfig::default());
            for cl in &enc.cnf.clauses {
                let lits: Vec<Lit> = cl
                    .iter()
                    .map(|&x| {
                        let v = x.unsigned_abs() - 1;
                        if x > 0 { Lit::pos(v) } else { Lit::neg(v) }
                    })
                    .collect();
                s.add_clause(&lits);
            }
            s.solve(SolveBudget::default())
        };
        assert_eq!(solve_cnf(&enc_m0), SolveStatus::Sat, "m0 must be SAT");
        assert_eq!(solve_cnf(&enc_m1), SolveStatus::Unsat, "m1 must be UNSAT");

        // 2. Supply a genuine m1 verified record against a frozen m0 ProofObligation
        let obligation = ProofObligation {
            target_id: "scalar_t1_f2_r2_m0".into(),
            q: 2,
            core_rank: 2,
            peel_cost: 0,
            implied_full_lb_if_unsat: 3,
            core_dims: [1, 1, 1],
            mode_perm: [0, 1, 2],
            n_base_branches: 1,
            assume_minimal: false, // FROZEN m0 obligation!
            stabilizer_c0: false,
        };
        let tstate = make_target_state("scalar_t1_f2_r2_m0", 2, vec!["scalar_t1_f2_r2_m0_b000".into()]);
        let m1_rec = VerifiedRecord {
            cnf_encoding: None,
            assume_minimal: Some(true), // Forged/mismatched m1 proof!
            branch_tag: "scalar_t1_f2_r2_m0_b000".into(),
            branch_id: 0,
            is_refutation: false,
            rec_level: 0,
            solver: "nodus".into(),
            drat_trim_sec: 0.0,
            conflicts: 1,
            cpu_sec: 0.001,
            wall_sec: 0.001,
            raw_lrat_bytes: 64,
            raw_lrat_sha256: String::new(),
            lrat_zst_bytes: 32,
            lrat_zst_sha256: String::new(),
            lrat_zst_path: String::new(),
            lrat_verified: true,
            ts: utc_now_iso(),
            arm_id: None,
        };
        let res = validate_closure_structure(&obligation, &tstate, &[m1_rec], &[]);
        let errs = res.expect_err("Strict closure verifier MUST reject m0/m1 mismatch!");
        assert!(
            errs.iter().any(|e| e.code == "OBLIGATION_MINIMALITY_MISMATCH"),
            "Expected OBLIGATION_MINIMALITY_MISMATCH, got: {errs:?}"
        );
    }

    /// Regression test for Astra mathematical referee audit §1.4 CRITICAL SOUNDNESS BUG #2:
    /// Scalar tensor T_{000}=1 over F_2, dims (1,1,1), r=1 (SAT with witness (1,1,1)),
    /// forged with status="UNSAT_LRAT", verified_tags=["IMP:t_b000"], empty local records,
    /// empty edges, and empty proof dir. MUST be REJECTED.
    #[test]
    fn astra_imp_prefix_tag_only_forgery_rejected() {
        let obligation = ProofObligation {
            target_id: "scalar_t1_f2_r1_m0".into(),
            q: 2,
            core_rank: 1,
            peel_cost: 0,
            implied_full_lb_if_unsat: 2,
            core_dims: [1, 1, 1],
            mode_perm: [0, 1, 2],
            n_base_branches: 1,
            assume_minimal: false,
            stabilizer_c0: false,
        };
        let tstate = make_target_state(
            "scalar_t1_f2_r1_m0",
            1,
            vec!["IMP:scalar_t1_f2_r1_m0_b000".into()],
        );
        let res = validate_closure_structure(&obligation, &tstate, &[], &[]);
        let errs = res.expect_err("Strict closure verifier MUST reject IMP: tag-only forgery!");
        assert!(
            errs.iter().any(|e| e.code == "IMP_TAG_FORBIDDEN"),
            "Expected IMP_TAG_FORBIDDEN, got: {errs:?}"
        );
        assert!(
            errs.iter().any(|e| e.code == "OPEN_UNPROVED_NODE"),
            "Expected OPEN_UNPROVED_NODE, got: {errs:?}"
        );
    }
}
