//! Pure-Rust Strict Proof-Obligation & Tree-Closure Verifier (`verify-closure`).
//!
//! Enforces every mathematical and systems soundness invariant required for publication:
//!
//! 1. **Authoritative `_m0` / `_m1` suffix & conditional `m1` separation (C1):**
//!    - An explicit `_m0` / `_m1` suffix on `target_id` is strictly authoritative; any supplied
//!      `expected_assume_minimal` acts solely as an assertion (mismatch returns `Err`).
//!    - Machine-readable reports separate `tree_closed` from `lower_bound_established`.
//!    - An `m1` closure NEVER reports `lower_bound_established: true` or a numeric established
//!      lower bound unless a freshly replayed predecessor chain on the **identical reconstructed
//!      core** establishes `core_rank >= r`.
//! 2. **Independent root stabilizer policy binding (H1):**
//!    - `stabilizer_c0` is frozen strictly from the target's root policy (`state.json`
//!      `aut_meta.stabilizer_c0` and optional explicit policy assertion), NEVER inferred from
//!      submitted leaf records.
//! 3. **Mandatory cryptographic digests, sizes, checker pinning & fresh atomic output (H2):**
//!    - Every verified record must carry valid lowercase 64-hex `raw_lrat_sha256` and
//!      `lrat_zst_sha256` plus positive byte sizes, all verified against disk / decompressed bytes.
//!    - Checker SHA-256 hashing propagates errors (never defaults to `""`) and supports pinning.
//!    - Output reports are written atomically to fresh non-existent paths (`atomic_write_fresh_json`)
//!      with checked error propagation so stale `passed:true` reports can never survive errors.
//! 4. **Strict filesystem & in-memory isolation (H3):**
//!    - Creates an exclusive `0o700` private temp directory (`storage::Scratch`).
//!    - Uses opaque internally allocated filenames (`leaf_NNNNNN.*`) with exclusive file creation
//!      (`O_CREAT | O_EXCL`); raw descendant tags never enter filesystem paths.
//!    - Confines archive reads to regular non-symlink files inside canonicalized `lrat_dir`.
//!    - Uses `BaseCnfCache::new_in_memory` (zero disk spec/base cache reuse).
//! 5. **Complete metadata, tag-grammar, record-exhaustion & checked-level validation (H4 / H6):**
//!    - Rejects `IMP:` case-insensitively (trimmed) on leaves, `verified_tags`, and split edges.
//!    - Exhausts the submitted verified record map (rejects spare unreferenced records).
//!    - Validates embedded `target_id`, claimed bound, non-SAT status, and checked `rec_level`s.
//!    - Drops unused channel endpoints and propagates worker/feeder join panics cleanly.
//!
//! **Trusted Computing Base (H7):**
//! - Pure Rust (zero Python): tensor construction, concise reduction, verified lossy peeling,
//!   orbit branching, base CNF encoding, F2/F3 symbolic contractions, `stab-h-v2`, tree closure,
//!   SHA-256 digesting.
//! - External spawned binaries (explicitly logged in report):
//!   - `zstd` (decompression only; output verified against mandatory `raw_lrat_sha256` & size)
//!   - `lrat-check-frontier` (independent LRAT proof checker; SHA-256 logged & optionally pinned).

use crate::cnf::BaseCnfCache;
use crate::pin::{discover_cpus, pin_current_thread, set_worker_pin_cpu, PinMode};
use crate::recovery::{is_imp_tag, is_safe_tag, is_valid_sha256_hex, valid_shape};
use crate::solver::{checker_success, monitor_child_rusage, spawn_in_new_session, ToolPaths};
use crate::stabilizer::STAB_H_V2_TAG;
use crate::storage::Scratch;
use crate::tensor::{
    build_target_context_fresh, core_tensor_sha256, resolve_obligation_minimality,
    same_reconstructed_core, TargetContext,
};
use crate::types::{
    atomic_write_fresh_json, ensure_protected_dir_chain, open_dir_chain_nofollow, utc_now_iso,
    verify_protected_existing_prefix, verify_protected_file_and_parents, CampaignState, LeafSpec,
    RecubeTreeEdge, TargetState, VerifiedRecord,
};
use crossbeam_channel::bounded;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::{HashMap, HashSet};
use std::ffi::CString;
use std::fs::{self, OpenOptions};
use std::io::{Read, Write};
use std::os::fd::{AsRawFd, FromRawFd, OwnedFd, RawFd};
use std::os::unix::ffi::OsStrExt;
use std::os::unix::fs::OpenOptionsExt;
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
    /// Numeric full lower bound `peel_cost + core_rank + 1` IF the obligation premise holds
    /// (unconditional for `m0`; conditional on `core_rank >= r` for `m1`).
    pub conditional_full_lb_if_premise_holds: usize,
    pub core_dims: [usize; 3],
    pub mode_perm: [usize; 3],
    pub core_tensor_sha256: String,
    pub n_base_branches: usize,
    /// Frozen minimality mode (`m0` = false, `m1` = true). Records may NEVER override this.
    pub assume_minimal: bool,
    /// Provenance of `assume_minimal` (`explicit_suffix_m0`, `explicit_suffix_m1`,
    /// `legacy_explicit_bound`, or `legacy_default`).
    pub minimality_source: String,
    /// Whether root-level `stab-h-v2` was frozen into the root obligation before any splitting.
    pub stabilizer_c0: bool,
    /// Explicit root stabilizer policy label (`root-frozen:stab-h-v2` or `none`).
    pub stabilizer_policy: String,
}

/// Specification of a predecessor archive to independently replay in-process in order to
/// ground an `m1` obligation on the identical reconstructed core.
#[derive(Debug, Clone)]
pub struct PredecessorSpec {
    pub target_id: String,
    pub run_dir: PathBuf,
    pub lrat_dir: PathBuf,
    pub expected_assume_minimal: Option<bool>,
    pub expected_stabilizer_c0: Option<bool>,
}

/// Machine-readable summary of one freshly replayed predecessor link in an `m1` grounding chain.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PredecessorGroundingSummary {
    pub target_id: String,
    pub assume_minimal: bool,
    pub stabilizer_c0: bool,
    pub core_rank: usize,
    pub established_core_lower_bound: usize,
    pub core_tensor_sha256: String,
    pub verified_leaves: usize,
    pub manifest_sha256: String,
    pub checker_sha256: String,
    pub zstd_sha256: String,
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
    /// Assertion against explicit `_m0`/`_m1` suffixes (error on mismatch; NEVER overrides an
    /// explicit suffix). Required for suffixless legacy targets.
    pub expected_assume_minimal: Option<bool>,
    /// Mandatory explicit root stabilizer policy binding (`stab-h-v2`); `state.json` may NEVER
    /// self-declare `stabilizer_c0` in strict publication verification (H1).
    pub expected_stabilizer_c0: Option<bool>,
    /// Mandatory lowercase 64-hex SHA-256 pinning the external LRAT checker executable (H2).
    pub expected_checker_sha256: Option<String>,
    /// Mandatory lowercase 64-hex SHA-256 pinning the external `zstd` executable (H2/H3).
    pub expected_zstd_sha256: Option<String>,
    /// By default (`false`, i.e. `--require-established`), an ungrounded `m1` conditional tree
    /// closure fails (`passed=false`, non-zero exit). Set `true` (`--allow-conditional`) only
    /// when auditing a standalone conditional `m1` tree closure without claiming an established
    /// numeric lower bound (C1).
    pub allow_conditional: bool,
    /// Ordered predecessor chain (from `m0` base upward, strictly +1 rank per link, ending at
    /// `target_rank - 1`) to independently replay in-process before grounding an `m1` lower bound
    /// on the identical reconstructed core.
    pub predecessors: Vec<PredecessorSpec>,
}

#[derive(Debug, Clone, Serialize)]
pub struct ClosureFailure {
    pub code: String,
    pub detail: String,
}

#[derive(Debug, Clone, Serialize)]
pub struct TrustedExternalBinary {
    pub role: String,
    pub path: String,
    pub sha256: String,
}

#[derive(Debug, Clone, Serialize)]
pub struct StrictClosureReport {
    pub ts: String,
    /// True iff the strict closure audit executed cleanly with zero failures (tree closed and,
    /// if a predecessor chain was supplied, all predecessors verified).
    pub passed: bool,
    /// True iff every canonical root `0..n_base_branches` closed via replayed LRAT proofs.
    pub tree_closed: bool,
    /// True iff `tree_closed` AND either `m0` (unconditional) or a freshly replayed predecessor
    /// chain on the identical reconstructed core discharged `core_rank >= r` for `m1`.
    pub lower_bound_established: bool,
    /// One of `UNCONDITIONAL_LOWER_BOUND`, `GROUNDED_M1_LOWER_BOUND`,
    /// `CONDITIONAL_TREE_CLOSURE_ONLY`, or `FAILED`.
    pub conclusion_kind: String,
    /// Established core rank lower bound (`Some(core_rank + 1)`) ONLY when `lower_bound_established`.
    pub established_core_lower_bound: Option<usize>,
    /// Established full tensor rank lower bound (`Some(peel_cost + core_rank + 1)`) ONLY when
    /// `lower_bound_established`.
    pub established_full_lower_bound: Option<usize>,
    /// Present for ungrounded `m1` closures explaining the undischarged minimality premise.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub conditional_premise: Option<String>,
    /// Freshly replayed predecessor chain establishing `core_rank >= r` (non-empty for grounded `m1`).
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub predecessor_chain: Vec<PredecessorGroundingSummary>,
    pub obligation: ProofObligation,
    pub total_roots: usize,
    pub closed_roots: usize,
    pub total_splits: usize,
    pub required_leaves: usize,
    pub verified_leaves: usize,
    pub failed_leaves: usize,
    pub missing_leaves: usize,
    /// Cryptographic digest binding the obligation, conclusion/grounding state, predecessor chain,
    /// pinned external tool hashes, complete canonical split tree edges, leaf encodings,
    /// regenerated leaf CNFs, and both raw and compressed LRAT proofs.
    pub manifest_sha256: String,
    pub checker_path: String,
    pub checker_sha256: String,
    pub zstd_path: String,
    pub zstd_sha256: String,
    pub trusted_external_binaries: Vec<TrustedExternalBinary>,
    pub wall_sec: f64,
    pub check_cpu_sec: f64,
    pub failures: Vec<ClosureFailure>,
}

/// Strict JSONL loader matching `recovery.rs` durability rules and rejecting blank or
/// unterminated final lines (H4).
fn load_jsonl_strict<T: serde::de::DeserializeOwned>(path: &Path) -> Result<Vec<T>, String> {
    let raw = match fs::read_to_string(path) {
        Ok(s) => s,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(Vec::new()),
        Err(e) => return Err(format!("{}: {e}", path.display())),
    };
    if !raw.is_empty() && !raw.ends_with('\n') {
        return Err(format!(
            "Unterminated final JSONL row in {} (missing trailing newline)",
            path.display()
        ));
    }
    let mut out = Vec::new();
    for (i, line) in raw.lines().enumerate() {
        if line.trim().is_empty() {
            return Err(format!(
                "{}:{}: blank JSONL line forbidden in strict closure",
                path.display(),
                i + 1
            ));
        }
        let v: T = serde_json::from_str(line)
            .map_err(|e| format!("{}:{}: {e}", path.display(), i + 1))?;
        out.push(v);
    }
    Ok(out)
}

fn resolve_stabilizer_policy(
    target_state: &TargetState,
    expected_stabilizer_c0: Option<bool>,
) -> Result<(bool, String), String> {
    let exp = expected_stabilizer_c0.ok_or_else(|| {
        "Strict closure requires explicit --stabilizer-c0 0|1 policy binding (state.json may not self-declare stabilizer_c0)".to_string()
    })?;
    if let Some(tag) = target_state
        .aut_meta
        .get("stabilizer_tag")
        .and_then(|v| v.as_str())
    {
        if tag.contains("stab-h-v1") {
            return Err(format!(
                "Deprecated unsound stabilizer_tag '{tag}' in state.json aut_meta"
            ));
        }
        if tag != STAB_H_V2_TAG {
            return Err(format!(
                "Unsupported stabilizer_tag '{tag}' in state.json aut_meta"
            ));
        }
        if !exp {
            return Err(format!(
                "Stabilizer policy mismatch: explicit policy is stabilizer_c0=false, but state.json carries stabilizer_tag='{tag}'"
            ));
        }
    }
    let state_stab = match target_state.aut_meta.get("stabilizer_c0") {
        None | Some(serde_json::Value::Null) => false,
        Some(serde_json::Value::Bool(b)) => *b,
        Some(other) => {
            return Err(format!(
                "Invalid non-boolean aut_meta.stabilizer_c0 value: {other}"
            ));
        }
    };
    if exp != state_stab {
        return Err(format!(
            "Stabilizer policy mismatch: explicit expected stabilizer_c0={exp}, but state.json aut_meta has {state_stab}"
        ));
    }
    let policy = if exp {
        format!("root-frozen:{STAB_H_V2_TAG}")
    } else {
        "none".to_string()
    };
    Ok((exp, policy))
}

fn checked_strict_next_level(
    edge: &RecubeTreeEdge,
    parent_level: usize,
    ref_rec_level: Option<usize>,
) -> Result<usize, ClosureFailure> {
    if edge.rec_level != parent_level {
        return Err(ClosureFailure {
            code: "REC_LEVEL_MISMATCH".into(),
            detail: format!(
                "Edge '{}' has rec_level={}, expected parent level {}",
                edge.parent_tag, edge.rec_level, parent_level
            ),
        });
    }
    let inc = parent_level.checked_add(1).ok_or_else(|| ClosureFailure {
        code: "REC_LEVEL_OVERFLOW".into(),
        detail: format!("rec_level overflow at '{}'", edge.parent_tag),
    })?;
    match edge.next_level {
        Some(nl) if nl == inc => Ok(nl),
        Some(nl) => Err(ClosureFailure {
            code: "REC_LEVEL_MISMATCH".into(),
            detail: format!(
                "Edge '{}' has next_level={}, expected {}",
                edge.parent_tag, nl, inc
            ),
        }),
        None => {
            // Legacy initial L0 split (e.g. kg3_f2_r14_m1): children and refutation all at level 0.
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

/// Strictly validate structural closure, obligation binding (minimality & stabilizer rules),
/// absence of `IMP:` / unverified imports, mandatory digests/sizes, record-map exhaustion,
/// embedded target/bound/status fields, and checked `rec_level`s.
pub fn validate_closure_structure(
    obligation: &ProofObligation,
    target_state: &TargetState,
    ver_list: &[VerifiedRecord],
    edges: &[RecubeTreeEdge],
) -> Result<Vec<(LeafSpec, VerifiedRecord)>, Vec<ClosureFailure>> {
    let mut failures: Vec<ClosureFailure> = Vec::new();

    // 1. Validate embedded target_state identity, status, and claimed numeric bound (H4)
    if target_state.target_id != obligation.target_id {
        failures.push(ClosureFailure {
            code: "TARGET_ID_MISMATCH".into(),
            detail: format!(
                "Embedded target_state.target_id '{}' != obligation '{}'",
                target_state.target_id, obligation.target_id
            ),
        });
    }
    if target_state.status == "SAT" || target_state.witness_file.is_some() {
        failures.push(ClosureFailure {
            code: "CONTRADICTORY_SAT_STATUS".into(),
            detail: format!(
                "state.json has contradictory SAT status/witness (status='{}', witness_file={:?})",
                target_state.status, target_state.witness_file
            ),
        });
    }
    if target_state.implied_full_lb_if_unsat != obligation.conditional_full_lb_if_premise_holds {
        failures.push(ClosureFailure {
            code: "CLAIMED_BOUND_MISMATCH".into(),
            detail: format!(
                "state.json claimed implied_full_lb_if_unsat={} != reconstructed {}",
                target_state.implied_full_lb_if_unsat,
                obligation.conditional_full_lb_if_premise_holds
            ),
        });
    }

    // 2. Forbid unproved imports (`IMP:` case-insensitively trimmed, `imported_from`, `imported_verified_count`)
    if target_state.imported_from.is_some() || target_state.imported_verified_count > 0 {
        failures.push(ClosureFailure {
            code: "UNVERIFIED_IMPORT_FORBIDDEN".into(),
            detail: format!(
                "Strict closure forbids imported history (imported_from={:?}, imported_verified_count={})",
                target_state.imported_from, target_state.imported_verified_count
            ),
        });
    }
    for tag in &target_state.verified_tags {
        if is_imp_tag(tag) {
            failures.push(ClosureFailure {
                code: "IMP_TAG_FORBIDDEN".into(),
                detail: format!("Found forbidden tag-only import '{tag}' in verified_tags"),
            });
        } else if !is_safe_tag(tag) {
            failures.push(ClosureFailure {
                code: "UNSAFE_TAG_SYNTAX".into(),
                detail: format!("Tag '{tag}' in verified_tags violates safe tag grammar"),
            });
        }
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

    // 3. Bind geometry strictly against the reconstructed obligation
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

    // 4. Index verified records strictly (no duplicates, no IMP:, mandatory 64-hex digests & sizes,
    //    frozen assume_minimal, and independent root stabilizer policy!)
    let mut ver_map: HashMap<String, VerifiedRecord> = HashMap::with_capacity(ver_list.len());
    for rec in ver_list {
        if is_imp_tag(&rec.branch_tag) {
            failures.push(ClosureFailure {
                code: "IMP_RECORD_FORBIDDEN".into(),
                detail: format!("Verified record '{}' has forbidden IMP: prefix", rec.branch_tag),
            });
            continue;
        }
        if !is_safe_tag(&rec.branch_tag) {
            failures.push(ClosureFailure {
                code: "UNSAFE_TAG_SYNTAX".into(),
                detail: format!("Verified record '{}' violates safe tag grammar", rec.branch_tag),
            });
            continue;
        }
        if !rec.lrat_verified {
            failures.push(ClosureFailure {
                code: "UNVERIFIED_RECORD_FLAG".into(),
                detail: format!("Record '{}' has lrat_verified=false", rec.branch_tag),
            });
        }
        // H2: mandatory 64-hex digests and positive byte sizes
        if !is_valid_sha256_hex(&rec.raw_lrat_sha256) {
            failures.push(ClosureFailure {
                code: "MISSING_OR_INVALID_DIGEST".into(),
                detail: format!(
                    "Record '{}' has invalid raw_lrat_sha256 '{}' (must be 64 lowercase hex)",
                    rec.branch_tag, rec.raw_lrat_sha256
                ),
            });
        }
        if !is_valid_sha256_hex(&rec.lrat_zst_sha256) {
            failures.push(ClosureFailure {
                code: "MISSING_OR_INVALID_DIGEST".into(),
                detail: format!(
                    "Record '{}' has invalid lrat_zst_sha256 '{}' (must be 64 lowercase hex)",
                    rec.branch_tag, rec.lrat_zst_sha256
                ),
            });
        }
        if rec.raw_lrat_bytes == 0 || rec.lrat_zst_bytes == 0 {
            failures.push(ClosureFailure {
                code: "INVALID_PROOF_SIZE".into(),
                detail: format!(
                    "Record '{}' has zero proof byte size (raw={} zst={})",
                    rec.branch_tag, rec.raw_lrat_bytes, rec.lrat_zst_bytes
                ),
            });
        }
        // C1: freeze assume_minimal in the obligation!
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
        // H1: check stabilizer encoding consistency strictly against independently frozen root policy
        if rec.is_refutation {
            if rec.cnf_encoding.is_some() {
                failures.push(ClosureFailure {
                    code: "REFUTATION_ENCODING_FORBIDDEN".into(),
                    detail: format!(
                        "Refutation record '{}' must not carry cnf_encoding {:?}",
                        rec.branch_tag, rec.cnf_encoding
                    ),
                });
            }
        } else {
            let uses_stab = match rec.cnf_encoding.as_deref() {
                None => false,
                Some(enc) => {
                    if enc.contains("stab-h-v1") {
                        failures.push(ClosureFailure {
                            code: "DEPRECATED_STAB_H_V1_FORBIDDEN".into(),
                            detail: format!(
                                "Record '{}' uses deprecated unsound encoding '{enc}'",
                                rec.branch_tag
                            ),
                        });
                        false
                    } else {
                        match crate::cnf::parse_encoding_tag(enc) {
                            Ok((_, stab)) => stab,
                            Err(e) => {
                                failures.push(ClosureFailure {
                                    code: "UNSUPPORTED_ENCODING_TAG".into(),
                                    detail: format!("Record '{}': {e}", rec.branch_tag),
                                });
                                false
                            }
                        }
                    }
                }
            };
            if uses_stab && !obligation.stabilizer_c0 {
                failures.push(ClosureFailure {
                    code: "UNDECLARED_STABILIZER_INJECTION".into(),
                    detail: format!(
                        "Record '{}' uses '{}', but root obligation does not authorize stabilizer_c0",
                        rec.branch_tag,
                        rec.cnf_encoding.as_deref().unwrap_or("")
                    ),
                });
            } else if !uses_stab && obligation.stabilizer_c0 {
                failures.push(ClosureFailure {
                    code: "STABILIZER_POLICY_MISMATCH".into(),
                    detail: format!(
                        "Ordinary leaf '{}' omits '{STAB_H_V2_TAG}', violating root-frozen stabilizer policy",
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

    // 5. Validate recube tree edges strictly (acyclic, safe tags, no IMP:, unique parents & children)
    let mut edge_map: HashMap<String, RecubeTreeEdge> = HashMap::with_capacity(edges.len());
    let mut child_tags_seen: HashSet<String> = HashSet::new();
    let mut ref_tags_seen: HashSet<String> = HashSet::new();
    for e in edges {
        // Explicit IMP: check on every split tag (parent, ref, children) (H4)
        for t in std::iter::once(&e.parent_tag)
            .chain(std::iter::once(&e.ref_tag))
            .chain(e.child_tags.iter())
        {
            if is_imp_tag(t) {
                failures.push(ClosureFailure {
                    code: "IMP_SPLIT_TAG_FORBIDDEN".into(),
                    detail: format!("Split edge carries forbidden IMP: tag '{t}'"),
                });
            }
        }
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

    // 6. Walk EVERY canonical root `0..n_base_branches` recursively, strictly enforcing frozen
    //    `obligation.assume_minimal`, checked `rec_level`s, and collecting consumed verified tags.
    let mut visited: HashSet<String> = HashSet::new();
    let mut consumed_ver_tags: HashSet<String> = HashSet::new();
    let mut required_leaves: Vec<(LeafSpec, VerifiedRecord)> = Vec::new();

    #[allow(clippy::too_many_arguments)]
    fn walk_node(
        spec: LeafSpec,
        obligation: &ProofObligation,
        edge_map: &HashMap<String, RecubeTreeEdge>,
        ver_map: &HashMap<String, VerifiedRecord>,
        visited: &mut HashSet<String>,
        consumed_ver_tags: &mut HashSet<String>,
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
            let ref_rec_level = ver_map.get(&edge.ref_tag).map(|r| r.rec_level);
            let next_level = match checked_strict_next_level(edge, spec.rec_level, ref_rec_level) {
                Ok(nl) => nl,
                Err(fail) => {
                    failures.push(fail);
                    return;
                }
            };
            // Residual refutation obligation (must have local verified proof at matching level!)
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
                    consumed_ver_tags.insert(edge.ref_tag.clone());
                    if !rec.is_refutation || rec.branch_id != spec.branch_id {
                        failures.push(ClosureFailure {
                            code: "REFUTATION_RECORD_MISMATCH".into(),
                            detail: format!("Refutation record '{}' metadata mismatch", edge.ref_tag),
                        });
                    } else if rec.rec_level != next_level {
                        failures.push(ClosureFailure {
                            code: "REC_LEVEL_MISMATCH".into(),
                            detail: format!(
                                "Refutation record '{}' rec_level={} != expected {}",
                                edge.ref_tag, rec.rec_level, next_level
                            ),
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
                    consumed_ver_tags,
                    required_leaves,
                    failures,
                    depth + 1,
                );
            }
        } else if let Some(rec) = ver_map.get(&spec.branch_tag) {
            consumed_ver_tags.insert(spec.branch_tag.clone());
            if rec.is_refutation || rec.branch_id != spec.branch_id {
                failures.push(ClosureFailure {
                    code: "LEAF_RECORD_MISMATCH".into(),
                    detail: format!("Leaf record '{}' metadata mismatch", spec.branch_tag),
                });
            } else if rec.rec_level != spec.rec_level {
                failures.push(ClosureFailure {
                    code: "REC_LEVEL_MISMATCH".into(),
                    detail: format!(
                        "Leaf record '{}' rec_level={} != expected {}",
                        spec.branch_tag, rec.rec_level, spec.rec_level
                    ),
                });
            } else {
                required_leaves.push((spec, rec.clone()));
            }
        } else {
            failures.push(ClosureFailure {
                code: "OPEN_UNPROVED_NODE".into(),
                detail: format!(
                    "Required node '{}' has neither split nor verified proof",
                    spec.branch_tag
                ),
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
            &mut consumed_ver_tags,
            &mut required_leaves,
            &mut failures,
            0,
        );
    }

    // 7. Reject unreachable orphan splits AND unreferenced spare verified records (H4)
    for parent in edge_map.keys() {
        if !visited.contains(parent) {
            failures.push(ClosureFailure {
                code: "UNREACHABLE_SPLIT".into(),
                detail: format!("Split edge '{parent}' is unreachable from canonical roots"),
            });
        }
    }
    for tag in ver_map.keys() {
        if !consumed_ver_tags.contains(tag) {
            failures.push(ClosureFailure {
                code: "UNREFERENCED_VERIFIED_RECORD".into(),
                detail: format!(
                    "Spare unreferenced verified record '{tag}' is not part of the canonical proof tree"
                ),
            });
        }
    }

    // 8. Require exact verified_tags set equality with consumed tree records (no duplicates/extras/missing)
    let mut state_vtags: HashSet<&str> = HashSet::with_capacity(target_state.verified_tags.len());
    for t in &target_state.verified_tags {
        if !state_vtags.insert(t.as_str()) {
            failures.push(ClosureFailure {
                code: "DUPLICATE_VERIFIED_TAG".into(),
                detail: format!("Duplicate tag '{t}' in state.json verified_tags"),
            });
        }
    }
    if state_vtags.len() != consumed_ver_tags.len()
        || consumed_ver_tags
            .iter()
            .any(|t| !state_vtags.contains(t.as_str()))
    {
        failures.push(ClosureFailure {
            code: "VERIFIED_TAGS_SET_MISMATCH".into(),
            detail: format!(
                "state.json verified_tags (unique={}) does not equal exact consumed tree leaf set ({})",
                state_vtags.len(),
                consumed_ver_tags.len()
            ),
        });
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

/// Open a regular (non-symlink) archive file strictly relative to a pinned directory descriptor
/// `lrat_root_fd` using component-by-component `openat(..., O_NOFOLLOW | O_CLOEXEC)` and `fstat`
/// on the opened descriptor, with ZERO separate pathname lookups on ancestors (Audit H2/H3).
/// Never falls back to untrusted `rec.lrat_zst_path`.
fn open_archive_confined_at(
    lrat_root_fd: RawFd,
    target_id: &str,
    branch_tag: &str,
) -> Result<fs::File, String> {
    if !is_safe_tag(branch_tag) || !is_safe_tag(target_id) {
        return Err(format!("Unsafe archive tag '{target_id}/{branch_tag}'"));
    }
    let fname = format!("{branch_tag}.lrat.zst");
    let c_tid = CString::new(target_id.as_bytes())
        .map_err(|_| format!("NUL byte in target_id '{target_id}'"))?;
    let c_fname = CString::new(fname.as_bytes())
        .map_err(|_| format!("NUL byte in archive name '{fname}'"))?;

    let open_regular_at = |dir_fd: RawFd, label: &str| -> Result<Option<fs::File>, String> {
        let fd = unsafe {
            libc::openat(
                dir_fd,
                c_fname.as_ptr(),
                libc::O_RDONLY | libc::O_NOFOLLOW | libc::O_CLOEXEC,
            )
        };
        if fd < 0 {
            let err = std::io::Error::last_os_error();
            if err.kind() == std::io::ErrorKind::NotFound {
                return Ok(None);
            }
            if err.raw_os_error() == Some(libc::ELOOP) {
                return Err(format!(
                    "Archive candidate '{label}' is a symlink (forbidden under openat O_NOFOLLOW)"
                ));
            }
            return Err(format!("Failed opening archive '{label}': {err}"));
        }
        let file = fs::File::from(unsafe { OwnedFd::from_raw_fd(fd) });
        let fd_md = file
            .metadata()
            .map_err(|e| format!("Failed fstat on archive '{label}': {e}"))?;
        if !fd_md.file_type().is_file() {
            return Err(format!(
                "Archive candidate '{label}' is not a regular file (special files forbidden)"
            ));
        }
        Ok(Some(file))
    };

    // 1. Try `<lrat_root_fd>/<target_id>/<branch_tag>.lrat.zst` strictly via `openat`.
    let sub_fd = unsafe {
        libc::openat(
            lrat_root_fd,
            c_tid.as_ptr(),
            libc::O_RDONLY | libc::O_DIRECTORY | libc::O_NOFOLLOW | libc::O_CLOEXEC,
        )
    };
    if sub_fd >= 0 {
        let sub_owned = unsafe { OwnedFd::from_raw_fd(sub_fd) };
        if let Some(file) = open_regular_at(sub_owned.as_raw_fd(), &format!("{target_id}/{fname}"))?
        {
            return Ok(file);
        }
    } else {
        let err = std::io::Error::last_os_error();
        if err.kind() != std::io::ErrorKind::NotFound {
            if err.raw_os_error() == Some(libc::ELOOP)
                || err.raw_os_error() == Some(libc::ENOTDIR)
            {
                return Err(format!(
                    "Archive subdirectory '{target_id}' is a symlink or non-directory (forbidden under openat O_NOFOLLOW)"
                ));
            }
            return Err(format!(
                "Failed opening archive subdirectory '{target_id}': {err}"
            ));
        }
    }

    // 2. Fallback: `<lrat_root_fd>/<branch_tag>.lrat.zst` directly inside the pinned root FD.
    if let Some(file) = open_regular_at(lrat_root_fd, &fname)? {
        return Ok(file);
    }

    Err(format!(
        "Missing regular .lrat.zst archive for '{branch_tag}' under confined archive root"
    ))
}

fn sha256_file_fd(file: &mut fs::File) -> std::io::Result<String> {
    let mut hasher = Sha256::new();
    let mut buf = vec![0u8; 1 << 20];
    loop {
        let n = file.read(&mut buf)?;
        if n == 0 {
            break;
        }
        hasher.update(&buf[..n]);
    }
    let dig = hasher.finalize();
    let mut hex = String::with_capacity(64);
    for b in dig {
        use std::fmt::Write as _;
        let _ = write!(hex, "{:02x}", b);
    }
    Ok(hex)
}

struct VerifiedPredecessor {
    ctx: TargetContext,
    summary: PredecessorGroundingSummary,
    chain: Vec<PredecessorGroundingSummary>,
}

struct LeafReplayDigest {
    branch_tag: String,
    branch_id: usize,
    is_refutation: bool,
    rec_level: usize,
    cnf_encoding: Option<String>,
    leaf_cnf_sha256: String,
    raw_lrat_bytes: u64,
    raw_lrat_sha256: String,
    lrat_zst_bytes: u64,
    lrat_zst_sha256: String,
    check_cpu_sec: f64,
}

#[allow(clippy::too_many_arguments)]
fn compute_manifest_sha256(
    obligation: &ProofObligation,
    lower_bound_established: bool,
    conclusion_kind: &str,
    established_core_lb: Option<usize>,
    established_full_lb: Option<usize>,
    checker_sha256: &str,
    zstd_sha256: &str,
    predecessor_chain: &[PredecessorGroundingSummary],
    edges: &[RecubeTreeEdge],
    leaves: &mut [LeafReplayDigest],
) -> String {
    leaves.sort_by(|a, b| a.branch_tag.cmp(&b.branch_tag));
    let mut sorted_edges: Vec<&RecubeTreeEdge> = edges.iter().collect();
    sorted_edges.sort_by(|a, b| a.parent_tag.cmp(&b.parent_tag));

    let mut h = Sha256::new();
    h.update(b"frontier-strict-manifest-v2\n");
    h.update(format!(
        "obligation target={} q={} core_rank={} peel={} cond_lb={} dims={:?} perm={:?} core_sha={} roots={} am={} am_src={} stab={} stab_policy={}\n",
        obligation.target_id,
        obligation.q,
        obligation.core_rank,
        obligation.peel_cost,
        obligation.conditional_full_lb_if_premise_holds,
        obligation.core_dims,
        obligation.mode_perm,
        obligation.core_tensor_sha256,
        obligation.n_base_branches,
        u8::from(obligation.assume_minimal),
        obligation.minimality_source,
        u8::from(obligation.stabilizer_c0),
        obligation.stabilizer_policy,
    ));
    h.update(format!(
        "verdict established={} kind={} est_core_lb={:?} est_full_lb={:?}\n",
        u8::from(lower_bound_established),
        conclusion_kind,
        established_core_lb,
        established_full_lb,
    ));
    h.update(format!(
        "tools checker_sha256={} zstd_sha256={}\n",
        checker_sha256, zstd_sha256
    ));
    h.update(format!("predecessors count={}\n", predecessor_chain.len()));
    for p in predecessor_chain {
        h.update(format!(
            "pred target={} am={} stab={} rank={} est_core_lb={} core_sha={} leaves={} manifest={} checker={} zstd={}\n",
            p.target_id,
            u8::from(p.assume_minimal),
            u8::from(p.stabilizer_c0),
            p.core_rank,
            p.established_core_lower_bound,
            p.core_tensor_sha256,
            p.verified_leaves,
            p.manifest_sha256,
            p.checker_sha256,
            p.zstd_sha256,
        ));
    }
    h.update(format!("edges count={}\n", sorted_edges.len()));
    for e in sorted_edges {
        h.update(format!(
            "edge parent={} bid={} lvl={} next={:?} ref={} children={:?} cubes={:?}\n",
            e.parent_tag,
            e.branch_id,
            e.rec_level,
            e.next_level,
            e.ref_tag,
            e.child_tags,
            e.cubes,
        ));
    }
    h.update(format!("leaves count={}\n", leaves.len()));
    for leaf in leaves.iter() {
        h.update(format!(
            "leaf tag={} bid={} ref={} lvl={} enc={} cnf={} raw_bytes={} raw_sha={} zst_bytes={} zst_sha={}\n",
            leaf.branch_tag,
            leaf.branch_id,
            u8::from(leaf.is_refutation),
            leaf.rec_level,
            leaf.cnf_encoding.as_deref().unwrap_or("base"),
            leaf.leaf_cnf_sha256,
            leaf.raw_lrat_bytes,
            leaf.raw_lrat_sha256,
            leaf.lrat_zst_bytes,
            leaf.lrat_zst_sha256,
        ));
    }
    let dig = h.finalize();
    let mut hex = String::with_capacity(64);
    for b in dig {
        use std::fmt::Write as _;
        let _ = write!(hex, "{:02x}", b);
    }
    hex
}

struct VerifiedPinnedBinary {
    sha256: String,
    canonical_path: PathBuf,
    _file: fs::File,
}

fn require_pinned_binary_sha256(
    role: &str,
    path: &Path,
    expected: Option<&str>,
) -> Result<VerifiedPinnedBinary, String> {
    // H2/H3: enforce protected parent directory chain (walking both lexical alias and symlink
    // target chains without premature canonicalization) and non-writable binary permissions,
    // compute SHA-256 directly on the opened descriptor, and retain the verified canonical path
    // and descriptor for execution.
    let (mut bin_file, canonical_path) = verify_protected_file_and_parents(path).map_err(|e| {
        if e.kind() == std::io::ErrorKind::NotFound {
            format!(
                "Required external {role} executable not found at {}: {e}",
                path.display()
            )
        } else {
            format!(
                "Unsafe permissions or parent directory chain on external {role} {}: {e}",
                path.display()
            )
        }
    })?;
    let got = sha256_file_fd(&mut bin_file)
        .map_err(|e| format!("Failed hashing external {role} {}: {e}", canonical_path.display()))?;
    if !is_valid_sha256_hex(&got) {
        return Err(format!(
            "Unexpected non-64-hex SHA-256 '{got}' for external {role}"
        ));
    }
    let pinned = expected.ok_or_else(|| {
        format!(
            "Strict closure requires an explicit SHA-256 pin for external {role} (resolved {} has sha256={got})",
            canonical_path.display()
        )
    })?;
    let p_norm = pinned.trim().to_ascii_lowercase();
    if !is_valid_sha256_hex(&p_norm) {
        return Err(format!(
            "Invalid SHA-256 pin '{pinned}' for external {role} (must be 64 hex chars)"
        ));
    }
    if got != p_norm {
        return Err(format!(
            "External {role} SHA-256 mismatch: expected={p_norm} got={got} ({})",
            canonical_path.display()
        ));
    }
    Ok(VerifiedPinnedBinary {
        sha256: got,
        canonical_path,
        _file: bin_file,
    })
}

/// Full end-to-end strict Rust closure & LRAT replay verification.
///
/// Writes the resulting report atomically to a fresh non-existent `cfg.out_path`.
/// Enforces:
/// - Strict predecessor chain contract (C1): `m0` targets forbid predecessors; `m1` predecessor
///   chains must start with an `m0` base on the identical reconstructed core, advance strictly by
///   `+1` rank per distinct `m1` step, and end at `target_rank - 1`.
/// - Explicit stabilizer policy binding on target and every predecessor (H1).
/// - Mandatory SHA-256 pinning of BOTH external `lrat-check` and `zstd` binaries (H2/H3).
/// - By default (`allow_conditional == false`), ungrounded `m1` closures fail (`passed == false`)
///   so conditional tree closures cannot silently pass a publication gate with exit code 0 (C1).
pub fn run_strict_closure_audit(cfg: StrictClosureConfig) -> Result<StrictClosureReport, String> {
    // H2/H3: verify protected output parent chain (both lexical alias and symlink target paths)
    // BEFORE checking existence or running replay, and refuse to overwrite any existing entry
    // (even a dangling symlink) relative to the verified parent descriptor.
    let out_fname = cfg.out_path.file_name().ok_or_else(|| {
        format!(
            "Output report path {} has no file name",
            cfg.out_path.display()
        )
    })?;
    let c_out_fname = CString::new(out_fname.as_bytes()).map_err(|_| {
        format!(
            "Output report path {} contains NUL byte",
            cfg.out_path.display()
        )
    })?;
    let out_parent = cfg
        .out_path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("."));
    let (out_prefix_fd, _out_prefix_canon, out_parent_existed) =
        verify_protected_existing_prefix(out_parent).map_err(|e| {
            format!(
                "Unsafe output parent directory chain for {}: {e}",
                cfg.out_path.display()
            )
        })?;
    if out_parent_existed {
        let mut st: libc::stat = unsafe { std::mem::zeroed() };
        if unsafe {
            libc::fstatat(
                out_prefix_fd.as_raw_fd(),
                c_out_fname.as_ptr(),
                &mut st,
                libc::AT_SYMLINK_NOFOLLOW,
            )
        } == 0
        {
            return Err(format!(
                "Output report path {} already exists; specify a fresh --out path",
                cfg.out_path.display()
            ));
        }
    }
    drop(out_prefix_fd);

    // C1: Validate target obligation & strict predecessor chain structure BEFORE replaying!
    let target_ctx = build_target_context_fresh(&cfg.target_id)?;
    let (target_am, _) = resolve_obligation_minimality(&target_ctx, cfg.expected_assume_minimal)?;

    if !target_am && !cfg.predecessors.is_empty() {
        return Err(format!(
            "Unconditional m0 target '{}' forbids --predecessor arguments (got {})",
            cfg.target_id,
            cfg.predecessors.len()
        ));
    }

    if !cfg.predecessors.is_empty() {
        let mut seen_tids: HashSet<String> = HashSet::with_capacity(cfg.predecessors.len());
        let mut prev_rank: Option<usize> = None;
        for (idx, pred) in cfg.predecessors.iter().enumerate() {
            if !seen_tids.insert(pred.target_id.clone()) {
                return Err(format!(
                    "Duplicate or revisiting predecessor '{}' in --predecessor chain",
                    pred.target_id
                ));
            }
            if pred.target_id == cfg.target_id {
                return Err(format!(
                    "Predecessor '{}' cannot equal target '{}'",
                    pred.target_id, cfg.target_id
                ));
            }
            if pred.expected_stabilizer_c0.is_none() {
                return Err(format!(
                    "Predecessor '{}' missing explicit stabilizer_c0 policy binding (H1)",
                    pred.target_id
                ));
            }
            let pred_ctx = build_target_context_fresh(&pred.target_id)?;
            let (pred_am, _) =
                resolve_obligation_minimality(&pred_ctx, pred.expected_assume_minimal)?;
            if !same_reconstructed_core(&pred_ctx, &target_ctx) {
                return Err(format!(
                    "Predecessor '{}' core tensor differs from target '{}' core tensor",
                    pred.target_id, cfg.target_id
                ));
            }
            if idx == 0 {
                if pred_am {
                    return Err(format!(
                        "Predecessor chain must start with an unconditional m0 base, but first link '{}' is m1",
                        pred.target_id
                    ));
                }
            } else {
                if !pred_am {
                    return Err(format!(
                        "Predecessor link #{} ('{}') after m0 base must be an m1 step, not m0",
                        idx + 1,
                        pred.target_id
                    ));
                }
                let expected_rank = prev_rank
                    .and_then(|r| r.checked_add(1))
                    .ok_or_else(|| "Predecessor rank overflow".to_string())?;
                if pred_ctx.core_rank != expected_rank {
                    return Err(format!(
                        "Predecessor chain rank step invalid at '{}': expected core_rank={}, got {} (must be strictly prev_rank + 1)",
                        pred.target_id, expected_rank, pred_ctx.core_rank
                    ));
                }
            }
            prev_rank = Some(pred_ctx.core_rank);
        }
        let expected_final_rank = target_ctx.core_rank.checked_sub(1).ok_or_else(|| {
            format!(
                "Target '{}' core_rank={} cannot have a predecessor",
                cfg.target_id, target_ctx.core_rank
            )
        })?;
        if prev_rank != Some(expected_final_rank) {
            return Err(format!(
                "Predecessor chain must end at core_rank={} (target_rank - 1), but ended at {:?}",
                expected_final_rank, prev_rank
            ));
        }
    }

    // Independently replay the validated predecessor chain in order (never trusting JSON files).
    let mut grounded_pred: Option<VerifiedPredecessor> = None;
    for pred in &cfg.predecessors {
        let pred_cfg = StrictClosureConfig {
            repo_root: cfg.repo_root.clone(),
            run_dir: pred.run_dir.clone(),
            target_id: pred.target_id.clone(),
            lrat_dir: pred.lrat_dir.clone(),
            specs_cache_dir: PathBuf::new(),
            base_cache_dir: PathBuf::new(),
            tmp_dir: cfg.tmp_dir.clone(),
            out_path: PathBuf::new(),
            workers: cfg.workers,
            pin_mode: cfg.pin_mode,
            timeout_sec: cfg.timeout_sec,
            expected_assume_minimal: pred.expected_assume_minimal,
            expected_stabilizer_c0: pred.expected_stabilizer_c0,
            expected_checker_sha256: cfg.expected_checker_sha256.clone(),
            expected_zstd_sha256: cfg.expected_zstd_sha256.clone(),
            allow_conditional: false,
            predecessors: Vec::new(),
        };
        let (pred_ctx, pred_rep) =
            run_strict_closure_audit_inner(&pred_cfg, grounded_pred.as_ref())?;
        if !pred_rep.passed || !pred_rep.tree_closed || !pred_rep.lower_bound_established {
            return Err(format!(
                "Predecessor '{}' failed to establish lower bound (passed={}, tree_closed={}, lower_bound_established={}, failures={})",
                pred.target_id,
                pred_rep.passed,
                pred_rep.tree_closed,
                pred_rep.lower_bound_established,
                pred_rep.failures.len()
            ));
        }
        let est_core_lb = pred_rep.established_core_lower_bound.ok_or_else(|| {
            format!(
                "Predecessor '{}' missing established_core_lower_bound",
                pred.target_id
            )
        })?;
        let summary = PredecessorGroundingSummary {
            target_id: pred_rep.obligation.target_id.clone(),
            assume_minimal: pred_rep.obligation.assume_minimal,
            stabilizer_c0: pred_rep.obligation.stabilizer_c0,
            core_rank: pred_rep.obligation.core_rank,
            established_core_lower_bound: est_core_lb,
            core_tensor_sha256: pred_rep.obligation.core_tensor_sha256.clone(),
            verified_leaves: pred_rep.verified_leaves,
            manifest_sha256: pred_rep.manifest_sha256.clone(),
            checker_sha256: pred_rep.checker_sha256.clone(),
            zstd_sha256: pred_rep.zstd_sha256.clone(),
        };
        let mut chain = pred_rep.predecessor_chain;
        chain.push(summary.clone());
        grounded_pred = Some(VerifiedPredecessor {
            ctx: pred_ctx,
            summary,
            chain,
        });
    }

    let (_ctx, report) = run_strict_closure_audit_inner(&cfg, grounded_pred.as_ref())?;

    // H2/H3: checked atomic write to fresh non-existent path inside verified protected dir.
    let written_out_path = atomic_write_fresh_json(&cfg.out_path, &report, false)
        .map_err(|e| format!("Failed writing fresh report {}: {e}", cfg.out_path.display()))?;

    outln!(
        "[STRICT_CLOSURE] target={} passed={} tree_closed={} lower_bound_established={} conclusion={} established_full_lb={:?} roots={}/{} leaves={}/{} failed={} missing={} wall={:.2}s check_cpu={:.2}s out={}",
        cfg.target_id,
        report.passed,
        report.tree_closed,
        report.lower_bound_established,
        report.conclusion_kind,
        report.established_full_lower_bound,
        report.closed_roots,
        report.total_roots,
        report.verified_leaves,
        report.required_leaves,
        report.failed_leaves,
        report.missing_leaves,
        report.wall_sec,
        report.check_cpu_sec,
        written_out_path.display()
    );
    Ok(report)
}

fn run_strict_closure_audit_inner(
    cfg: &StrictClosureConfig,
    verified_pred: Option<&VerifiedPredecessor>,
) -> Result<(TargetContext, StrictClosureReport), String> {
    let t0 = Instant::now();
    // H2/H3: enforce protected parent directory chain (both lexical alias and symlink target
    // chains), create missing tail dirs directly inside the verified FD, and create our exclusive
    // private 0o700 scratch directory via `mkdirat` on the verified FD using its canonical path.
    let (tmp_dir_fd, tmp_dir_canon) = ensure_protected_dir_chain(&cfg.tmp_dir).map_err(|e| {
        format!(
            "Unsafe scratch parent directory chain for {}: {e}",
            cfg.tmp_dir.display()
        )
    })?;
    let scratch = Scratch::new_in_verified_dir(&tmp_dir_fd, &tmp_dir_canon)
        .map_err(|e| format!("Failed creating exclusive private scratch dir: {e}"))?;
    drop(tmp_dir_fd);

    let mut tools = ToolPaths::from_repo_root(&cfg.repo_root);
    // H2/H3: hash, pin, and retain verified canonical paths + descriptors for BOTH external
    // executables (`lrat-check-frontier` and `zstd`), so execution NEVER reuses an alias path!
    let checker_bin = require_pinned_binary_sha256(
        "lrat_checker",
        &tools.lrat_check,
        cfg.expected_checker_sha256.as_deref(),
    )?;
    let zstd_bin = require_pinned_binary_sha256(
        "zstd_decompressor",
        &tools.zstd,
        cfg.expected_zstd_sha256.as_deref(),
    )?;
    tools.lrat_check = checker_bin.canonical_path.clone();
    tools.zstd = zstd_bin.canonical_path.clone();
    let checker_sha = checker_bin.sha256.clone();
    let zstd_sha = zstd_bin.sha256.clone();
    let trusted_external_binaries = vec![
        TrustedExternalBinary {
            role: "lrat_checker".to_string(),
            path: tools.lrat_check.display().to_string(),
            sha256: checker_sha.clone(),
        },
        TrustedExternalBinary {
            role: "zstd_decompressor".to_string(),
            path: tools.zstd.display().to_string(),
            sha256: zstd_sha.clone(),
        },
    ];

    // 1. Freshly reconstruct the mathematical target obligation purely in memory (zero disk cache).
    let ctx = build_target_context_fresh(&cfg.target_id)?;
    let (assume_minimal, minimality_source) =
        resolve_obligation_minimality(&ctx, cfg.expected_assume_minimal)?;
    let core_sha = core_tensor_sha256(&ctx);

    // If a predecessor was supplied, verify identical reconstructed core AND exact rank discharge!
    let mut pred_grounding_ok = false;
    let mut pred_chain: Vec<PredecessorGroundingSummary> = Vec::new();
    if let Some(vp) = verified_pred {
        if !assume_minimal {
            return Err(format!(
                "Unconditional m0 target '{}' cannot accept a predecessor",
                ctx.target_id
            ));
        }
        if !same_reconstructed_core(&vp.ctx, &ctx) {
            return Err(format!(
                "Predecessor '{}' core tensor (sha={}) differs from target '{}' core tensor (sha={})",
                vp.summary.target_id, vp.summary.core_tensor_sha256, ctx.target_id, core_sha
            ));
        }
        if vp.summary.core_rank.checked_add(1) != Some(ctx.core_rank)
            || vp.summary.established_core_lower_bound != ctx.core_rank
        {
            return Err(format!(
                "Predecessor '{}' (core_rank={}, established_core_lb={}) does not strictly discharge m1 premise core_rank >= {} for '{}'",
                vp.summary.target_id,
                vp.summary.core_rank,
                vp.summary.established_core_lower_bound,
                ctx.core_rank,
                ctx.target_id
            ));
        }
        pred_grounding_ok = true;
        pred_chain = vp.chain.clone();
    }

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

    // H1: require explicit stabilizer policy binding; never let state.json self-declare it!
    let (stabilizer_c0, stabilizer_policy) =
        resolve_stabilizer_policy(target_state, cfg.expected_stabilizer_c0)?;

    let obligation = ProofObligation {
        target_id: ctx.target_id.clone(),
        q: ctx.q,
        core_rank: ctx.core_rank,
        peel_cost: ctx.peel_cost,
        conditional_full_lb_if_premise_holds: ctx.implied_full_lb_if_unsat,
        core_dims: ctx.tc.dims,
        mode_perm: ctx.mode_perm,
        core_tensor_sha256: core_sha.clone(),
        n_base_branches: ctx.branch_specs.len(),
        assume_minimal,
        minimality_source: minimality_source.to_string(),
        stabilizer_c0,
        stabilizer_policy,
    };

    let mut failures: Vec<ClosureFailure> = Vec::new();
    let required_leaves = match validate_closure_structure(&obligation, target_state, &ver_list, &edges)
    {
        Ok(leaves) => leaves,
        Err(errs) => {
            let report = StrictClosureReport {
                ts: utc_now_iso(),
                passed: false,
                tree_closed: false,
                lower_bound_established: false,
                conclusion_kind: "FAILED".to_string(),
                established_core_lower_bound: None,
                established_full_lower_bound: None,
                conditional_premise: None,
                predecessor_chain: Vec::new(),
                obligation,
                total_roots: ctx.branch_specs.len(),
                closed_roots: 0,
                total_splits: edges.len(),
                required_leaves: 0,
                verified_leaves: 0,
                failed_leaves: 0,
                missing_leaves: 0,
                manifest_sha256: String::new(),
                checker_path: tools.lrat_check.display().to_string(),
                checker_sha256: checker_sha,
                zstd_path: tools.zstd.display().to_string(),
                zstd_sha256: zstd_sha,
                trusted_external_binaries,
                wall_sec: (t0.elapsed().as_secs_f64() * 1000.0).round() / 1000.0,
                check_cpu_sec: 0.0,
                failures: errs,
            };
            return Ok((ctx, report));
        }
    };

    // 2. Pin archive root directory descriptor once via component-by-component O_NOFOLLOW (H2/H3)
    let lrat_root_fd = Arc::new(open_dir_chain_nofollow(&cfg.lrat_dir).map_err(|e| {
        format!(
            "Failed opening confined archive root directory {}: {e}",
            cfg.lrat_dir.display()
        )
    })?);

    // 3. Purely in-memory fresh context, layout, base CNFs, contractions & stabilizers (H3)
    let cache = Arc::new(BaseCnfCache::new_in_memory(cfg.repo_root.clone()));
    let mut needed_bids: Vec<usize> = required_leaves.iter().map(|(s, _)| s.branch_id).collect();
    needed_bids.sort_unstable();
    needed_bids.dedup();
    cache.preload_target_branches(&cfg.target_id, &needed_bids, obligation.assume_minimal)?;

    // 4. Queue every required leaf for descriptor-relative openat O_NOFOLLOW snapshot + replay
    let replay_jobs: Vec<(usize, LeafSpec, VerifiedRecord)> = required_leaves
        .iter()
        .enumerate()
        .map(|(job_idx, (spec, rec))| (job_idx, spec.clone(), rec.clone()))
        .collect();

    let n_workers = cfg.workers.max(1).min(replay_jobs.len().max(1));
    let cpus = discover_cpus(cfg.pin_mode);
    let stop = Arc::new(AtomicBool::new(false));
    let (tx_job, rx_job) = bounded::<(usize, LeafSpec, VerifiedRecord)>(n_workers * 4);
    let (tx_res, rx_res) = bounded::<Result<LeafReplayDigest, ClosureFailure>>(n_workers * 4);

    let mut handles = Vec::with_capacity(n_workers);
    for w in 0..n_workers {
        let rx = rx_job.clone();
        let tx = tx_res.clone();
        let tools_c = tools.clone();
        let cache_c = Arc::clone(&cache);
        let lrat_root_fd_c = Arc::clone(&lrat_root_fd);
        let scratch_dir = scratch.0.clone();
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
            while let Ok((job_idx, spec, rec)) = rx.recv() {
                let res = replay_one_strict(
                    &tools_c,
                    &cache_c,
                    lrat_root_fd_c.as_raw_fd(),
                    &scratch_dir,
                    job_idx,
                    &spec,
                    &rec,
                    to_sec,
                    &stop_c,
                );
                if tx.send(res).is_err() {
                    break;
                }
            }
            set_worker_pin_cpu(None);
        }));
    }
    // H6: drop parent's unused receiver & sender endpoints so feeder cannot stall if workers panic!
    drop(rx_job);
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
    let mut missing_leaves = 0usize;
    let mut check_cpu_sec = 0.0f64;
    let mut leaf_digests: Vec<LeafReplayDigest> = Vec::with_capacity(required_leaves.len());
    for res in rx_res {
        match res {
            Ok(dig) => {
                verified_leaves += 1;
                check_cpu_sec += dig.check_cpu_sec;
                leaf_digests.push(dig);
            }
            Err(fail) => {
                if fail.code == "MISSING_OR_CONFINED_ARCHIVE_ERR" {
                    missing_leaves += 1;
                } else {
                    failed_leaves += 1;
                }
                failures.push(fail);
            }
        }
    }
    // H6: propagate feeder and worker join panics explicitly!
    if feeder.join().is_err() {
        failures.push(ClosureFailure {
            code: "FEEDER_PANIC".into(),
            detail: "Strict closure job feeder thread panicked".into(),
        });
    }
    for (idx, h) in handles.into_iter().enumerate() {
        if h.join().is_err() {
            failures.push(ClosureFailure {
                code: "WORKER_PANIC".into(),
                detail: format!("Strict closure worker thread {idx} panicked"),
            });
        }
    }
    drop(scratch);
    drop(checker_bin);
    drop(zstd_bin);

    let tree_closed = failures.is_empty()
        && missing_leaves == 0
        && failed_leaves == 0
        && verified_leaves == required_leaves.len();

    // C1: Separate tree_closed from lower_bound_established!
    // - m0: tree_closed directly establishes core_rank >= r + 1 and full_rank >= peel_cost + r + 1.
    // - m1: establishes lower bound ONLY if a freshly replayed predecessor chain on the identical
    //   reconstructed core discharged core_rank >= r.
    let lower_bound_established = tree_closed && (!obligation.assume_minimal || pred_grounding_ok);
    let (conclusion_kind, established_core_lb, established_full_lb, conditional_premise) =
        if !tree_closed {
            ("FAILED".to_string(), None, None, None)
        } else if !obligation.assume_minimal {
            (
                "UNCONDITIONAL_LOWER_BOUND".to_string(),
                Some(obligation.core_rank + 1),
                Some(obligation.conditional_full_lb_if_premise_holds),
                None,
            )
        } else if pred_grounding_ok {
            (
                "GROUNDED_M1_LOWER_BOUND".to_string(),
                Some(obligation.core_rank + 1),
                Some(obligation.conditional_full_lb_if_premise_holds),
                None,
            )
        } else {
            (
                "CONDITIONAL_TREE_CLOSURE_ONLY".to_string(),
                None,
                None,
                Some(format!(
                    "Conditional m1 closure only: requires verified predecessor closure establishing core_rank >= {} on identical core_tensor_sha256={}",
                    obligation.core_rank, obligation.core_tensor_sha256
                )),
            )
        };

    // C1: By default (`allow_conditional == false`), an ungrounded m1 conditional closure MUST
    // NOT pass a publication gate with exit code 0!
    if tree_closed && !lower_bound_established && !cfg.allow_conditional {
        failures.push(ClosureFailure {
            code: "UNGROUNDED_M1_LOWER_BOUND".into(),
            detail: format!(
                "Target '{}' closed conditionally under m1 without a verified predecessor chain establishing core_rank >= {}; pass --predecessor to ground the lower bound or --allow-conditional for diagnostic-only tree closure",
                obligation.target_id, obligation.core_rank
            ),
        });
    }
    let passed = tree_closed && (lower_bound_established || cfg.allow_conditional);

    let manifest_sha256 = if tree_closed {
        compute_manifest_sha256(
            &obligation,
            lower_bound_established,
            &conclusion_kind,
            established_core_lb,
            established_full_lb,
            &checker_sha,
            &zstd_sha,
            &pred_chain,
            &edges,
            &mut leaf_digests,
        )
    } else {
        String::new()
    };

    let report = StrictClosureReport {
        ts: utc_now_iso(),
        passed,
        tree_closed,
        lower_bound_established,
        conclusion_kind,
        established_core_lower_bound: established_core_lb,
        established_full_lower_bound: established_full_lb,
        conditional_premise,
        predecessor_chain: pred_chain,
        obligation,
        total_roots: ctx.branch_specs.len(),
        closed_roots: if tree_closed { ctx.branch_specs.len() } else { 0 },
        total_splits: edges.len(),
        required_leaves: required_leaves.len(),
        verified_leaves,
        failed_leaves,
        missing_leaves,
        manifest_sha256,
        checker_path: tools.lrat_check.display().to_string(),
        checker_sha256: checker_sha,
        zstd_path: tools.zstd.display().to_string(),
        zstd_sha256: zstd_sha,
        trusted_external_binaries,
        wall_sec: (t0.elapsed().as_secs_f64() * 1000.0).round() / 1000.0,
        check_cpu_sec: (check_cpu_sec * 1000.0).round() / 1000.0,
        failures,
    };

    Ok((ctx, report))
}

#[allow(clippy::too_many_arguments)]
fn replay_one_strict(
    tools: &ToolPaths,
    cache: &BaseCnfCache,
    lrat_root_fd: RawFd,
    scratch_dir: &Path,
    job_idx: usize,
    spec: &LeafSpec,
    rec: &VerifiedRecord,
    timeout_sec: f64,
    stop: &AtomicBool,
) -> Result<LeafReplayDigest, ClosureFailure> {
    let mk_err = |code: &str, detail: String| ClosureFailure {
        code: code.to_string(),
        detail: format!("{}: {detail}", spec.branch_tag),
    };

    // 1. Mandatory compressed archive byte-size & SHA-256 verification via descriptor-relative
    //    `openat(..., O_NOFOLLOW)` snapshot into our private 0o700 scratch dir (zero TOCTOU).
    if !is_valid_sha256_hex(&rec.lrat_zst_sha256) || rec.lrat_zst_bytes == 0 {
        return Err(mk_err(
            "MISSING_OR_INVALID_DIGEST",
            "Missing mandatory lrat_zst_sha256 or lrat_zst_bytes".into(),
        ));
    }
    let mut arch_file =
        open_archive_confined_at(lrat_root_fd, &spec.target_id, &spec.branch_tag)
            .map_err(|detail| mk_err("MISSING_OR_CONFINED_ARCHIVE_ERR", detail))?;
    let arch_md = arch_file
        .metadata()
        .map_err(|e| mk_err("ARCHIVE_STAT_ERR", e.to_string()))?;
    if !arch_md.file_type().is_file() {
        return Err(mk_err(
            "ARCHIVE_NOT_REGULAR",
            "Archive is not a regular file".into(),
        ));
    }
    if arch_md.len() != rec.lrat_zst_bytes {
        return Err(mk_err(
            "ZST_SIZE_MISMATCH",
            format!("expected={} got={}", rec.lrat_zst_bytes, arch_md.len()),
        ));
    }

    // H3: opaque internally allocated filenames inside private 0o700 scratch dir!
    // Raw descendant tag strings NEVER enter filesystem paths.
    let stem = format!("leaf_{job_idx:06}");
    let snapshot_zst_path = scratch_dir.join(format!("{stem}.lrat.zst"));
    let cnf_path = scratch_dir.join(format!("{stem}.cnf"));
    let lrat_path = scratch_dir.join(format!("{stem}.lrat"));
    let out_path = scratch_dir.join(format!("{stem}.lcout"));
    let err_path = scratch_dir.join(format!("{stem}.lcerr"));

    let cleanup = || {
        let _ = fs::remove_file(&snapshot_zst_path);
        let _ = fs::remove_file(&cnf_path);
        let _ = fs::remove_file(&lrat_path);
        let _ = fs::remove_file(&out_path);
        let _ = fs::remove_file(&err_path);
    };

    let (copied_zst_bytes, got_zst) = {
        let mut snap = OpenOptions::new()
            .write(true)
            .create_new(true)
            .custom_flags(libc::O_NOFOLLOW)
            .open(&snapshot_zst_path)
            .map_err(|e| {
                cleanup();
                mk_err("SNAPSHOT_CREATE_ERR", e.to_string())
            })?;
        let mut hasher = Sha256::new();
        let mut buf = vec![0u8; 1 << 18];
        let mut total = 0u64;
        loop {
            let n = arch_file.read(&mut buf).map_err(|e| {
                cleanup();
                mk_err("ARCHIVE_READ_ERR", e.to_string())
            })?;
            if n == 0 {
                break;
            }
            total = total.checked_add(n as u64).ok_or_else(|| {
                cleanup();
                mk_err("ZST_SIZE_OVERFLOW", "Compressed archive byte count overflow".into())
            })?;
            if total > rec.lrat_zst_bytes {
                cleanup();
                return Err(mk_err(
                    "ZST_SIZE_MISMATCH",
                    format!("expected={} got>{}", rec.lrat_zst_bytes, total),
                ));
            }
            hasher.update(&buf[..n]);
            snap.write_all(&buf[..n]).map_err(|e| {
                cleanup();
                mk_err("SNAPSHOT_WRITE_ERR", e.to_string())
            })?;
        }
        snap.flush().map_err(|e| {
            cleanup();
            mk_err("SNAPSHOT_FLUSH_ERR", e.to_string())
        })?;
        let dig = hasher.finalize();
        let mut hex = String::with_capacity(64);
        for b in dig {
            use std::fmt::Write as _;
            let _ = write!(hex, "{:02x}", b);
        }
        (total, hex)
    };
    drop(arch_file);

    if copied_zst_bytes != rec.lrat_zst_bytes {
        cleanup();
        return Err(mk_err(
            "ZST_SIZE_MISMATCH",
            format!("expected={} got={copied_zst_bytes}", rec.lrat_zst_bytes),
        ));
    }
    if got_zst != rec.lrat_zst_sha256 {
        cleanup();
        return Err(mk_err(
            "ZST_SHA256_MISMATCH",
            format!("expected={} got={got_zst}", rec.lrat_zst_sha256),
        ));
    }

    let bd = cache
        .get(&spec.target_id, spec.branch_id, spec.assume_minimal)
        .map_err(|e| {
            cleanup();
            mk_err("BASE_CNF_ERR", e)
        })?;

    if let Err(e) =
        cache.write_job_exclusive(&bd, spec, rec.cnf_encoding.as_deref(), None, &cnf_path)
    {
        cleanup();
        return Err(mk_err("WRITE_CNF_ERR", e.to_string()));
    }
    let leaf_cnf_sha256 = {
        let mut cf = OpenOptions::new()
            .read(true)
            .custom_flags(libc::O_NOFOLLOW | libc::O_CLOEXEC)
            .open(&cnf_path)
            .map_err(|e| {
                cleanup();
                mk_err("CNF_SHA256_ERR", e.to_string())
            })?;
        match sha256_file_fd(&mut cf) {
            Ok(h) => h,
            Err(e) => {
                cleanup();
                return Err(mk_err("CNF_SHA256_ERR", e.to_string()));
            }
        }
    };

    // 2. Decompress ONLY our private verified snapshot into an exclusively created opaque .lrat file
    let flrat = OpenOptions::new()
        .write(true)
        .create_new(true)
        .custom_flags(libc::O_NOFOLLOW)
        .open(&lrat_path)
        .map_err(|e| {
            cleanup();
            mk_err("LRAT_CREATE_ERR", e.to_string())
        })?;
    let mut zcmd = Command::new(&tools.zstd);
    zcmd.arg("-dq")
        .arg("-c")
        .arg(&snapshot_zst_path)
        .stdout(Stdio::from(flrat))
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
    // Drop the compressed snapshot right after decompression to minimize peak scratch usage.
    let _ = fs::remove_file(&snapshot_zst_path);
    if z_stop.is_some() || z_rc != Some(0) {
        cleanup();
        return Err(mk_err(
            "ZSTD_DECOMPRESS_FAILED",
            format!("stop={z_stop:?} rc={z_rc:?}"),
        ));
    }

    // 3. Mandatory raw decompressed LRAT byte-size & SHA-256 verification via single O_NOFOLLOW FD (H2/H3)
    if !is_valid_sha256_hex(&rec.raw_lrat_sha256) || rec.raw_lrat_bytes == 0 {
        cleanup();
        return Err(mk_err(
            "MISSING_OR_INVALID_DIGEST",
            "Missing mandatory raw_lrat_sha256 or raw_lrat_bytes".into(),
        ));
    }
    let got_raw = {
        let mut rf = OpenOptions::new()
            .read(true)
            .custom_flags(libc::O_NOFOLLOW | libc::O_CLOEXEC)
            .open(&lrat_path)
            .map_err(|e| {
                cleanup();
                mk_err("RAW_STAT_ERR", e.to_string())
            })?;
        let raw_md = rf.metadata().map_err(|e| {
            cleanup();
            mk_err("RAW_STAT_ERR", e.to_string())
        })?;
        if !raw_md.file_type().is_file() {
            cleanup();
            return Err(mk_err("RAW_NOT_REGULAR", "Decompressed LRAT is not a regular file".into()));
        }
        if raw_md.len() != rec.raw_lrat_bytes {
            cleanup();
            return Err(mk_err(
                "RAW_LRAT_SIZE_MISMATCH",
                format!("expected={} got={}", rec.raw_lrat_bytes, raw_md.len()),
            ));
        }
        match sha256_file_fd(&mut rf) {
            Ok(h) => h,
            Err(e) => {
                cleanup();
                return Err(mk_err("RAW_SHA256_ERR", e.to_string()));
            }
        }
    };
    if got_raw != rec.raw_lrat_sha256 {
        cleanup();
        return Err(mk_err(
            "RAW_LRAT_SHA256_MISMATCH",
            format!("expected={} got={got_raw}", rec.raw_lrat_sha256),
        ));
    }

    // 4. Stream through external pinned LRAT checker (exclusive output files inside private scratch)
    let fout = OpenOptions::new()
        .write(true)
        .create_new(true)
        .custom_flags(libc::O_NOFOLLOW)
        .open(&out_path)
        .map_err(|e| {
            cleanup();
            mk_err("LCOUT_ERR", e.to_string())
        })?;
    let ferr = OpenOptions::new()
        .write(true)
        .create_new(true)
        .custom_flags(libc::O_NOFOLLOW)
        .open(&err_path)
        .map_err(|e| {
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
    Ok(LeafReplayDigest {
        branch_tag: spec.branch_tag.clone(),
        branch_id: spec.branch_id,
        is_refutation: spec.is_refutation,
        rec_level: spec.rec_level,
        cnf_encoding: rec.cnf_encoding.clone(),
        leaf_cnf_sha256,
        raw_lrat_bytes: rec.raw_lrat_bytes,
        raw_lrat_sha256: got_raw,
        lrat_zst_bytes: rec.lrat_zst_bytes,
        lrat_zst_sha256: got_zst,
        check_cpu_sec: check_cpu,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::encoder::encode_f2_rank;
    use crate::solver::sha256_file;
    use crate::tensor::IntTensor;
    use nodus::{Lit, SolveBudget, SolveStatus, Solver, SolverConfig};
    use serde_json::json;
    use std::collections::BTreeMap;

    fn repo_root() -> PathBuf {
        Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .unwrap()
            .parent()
            .unwrap()
            .to_path_buf()
    }

    fn make_target_state(
        tid: &str,
        rank: usize,
        verified_tags: Vec<String>,
        stabilizer_c0: bool,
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
            "aut_meta": { "stabilizer_c0": stabilizer_c0 },
            "verified_tags": verified_tags,
            "pending_specs": [],
            "hard_timeout_specs": []
        }))
        .unwrap()
    }

    fn dummy_hex(ch: char) -> String {
        std::iter::repeat(ch).take(64).collect()
    }

    fn make_valid_record(
        tag: &str,
        assume_minimal: Option<bool>,
        cnf_encoding: Option<String>,
    ) -> VerifiedRecord {
        VerifiedRecord {
            cnf_encoding,
            assume_minimal,
            branch_tag: tag.into(),
            branch_id: 0,
            is_refutation: false,
            rec_level: 0,
            solver: "nodus".into(),
            drat_trim_sec: 0.0,
            conflicts: 1,
            cpu_sec: 0.001,
            wall_sec: 0.001,
            raw_lrat_bytes: 64,
            raw_lrat_sha256: dummy_hex('a'),
            lrat_zst_bytes: 32,
            lrat_zst_sha256: dummy_hex('b'),
            lrat_zst_path: String::new(),
            lrat_verified: true,
            ts: utc_now_iso(),
            arm_id: None,
        }
    }

    fn build_astra_c1_archive(
        dir: &Path,
        tid: &str,
    ) -> (PathBuf, PathBuf) {
        let run_dir = dir.join(format!("run_{tid}"));
        let lrat_dir = dir.join(format!("lrat_{tid}"));
        let lrat_sub = lrat_dir.join(tid);
        fs::create_dir_all(&run_dir).unwrap();
        fs::create_dir_all(&lrat_sub).unwrap();

        let tag = format!("{tid}_b000");
        // Astra's exact 1-line ASCII RUP/LRAT refutation of the m1 CNF for rect1x1x1_f2_r2!
        let raw_lrat = b"23 0 15 16 17 18 19 20 3 6 9 12 14 0\n";
        let raw_path = dir.join(format!("{tag}.lrat"));
        let zst_path = lrat_sub.join(format!("{tag}.lrat.zst"));
        fs::write(&raw_path, raw_lrat).unwrap();
        let status = Command::new("zstd")
            .args(["-q", "-f"])
            .arg(&raw_path)
            .arg("-o")
            .arg(&zst_path)
            .status()
            .expect("zstd must be installed for C1 test");
        assert!(status.success());

        let raw_sha = sha256_file(&raw_path).unwrap();
        let zst_sha = sha256_file(&zst_path).unwrap();
        let zst_bytes = fs::metadata(&zst_path).unwrap().len();

        let tstate = make_target_state(tid, 2, vec![tag.clone()], false);
        let mut targets = HashMap::new();
        targets.insert(tid.to_string(), tstate);
        let cstate = CampaignState {
            version: 1,
            created_utc: utc_now_iso(),
            updated_utc: utc_now_iso(),
            target_order: vec![tid.to_string()],
            runs_count: 1,
            cumulative_wall_sec: 0.0,
            cumulative_cpu_sec: 0.0,
            cumulative_conflicts: 0,
            final_flag: true,
            targets,
            adaptive_controller: None,
        };
        fs::write(
            run_dir.join("state.json"),
            serde_json::to_string_pretty(&cstate).unwrap(),
        )
        .unwrap();

        let rec = VerifiedRecord {
            cnf_encoding: None,
            assume_minimal: Some(true),
            branch_tag: tag,
            branch_id: 0,
            is_refutation: false,
            rec_level: 0,
            solver: "hand-lrat".into(),
            drat_trim_sec: 0.0,
            conflicts: 1,
            cpu_sec: 0.001,
            wall_sec: 0.001,
            raw_lrat_bytes: raw_lrat.len() as u64,
            raw_lrat_sha256: raw_sha,
            lrat_zst_bytes: zst_bytes,
            lrat_zst_sha256: zst_sha,
            lrat_zst_path: String::new(),
            lrat_verified: true,
            ts: utc_now_iso(),
            arm_id: None,
        };
        fs::write(
            run_dir.join(format!("verified_{tid}.jsonl")),
            format!("{}\n", serde_json::to_string(&rec).unwrap()),
        )
        .unwrap();
        (run_dir, lrat_dir)
    }

    fn pinned_tool_hashes(root: &Path) -> (Option<String>, Option<String>) {
        let tools = ToolPaths::from_repo_root(root);
        let c = tools.lrat_check.is_file().then(|| sha256_file(&tools.lrat_check).ok()).flatten();
        let z = tools.zstd.is_file().then(|| sha256_file(&tools.zstd).ok()).flatten();
        (c, z)
    }

    /// Regression test for Audit C1 (Astra's exact counterexample):
    /// 1. `rect1x1x1_f2_r2_m0` with `expected_assume_minimal = Some(true)` and Astra's exact
    ///    1-line m1 LRAT proof MUST be rejected (explicit `_m0` suffix cannot be overridden).
    /// 2. Under `rect1x1x1_f2_r2_m1` with default `allow_conditional = false` (`--require-established`),
    ///    the ungrounded m1 proof MUST fail (`passed=false`, `UNGROUNDED_M1_LOWER_BOUND`).
    /// 3. Under `allow_conditional = true`, it replays as CONDITIONAL ONLY (`tree_closed=true`,
    ///    `lower_bound_established=false`, `established_full_lower_bound=None`).
    #[test]
    fn c1_astra_rect1x1x1_m0_override_rejected_and_m1_conditional_only() {
        let root = repo_root();
        let (checker_pin, zstd_pin) = pinned_tool_hashes(&root);
        let scratch = Scratch::new(&std::env::temp_dir()).unwrap();

        // 1. Explicit `_m0` with `expected_assume_minimal = Some(true)` MUST be rejected!
        let (run_m0, lrat_m0) = build_astra_c1_archive(&scratch.0, "rect1x1x1_f2_r2_m0");
        let out_m0 = scratch.0.join("out_m0.json");
        let err = run_strict_closure_audit(StrictClosureConfig {
            repo_root: root.clone(),
            run_dir: run_m0,
            target_id: "rect1x1x1_f2_r2_m0".into(),
            lrat_dir: lrat_m0,
            specs_cache_dir: PathBuf::new(),
            base_cache_dir: PathBuf::new(),
            tmp_dir: scratch.0.join("tmp_m0"),
            out_path: out_m0.clone(),
            workers: 1,
            pin_mode: PinMode::Off,
            timeout_sec: 30.0,
            expected_assume_minimal: Some(true),
            expected_stabilizer_c0: Some(false),
            expected_checker_sha256: checker_pin.clone(),
            expected_zstd_sha256: zstd_pin.clone(),
            allow_conditional: false,
            predecessors: Vec::new(),
        })
        .expect_err("C1: explicit _m0 target MUST reject expected_assume_minimal=Some(true)");
        assert!(
            err.contains("Minimality override rejected"),
            "Unexpected error: {err}"
        );
        assert!(!out_m0.exists(), "Rejected override must not write report");

        // 2 & 3. Under `rect1x1x1_f2_r2_m1` (if external tools present):
        if checker_pin.is_none() || zstd_pin.is_none() {
            return;
        }
        let (run_m1, lrat_m1) = build_astra_c1_archive(&scratch.0, "rect1x1x1_f2_r2_m1");

        // 2. Default publication gate (`allow_conditional = false`) MUST mark passed=false!
        let out_m1_strict = scratch.0.join("out_m1_strict.json");
        let rep_strict = run_strict_closure_audit(StrictClosureConfig {
            repo_root: root.clone(),
            run_dir: run_m1.clone(),
            target_id: "rect1x1x1_f2_r2_m1".into(),
            lrat_dir: lrat_m1.clone(),
            specs_cache_dir: PathBuf::new(),
            base_cache_dir: PathBuf::new(),
            tmp_dir: scratch.0.join("tmp_m1_strict"),
            out_path: out_m1_strict,
            workers: 1,
            pin_mode: PinMode::Off,
            timeout_sec: 30.0,
            expected_assume_minimal: Some(true),
            expected_stabilizer_c0: Some(false),
            expected_checker_sha256: checker_pin.clone(),
            expected_zstd_sha256: zstd_pin.clone(),
            allow_conditional: false,
            predecessors: Vec::new(),
        })
        .expect("Strict m1 audit should emit report with passed=false");
        assert!(!rep_strict.passed, "Ungrounded m1 MUST fail publication gate");
        assert!(rep_strict.tree_closed);
        assert!(!rep_strict.lower_bound_established);
        assert!(rep_strict
            .failures
            .iter()
            .any(|f| f.code == "UNGROUNDED_M1_LOWER_BOUND"));

        // 3. Explicit `--allow-conditional` passes ONLY as conditional tree closure!
        let out_m1 = scratch.0.join("out_m1.json");
        let rep = run_strict_closure_audit(StrictClosureConfig {
            repo_root: root,
            run_dir: run_m1,
            target_id: "rect1x1x1_f2_r2_m1".into(),
            lrat_dir: lrat_m1,
            specs_cache_dir: PathBuf::new(),
            base_cache_dir: PathBuf::new(),
            tmp_dir: scratch.0.join("tmp_m1"),
            out_path: out_m1,
            workers: 1,
            pin_mode: PinMode::Off,
            timeout_sec: 30.0,
            expected_assume_minimal: Some(true),
            expected_stabilizer_c0: Some(false),
            expected_checker_sha256: checker_pin,
            expected_zstd_sha256: zstd_pin,
            allow_conditional: true,
            predecessors: Vec::new(),
        })
        .expect("Valid m1 proof under allow_conditional=true should replay cleanly");
        assert!(rep.passed, "Expected valid m1 replay to pass, failures={:?}", rep.failures);
        assert!(rep.tree_closed);
        assert!(
            !rep.lower_bound_established,
            "Ungrounded m1 MUST NOT report lower_bound_established=true"
        );
        assert_eq!(rep.conclusion_kind, "CONDITIONAL_TREE_CLOSURE_ONLY");
        assert_eq!(rep.established_core_lower_bound, None);
        assert_eq!(rep.established_full_lower_bound, None);
        assert!(rep.conditional_premise.is_some());
        assert_eq!(rep.manifest_sha256.len(), 64);
    }

    /// Regression test for Round-2 C1 + H1:
    /// - Revisiting / superfluous / skipped / non-m0-base predecessor chains MUST be rejected.
    /// - Any `--predecessor` supplied for an `m0` target MUST be rejected.
    /// - Suffixless legacy target without explicit `--assume-minimal` MUST be rejected.
    /// - Omitted or mismatched `expected_stabilizer_c0` on target or predecessor MUST be rejected.
    #[test]
    fn c1_h1_strict_predecessor_chain_suffixless_and_stabilizer_policy_rejected() {
        let root = repo_root();
        let (checker_pin, zstd_pin) = pinned_tool_hashes(&root);
        let scratch = Scratch::new(&std::env::temp_dir()).unwrap();

        let mk_pred = |tid: &str, stab: Option<bool>| PredecessorSpec {
            target_id: tid.into(),
            run_dir: scratch.0.join("missing_run"),
            lrat_dir: scratch.0.join("missing_lrat"),
            expected_assume_minimal: None,
            expected_stabilizer_c0: stab,
        };
        let mk_cfg = |tid: &str,
                      am: Option<bool>,
                      stab: Option<bool>,
                      preds: Vec<PredecessorSpec>,
                      out_name: &str| {
            StrictClosureConfig {
                repo_root: root.clone(),
                run_dir: scratch.0.join("missing_run"),
                target_id: tid.into(),
                lrat_dir: scratch.0.join("missing_lrat"),
                specs_cache_dir: PathBuf::new(),
                base_cache_dir: PathBuf::new(),
                tmp_dir: scratch.0.join("tmp_chain"),
                out_path: scratch.0.join(out_name),
                workers: 1,
                pin_mode: PinMode::Off,
                timeout_sec: 10.0,
                expected_assume_minimal: am,
                expected_stabilizer_c0: stab,
                expected_checker_sha256: checker_pin.clone(),
                expected_zstd_sha256: zstd_pin.clone(),
                allow_conditional: false,
                predecessors: preds,
            }
        };

        // 1. Revisiting predecessor chain `r12_m0 -> r13_m1 -> r12_m1 -> r13_m1` rejected!
        let err = run_strict_closure_audit(mk_cfg(
            "ss3_f2_r14_m1",
            Some(true),
            Some(true),
            vec![
                mk_pred("ss3_f2_r12_m0", Some(false)),
                mk_pred("ss3_f2_r13_m1", Some(true)),
                mk_pred("ss3_f2_r12_m1", Some(false)),
                mk_pred("ss3_f2_r13_m1", Some(true)),
            ],
            "out_revisit.json",
        ))
        .unwrap_err();
        assert!(
            err.contains("strictly prev_rank + 1") || err.contains("Duplicate or revisiting"),
            "unexpected: {err}"
        );

        // 1b. Exact duplicate predecessor rejected!
        let err = run_strict_closure_audit(mk_cfg(
            "ss3_f2_r14_m1",
            Some(true),
            Some(true),
            vec![
                mk_pred("ss3_f2_r12_m0", Some(false)),
                mk_pred("ss3_f2_r12_m0", Some(false)),
            ],
            "out_dup.json",
        ))
        .unwrap_err();
        assert!(err.contains("Duplicate or revisiting"), "unexpected: {err}");

        // 2. Superfluous backward step `r12_m0 -> r13_m1 -> r12_m1` (even without exact duplicate) rejected!
        let err = run_strict_closure_audit(mk_cfg(
            "ss3_f2_r14_m1",
            Some(true),
            Some(true),
            vec![
                mk_pred("ss3_f2_r12_m0", Some(false)),
                mk_pred("ss3_f2_r13_m1", Some(true)),
                mk_pred("ss3_f2_r12_m1", Some(false)),
            ],
            "out_backward.json",
        ))
        .unwrap_err();
        assert!(err.contains("strictly prev_rank + 1"), "unexpected: {err}");

        // 3. Predecessor supplied for unconditional m0 target rejected!
        let err = run_strict_closure_audit(mk_cfg(
            "ss3_f2_r12_m0",
            Some(false),
            Some(false),
            vec![mk_pred("ss3_f2_r11_m0", Some(false))],
            "out_m0_pred.json",
        ))
        .unwrap_err();
        assert!(err.contains("forbids --predecessor"), "unexpected: {err}");

        // 4. Predecessor chain starting with m1 instead of m0 rejected!
        let err = run_strict_closure_audit(mk_cfg(
            "ss3_f2_r14_m1",
            Some(true),
            Some(true),
            vec![mk_pred("ss3_f2_r13_m1", Some(true))],
            "out_no_m0_base.json",
        ))
        .unwrap_err();
        assert!(err.contains("unconditional m0 base"), "unexpected: {err}");

        // 5. Rank gap (`ss3_f2_r12_m0` directly for `ss3_f2_r14_m1`) rejected!
        let err = run_strict_closure_audit(mk_cfg(
            "ss3_f2_r14_m1",
            Some(true),
            Some(true),
            vec![mk_pred("ss3_f2_r12_m0", Some(false))],
            "out_gap.json",
        ))
        .unwrap_err();
        assert!(err.contains("target_rank - 1"), "unexpected: {err}");

        // 6. Suffixless legacy target `ss3_f2_r11` without explicit --assume-minimal rejected!
        let err = run_strict_closure_audit(mk_cfg(
            "ss3_f2_r11",
            None,
            Some(false),
            Vec::new(),
            "out_suffixless.json",
        ))
        .unwrap_err();
        assert!(
            err.contains("requires explicit --assume-minimal"),
            "unexpected: {err}"
        );

        // 7. H1: Omitted stabilizer policy on predecessor rejected!
        let err = run_strict_closure_audit(mk_cfg(
            "ss3_f2_r13_m1",
            Some(true),
            Some(true),
            vec![mk_pred("ss3_f2_r12_m0", None)],
            "out_pred_nostab.json",
        ))
        .unwrap_err();
        assert!(err.contains("explicit stabilizer_c0 policy"), "unexpected: {err}");

        // 8. H1: Omitted or mismatched stabilizer policy on target rejected (state.json cannot self-declare)!
        let tstate = make_target_state("rect1x1x1_f2_r2_m1", 2, vec![], false);
        assert!(resolve_stabilizer_policy(&tstate, None)
            .unwrap_err()
            .contains("requires explicit --stabilizer-c0"));
        assert!(resolve_stabilizer_policy(&tstate, Some(true))
            .unwrap_err()
            .contains("Stabilizer policy mismatch"));
        assert!(resolve_stabilizer_policy(&tstate, Some(false)).is_ok());
    }

    #[test]
    fn h2_h3_manifest_v2_sensitivity_and_binary_pinning() {
        let base_ob = ProofObligation {
            target_id: "rect1x1x1_f2_r2_m1".into(),
            q: 2,
            core_rank: 2,
            peel_cost: 0,
            conditional_full_lb_if_premise_holds: 3,
            core_dims: [1, 1, 1],
            mode_perm: [0, 1, 2],
            core_tensor_sha256: dummy_hex('c'),
            n_base_branches: 1,
            assume_minimal: true,
            minimality_source: "explicit_suffix_m1".into(),
            stabilizer_c0: false,
            stabilizer_policy: "none".into(),
        };
        let edge1 = RecubeTreeEdge {
            parent_tag: "t_b000".into(),
            branch_id: 0,
            rec_level: 0,
            next_level: Some(1),
            reason: None,
            used_fallback_cubes: None,
            ref_tag: "t_b000_L1_ref".into(),
            child_tags: vec!["t_b000_L1_c000".into(), "t_b000_L1_c001".into()],
            n_cubes: 2,
            cubes: vec![vec![-1], vec![1]],
            cuber: None,
            ts: None,
        };
        let leaf1 = LeafReplayDigest {
            branch_tag: "t_b000_L1_c000".into(),
            branch_id: 0,
            is_refutation: false,
            rec_level: 1,
            cnf_encoding: Some("f2-contraction-tight-v4".into()),
            leaf_cnf_sha256: dummy_hex('1'),
            raw_lrat_bytes: 100,
            raw_lrat_sha256: dummy_hex('2'),
            lrat_zst_bytes: 50,
            lrat_zst_sha256: dummy_hex('3'),
            check_cpu_sec: 0.01,
        };
        let chk = dummy_hex('4');
        let zst = dummy_hex('5');

        let digest_of = |ob: &ProofObligation,
                         est: bool,
                         kind: &str,
                         c_sha: &str,
                         z_sha: &str,
                         preds: &[PredecessorGroundingSummary],
                         edges: &[RecubeTreeEdge],
                         enc: Option<&str>| {
            let mut l = vec![LeafReplayDigest {
                branch_tag: leaf1.branch_tag.clone(),
                branch_id: leaf1.branch_id,
                is_refutation: leaf1.is_refutation,
                rec_level: leaf1.rec_level,
                cnf_encoding: enc.map(|s| s.to_string()),
                leaf_cnf_sha256: leaf1.leaf_cnf_sha256.clone(),
                raw_lrat_bytes: leaf1.raw_lrat_bytes,
                raw_lrat_sha256: leaf1.raw_lrat_sha256.clone(),
                lrat_zst_bytes: leaf1.lrat_zst_bytes,
                lrat_zst_sha256: leaf1.lrat_zst_sha256.clone(),
                check_cpu_sec: 0.01,
            }];
            compute_manifest_sha256(
                ob,
                est,
                kind,
                est.then_some(3),
                est.then_some(3),
                c_sha,
                z_sha,
                preds,
                edges,
                &mut l,
            )
        };

        let d_base = digest_of(
            &base_ob,
            false,
            "CONDITIONAL_TREE_CLOSURE_ONLY",
            &chk,
            &zst,
            &[],
            &[edge1.clone()],
            Some("f2-contraction-tight-v4"),
        );

        // 1. Renamed internal split tag changes manifest_sha256
        let mut edge_renamed = edge1.clone();
        edge_renamed.parent_tag = "t_b000_renamed".into();
        let d_renamed = digest_of(
            &base_ob,
            false,
            "CONDITIONAL_TREE_CLOSURE_ONLY",
            &chk,
            &zst,
            &[],
            &[edge_renamed],
            Some("f2-contraction-tight-v4"),
        );
        assert_ne!(d_base, d_renamed);

        // 2. Changed split cube literal changes manifest_sha256
        let mut edge_cube = edge1.clone();
        edge_cube.cubes = vec![vec![-2], vec![2]];
        assert_ne!(
            d_base,
            digest_of(
                &base_ob,
                false,
                "CONDITIONAL_TREE_CLOSURE_ONLY",
                &chk,
                &zst,
                &[],
                &[edge_cube],
                Some("f2-contraction-tight-v4"),
            )
        );

        // 3. Changed leaf encoding changes manifest_sha256
        assert_ne!(
            d_base,
            digest_of(
                &base_ob,
                false,
                "CONDITIONAL_TREE_CLOSURE_ONLY",
                &chk,
                &zst,
                &[],
                &[edge1.clone()],
                None,
            )
        );

        // 4. Conditional vs grounded changes manifest_sha256
        assert_ne!(
            d_base,
            digest_of(
                &base_ob,
                true,
                "GROUNDED_M1_LOWER_BOUND",
                &chk,
                &zst,
                &[],
                &[edge1.clone()],
                Some("f2-contraction-tight-v4"),
            )
        );

        // 5. Changed external binary SHA-256 changes manifest_sha256
        assert_ne!(
            d_base,
            digest_of(
                &base_ob,
                false,
                "CONDITIONAL_TREE_CLOSURE_ONLY",
                &dummy_hex('9'),
                &zst,
                &[],
                &[edge1.clone()],
                Some("f2-contraction-tight-v4"),
            )
        );
        assert_ne!(
            d_base,
            digest_of(
                &base_ob,
                false,
                "CONDITIONAL_TREE_CLOSURE_ONLY",
                &chk,
                &dummy_hex('8'),
                &[],
                &[edge1],
                Some("f2-contraction-tight-v4"),
            )
        );

        // 6. Missing or mismatched external binary pin fails cleanly!
        let scratch = Scratch::new(&std::env::temp_dir()).unwrap();
        let fake_bin = scratch.0.join("fake_tool");
        fs::write(&fake_bin, b"hello").unwrap();
        assert!(require_pinned_binary_sha256("zstd_decompressor", &fake_bin, None).is_err());
        assert!(
            require_pinned_binary_sha256("zstd_decompressor", &fake_bin, Some(&dummy_hex('0')))
                .is_err()
        );
        let actual = sha256_file(&fake_bin).unwrap();
        let verified =
            require_pinned_binary_sha256("zstd_decompressor", &fake_bin, Some(&actual)).unwrap();
        assert_eq!(verified.sha256, actual);
        assert_eq!(verified.canonical_path, fs::canonicalize(&fake_bin).unwrap());
    }

    #[test]
    fn astra_m0_m1_mismatch_counterexample_rejected() {
        let mut entries = BTreeMap::new();
        entries.insert((0usize, 0usize, 0usize), 1i64);
        let tc = IntTensor {
            name: "scalar_t1".into(),
            dims: [1, 1, 1],
            entries,
        };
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

        let obligation = ProofObligation {
            target_id: "scalar_t1_f2_r2_m0".into(),
            q: 2,
            core_rank: 2,
            peel_cost: 0,
            conditional_full_lb_if_premise_holds: 3,
            core_dims: [1, 1, 1],
            mode_perm: [0, 1, 2],
            core_tensor_sha256: dummy_hex('c'),
            n_base_branches: 1,
            assume_minimal: false,
            minimality_source: "explicit_suffix_m0".into(),
            stabilizer_c0: false,
            stabilizer_policy: "none".into(),
        };
        let tstate = make_target_state(
            "scalar_t1_f2_r2_m0",
            2,
            vec!["scalar_t1_f2_r2_m0_b000".into()],
            false,
        );
        let m1_rec = make_valid_record("scalar_t1_f2_r2_m0_b000", Some(true), None);
        let errs = validate_closure_structure(&obligation, &tstate, &[m1_rec], &[])
            .expect_err("Strict closure verifier MUST reject m0/m1 mismatch!");
        assert!(
            errs.iter().any(|e| e.code == "OBLIGATION_MINIMALITY_MISMATCH"),
            "Expected OBLIGATION_MINIMALITY_MISMATCH, got: {errs:?}"
        );
    }

    #[test]
    fn h1_h2_h4_hardening_rejects_stab_injection_bad_digests_case_imp_and_spare_records() {
        let obligation = ProofObligation {
            target_id: "rect1x1x1_f2_r1_m0".into(),
            q: 2,
            core_rank: 1,
            peel_cost: 0,
            conditional_full_lb_if_premise_holds: 2,
            core_dims: [1, 1, 1],
            mode_perm: [0, 1, 2],
            core_tensor_sha256: dummy_hex('c'),
            n_base_branches: 1,
            assume_minimal: false,
            minimality_source: "explicit_suffix_m0".into(),
            stabilizer_c0: false,
            stabilizer_policy: "none".into(),
        };

        // H1: undeclared stab-h-v2 when root policy is false MUST fail!
        let tstate = make_target_state(
            "rect1x1x1_f2_r1_m0",
            1,
            vec!["rect1x1x1_f2_r1_m0_b000".into()],
            false,
        );
        let stab_rec = make_valid_record(
            "rect1x1x1_f2_r1_m0_b000",
            Some(false),
            Some("f2-contraction-tight-v4+stab-h-v2".into()),
        );
        let errs = validate_closure_structure(&obligation, &tstate, &[stab_rec], &[]).unwrap_err();
        assert!(errs
            .iter()
            .any(|e| e.code == "UNDECLARED_STABILIZER_INJECTION"));

        // H2: empty or non-64-hex digests and zero sizes MUST fail!
        let mut bad_dig = make_valid_record("rect1x1x1_f2_r1_m0_b000", Some(false), None);
        bad_dig.raw_lrat_sha256 = String::new();
        bad_dig.lrat_zst_sha256 = "nothex".into();
        bad_dig.raw_lrat_bytes = 0;
        let errs = validate_closure_structure(&obligation, &tstate, &[bad_dig], &[]).unwrap_err();
        assert!(errs.iter().any(|e| e.code == "MISSING_OR_INVALID_DIGEST"));
        assert!(errs.iter().any(|e| e.code == "INVALID_PROOF_SIZE"));

        // H4: case-insensitive trimmed ` imp:` tag MUST fail!
        let imp_tstate = make_target_state(
            "rect1x1x1_f2_r1_m0",
            1,
            vec![" imp:rect1x1x1_f2_r1_m0_b000".into()],
            false,
        );
        let errs = validate_closure_structure(&obligation, &imp_tstate, &[], &[]).unwrap_err();
        assert!(errs.iter().any(|e| e.code == "IMP_TAG_FORBIDDEN"));

        // H4: spare unreferenced verified record MUST fail!
        let main_rec = make_valid_record("rect1x1x1_f2_r1_m0_b000", Some(false), None);
        let spare_rec = make_valid_record("rect1x1x1_f2_r1_m0_spare", Some(false), None);
        let errs =
            validate_closure_structure(&obligation, &tstate, &[main_rec.clone(), spare_rec], &[])
                .unwrap_err();
        assert!(errs.iter().any(|e| e.code == "UNREFERENCED_VERIFIED_RECORD"));

        // H4: wrong embedded target_id, claimed bound, SAT status, and rec_level MUST fail!
        let mut bad_state = tstate.clone();
        bad_state.target_id = "other_target".into();
        bad_state.status = "SAT".into();
        bad_state.implied_full_lb_if_unsat = 99;
        let mut bad_lvl = main_rec;
        bad_lvl.rec_level = 3;
        let errs = validate_closure_structure(&obligation, &bad_state, &[bad_lvl], &[]).unwrap_err();
        assert!(errs.iter().any(|e| e.code == "TARGET_ID_MISMATCH"));
        assert!(errs.iter().any(|e| e.code == "CONTRADICTORY_SAT_STATUS"));
        assert!(errs.iter().any(|e| e.code == "CLAIMED_BOUND_MISMATCH"));
        assert!(errs.iter().any(|e| e.code == "REC_LEVEL_MISMATCH"));
    }

    #[test]
    fn h2_h3_fresh_output_and_archive_confinement() {
        let scratch = Scratch::new(&std::env::temp_dir()).unwrap();

        // H2: pre-existing stale passed:true report MUST be rejected, never silently kept or overwritten!
        let stale_out = scratch.0.join("stale_report.json");
        fs::write(&stale_out, r#"{"passed":true}"#).unwrap();
        let err = run_strict_closure_audit(StrictClosureConfig {
            repo_root: repo_root(),
            run_dir: scratch.0.join("missing_run"),
            target_id: "rect1x1x1_f2_r1_m0".into(),
            lrat_dir: scratch.0.join("missing_lrat"),
            specs_cache_dir: PathBuf::new(),
            base_cache_dir: PathBuf::new(),
            tmp_dir: scratch.0.join("tmp"),
            out_path: stale_out,
            workers: 1,
            pin_mode: PinMode::Off,
            timeout_sec: 10.0,
            expected_assume_minimal: None,
            expected_stabilizer_c0: Some(false),
            expected_checker_sha256: None,
            expected_zstd_sha256: None,
            allow_conditional: false,
            predecessors: Vec::new(),
        })
        .unwrap_err();
        assert!(err.contains("already exists"), "Unexpected error: {err}");

        // H3: descriptor-relative openat O_NOFOLLOW rejects traversal, symlinked files, and symlinked subdirs!
        let lrat_root = scratch.0.join("lrat_root");
        let outside = scratch.0.join("outside.lrat.zst");
        let outside_dir = scratch.0.join("outside_dir");
        fs::create_dir_all(&lrat_root).unwrap();
        fs::create_dir_all(&outside_dir).unwrap();
        fs::write(&outside, b"outside").unwrap();
        fs::write(outside_dir.join("sub_b000.lrat.zst"), b"outside").unwrap();
        let sym_inside = lrat_root.join("t_b000.lrat.zst");
        std::os::unix::fs::symlink(&outside, &sym_inside).unwrap();
        std::os::unix::fs::symlink(&outside_dir, lrat_root.join("sub")).unwrap();
        let root_fd = open_dir_chain_nofollow(&lrat_root).unwrap();
        assert!(open_archive_confined_at(root_fd.as_raw_fd(), "t", "t_b000").is_err());
        assert!(open_archive_confined_at(root_fd.as_raw_fd(), "sub", "sub_b000").is_err());
        assert!(open_archive_confined_at(root_fd.as_raw_fd(), "t", "../outside").is_err());
        assert!(open_archive_confined_at(root_fd.as_raw_fd(), "../outside_dir", "sub_b000").is_err());
        assert!(open_archive_confined_at(root_fd.as_raw_fd(), "/etc", "passwd").is_err());

        // Round-3/4 H2/H3: protected parent directory chain enforcement, symlink-alias rejection,
        // verified canonical path retention, O_TMPFILE and private-0700 fallback atomic writes!
        use crate::types::{atomic_write_fresh_fallback, verify_protected_dir_chain};
        use std::os::unix::fs::PermissionsExt;

        let unsafe_parent = scratch.0.join("world_writable_nonsticky");
        fs::create_dir_all(&unsafe_parent).unwrap();
        fs::set_permissions(&unsafe_parent, fs::Permissions::from_mode(0o777)).unwrap();
        let err_dir = verify_protected_dir_chain(&unsafe_parent)
            .expect_err("0777 non-sticky parent directory MUST be rejected");
        assert_eq!(err_dir.kind(), std::io::ErrorKind::PermissionDenied);

        // atomic_write_fresh_json must reject unsafe 0777 parent!
        let unsafe_out = unsafe_parent.join("fresh.json");
        assert!(atomic_write_fresh_json(&unsafe_out, &serde_json::json!({"ok": true}), false).is_err());
        assert!(!unsafe_out.exists());

        // atomic_write_fresh_json inside protected 0700 parent writes cleanly, refuses overwrite & dangling symlink!
        let safe_parent = scratch.0.join("safe_parent");
        fs::create_dir_all(&safe_parent).unwrap();
        fs::set_permissions(&safe_parent, fs::Permissions::from_mode(0o700)).unwrap();
        let fresh_out = safe_parent.join("report.json");
        let written_canon =
            atomic_write_fresh_json(&fresh_out, &serde_json::json!({"ok": true}), false).unwrap();
        assert_eq!(written_canon, fs::canonicalize(&fresh_out).unwrap());
        assert!(fs::read_to_string(&fresh_out).unwrap().contains("\"ok\": true"));
        assert!(atomic_write_fresh_json(&fresh_out, &serde_json::json!({"ok": false}), false).is_err());
        let dangling = safe_parent.join("dangling.json");
        std::os::unix::fs::symlink(safe_parent.join("nonexistent_target"), &dangling).unwrap();
        assert!(atomic_write_fresh_json(&dangling, &serde_json::json!({"ok": true}), false).is_err());

        // Round-4 H2/H3: symlink inside a 0o777 non-sticky dir pointing to a protected dir/file
        // MUST be rejected by verify_protected_dir_chain, verify_protected_file_and_parents,
        // ensure_protected_dir_chain, require_pinned_binary_sha256, and atomic_write_fresh_json!
        let safe_bin = safe_parent.join("pinned_tool");
        fs::write(&safe_bin, b"tool-bytes").unwrap();
        fs::set_permissions(&safe_bin, fs::Permissions::from_mode(0o600)).unwrap();
        let safe_bin_sha = sha256_file(&safe_bin).unwrap();

        let alias_dir_in_unsafe = unsafe_parent.join("link_to_safe_dir");
        std::os::unix::fs::symlink(&safe_parent, &alias_dir_in_unsafe).unwrap();
        let alias_bin_in_unsafe = unsafe_parent.join("link_to_safe_bin");
        std::os::unix::fs::symlink(&safe_bin, &alias_bin_in_unsafe).unwrap();

        let err_alias_dir = verify_protected_dir_chain(&alias_dir_in_unsafe)
            .expect_err("Symlink inside 0777 dir pointing to protected dir MUST be rejected");
        assert_eq!(err_alias_dir.kind(), std::io::ErrorKind::PermissionDenied);
        let err_alias_sub = ensure_protected_dir_chain(&alias_dir_in_unsafe.join("new_sub"))
            .expect_err("ensure_protected_dir_chain via 0777 symlink alias MUST fail");
        assert_eq!(err_alias_sub.kind(), std::io::ErrorKind::PermissionDenied);
        assert!(!safe_parent.join("new_sub").exists());

        let err_alias_file1 =
            verify_protected_file_and_parents(&alias_dir_in_unsafe.join("pinned_tool"))
                .expect_err("File accessed through 0777 dir symlink MUST be rejected");
        assert_eq!(err_alias_file1.kind(), std::io::ErrorKind::PermissionDenied);
        let err_alias_file2 = verify_protected_file_and_parents(&alias_bin_in_unsafe)
            .expect_err("File symlink inside 0777 dir MUST be rejected");
        assert_eq!(err_alias_file2.kind(), std::io::ErrorKind::PermissionDenied);
        assert!(require_pinned_binary_sha256(
            "lrat_checker",
            &alias_bin_in_unsafe,
            Some(&safe_bin_sha)
        )
        .is_err());
        assert!(atomic_write_fresh_json(
            &alias_dir_in_unsafe.join("via_alias.json"),
            &serde_json::json!({"ok": true}),
            false
        )
        .is_err());
        assert!(!safe_parent.join("via_alias.json").exists());

        // Reverse direction: symlink inside a protected 0700 dir pointing to a 0700 child inside
        // an unsafe 0777 dir MUST ALSO be rejected!
        let safe_child_of_unsafe = unsafe_parent.join("safe_child");
        fs::create_dir_all(&safe_child_of_unsafe).unwrap();
        fs::set_permissions(&safe_child_of_unsafe, fs::Permissions::from_mode(0o700)).unwrap();
        let safe_file_in_unsafe_tree = safe_child_of_unsafe.join("inner_tool");
        fs::write(&safe_file_in_unsafe_tree, b"inner").unwrap();
        fs::set_permissions(&safe_file_in_unsafe_tree, fs::Permissions::from_mode(0o600)).unwrap();
        let link_into_unsafe = safe_parent.join("link_into_unsafe_tree");
        std::os::unix::fs::symlink(&safe_child_of_unsafe, &link_into_unsafe).unwrap();
        assert_eq!(
            verify_protected_dir_chain(&link_into_unsafe)
                .expect_err("Protected symlink targeting unsafe ancestor chain MUST be rejected")
                .kind(),
            std::io::ErrorKind::PermissionDenied
        );
        assert_eq!(
            verify_protected_file_and_parents(&link_into_unsafe.join("inner_tool"))
                .expect_err("File reached via protected symlink into unsafe tree MUST be rejected")
                .kind(),
            std::io::ErrorKind::PermissionDenied
        );

        // Positive control: symlink inside a protected 0700 dir pointing to a protected dir/file
        // succeeds and returns the verified canonical path (not the alias path).
        let safe_alias_parent = scratch.0.join("safe_alias_parent");
        fs::create_dir_all(&safe_alias_parent).unwrap();
        fs::set_permissions(&safe_alias_parent, fs::Permissions::from_mode(0o700)).unwrap();
        let safe_link_dir = safe_alias_parent.join("ok_link_dir");
        std::os::unix::fs::symlink(&safe_parent, &safe_link_dir).unwrap();
        let (verified_dir_fd, verified_dir_canon) =
            verify_protected_dir_chain(&safe_link_dir).unwrap();
        assert_eq!(verified_dir_canon, fs::canonicalize(&safe_parent).unwrap());
        let (_verified_file, verified_file_canon) =
            verify_protected_file_and_parents(&safe_link_dir.join("pinned_tool")).unwrap();
        assert_eq!(verified_file_canon, fs::canonicalize(&safe_bin).unwrap());

        // Verified scratch creation uses the verified FD and canonical path.
        let verified_scratch =
            Scratch::new_in_verified_dir(&verified_dir_fd, &verified_dir_canon).unwrap();
        assert!(verified_scratch.0.starts_with(&verified_dir_canon));
        assert!(verified_scratch.0.is_dir());
        drop(verified_scratch);

        // Direct test of the private-0700 staging + linkat + unlink fallback for atomic_write_fresh_json.
        let fb_name = CString::new("fallback_report.json").unwrap();
        atomic_write_fresh_fallback(&verified_dir_fd, &fb_name, br#"{"fallback":true}"#).unwrap();
        assert_eq!(
            fs::read_to_string(safe_parent.join("fallback_report.json")).unwrap(),
            r#"{"fallback":true}"#
        );
        // Fallback refuses overwrite with AlreadyExists and leaves no staging dir behind.
        let fb_dup =
            atomic_write_fresh_fallback(&verified_dir_fd, &fb_name, br#"{"fallback":false}"#)
                .expect_err("Fallback MUST refuse to overwrite existing destination");
        assert_eq!(fb_dup.kind(), std::io::ErrorKind::AlreadyExists);
        let leftover_stages: Vec<_> = fs::read_dir(&safe_parent)
            .unwrap()
            .filter_map(|e| e.ok())
            .filter(|e| e.file_name().to_string_lossy().starts_with(".fresh-stage-"))
            .collect();
        assert!(
            leftover_stages.is_empty(),
            "Fallback left staging directories behind: {leftover_stages:?}"
        );
        drop(verified_dir_fd);

        // Strict closure audit rejects unsafe 0777 output parent (and symlink inside 0777 dir) before writing!
        let err_audit = run_strict_closure_audit(StrictClosureConfig {
            repo_root: repo_root(),
            run_dir: scratch.0.join("missing_run"),
            target_id: "rect1x1x1_f2_r1_m0".into(),
            lrat_dir: lrat_root.clone(),
            specs_cache_dir: PathBuf::new(),
            base_cache_dir: PathBuf::new(),
            tmp_dir: safe_parent.join("tmp"),
            out_path: unsafe_parent.join("audit.json"),
            workers: 1,
            pin_mode: PinMode::Off,
            timeout_sec: 10.0,
            expected_assume_minimal: Some(false),
            expected_stabilizer_c0: Some(false),
            expected_checker_sha256: None,
            expected_zstd_sha256: None,
            allow_conditional: false,
            predecessors: Vec::new(),
        })
        .expect_err("Strict closure MUST reject unsafe 0777 output parent directory");
        assert!(err_audit.contains("Unsafe output parent"), "got: {err_audit}");

        let err_audit_alias = run_strict_closure_audit(StrictClosureConfig {
            repo_root: repo_root(),
            run_dir: scratch.0.join("missing_run"),
            target_id: "rect1x1x1_f2_r1_m0".into(),
            lrat_dir: lrat_root,
            specs_cache_dir: PathBuf::new(),
            base_cache_dir: PathBuf::new(),
            tmp_dir: safe_parent.join("tmp"),
            out_path: alias_dir_in_unsafe.join("audit_via_alias.json"),
            workers: 1,
            pin_mode: PinMode::Off,
            timeout_sec: 10.0,
            expected_assume_minimal: Some(false),
            expected_stabilizer_c0: Some(false),
            expected_checker_sha256: None,
            expected_zstd_sha256: None,
            allow_conditional: false,
            predecessors: Vec::new(),
        })
        .expect_err("Strict closure MUST reject output via symlink inside 0777 dir");
        assert!(
            err_audit_alias.contains("Unsafe output parent"),
            "got: {err_audit_alias}"
        );

        // Restore 0700 so scratch Drop cleans up cleanly.
        let _ = fs::set_permissions(&unsafe_parent, fs::Permissions::from_mode(0o700));
    }
}
