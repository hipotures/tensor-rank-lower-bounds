//! Diagnostic-only multi-threaded LRAT batch replay (`verify-lrat-batch`).
//!
//! **DIAGNOSTIC ONLY — NOT A PUBLICATION CLOSURE GATE (Audit H5).**
//! Use `verify-closure` (`strict_closure.rs`) for airtight proof-obligation and full tree-closure
//! certification. This command replays archived `.lrat.zst` leaves for diagnostics and missing-leaf
//! discovery, while rejecting vacuous empty journals, `limit == 0`, duplicate records/edges,
//! unknown tags, short worker counts, and worker panics.

use crate::cnf::{BaseCnfCache, Kg3Templates, KG3_ENCODING};
use crate::pin::{discover_cpus, pin_current_thread, set_worker_pin_cpu, PinMode};
use crate::recovery::is_valid_sha256_hex;
use crate::solver::{
    checker_success, monitor_child_rusage, sha256_file, spawn_in_new_session, ToolPaths,
};
use crate::storage::Scratch;
use crate::tensor::build_target_context_fresh;
use crate::types::{
    atomic_write_json, utc_now_iso, CampaignState, LeafSpec, RecubeTreeEdge, VerifiedRecord,
};
use crate::visualis::{a2_stop_requested, acknowledge_a2_stop, ReplayPublisher};
use crossbeam_channel::bounded;
use serde::Serialize;
use serde_json::json;
use std::collections::{HashMap, HashSet};
use std::fs::{self, File};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::Arc;
use std::time::{Duration, Instant};

#[derive(Debug, Clone)]
pub struct ReplayConfig {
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
    pub limit: Option<usize>,
}

#[derive(Debug, Clone, Serialize)]
pub struct MissingLeafInfo {
    pub branch_tag: String,
    pub branch_id: usize,
    pub rec_level: usize,
    pub is_refutation: bool,
    pub assume_minimal: bool,
    pub cube_lits: Vec<i32>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub refute_cubes: Vec<Vec<i32>>,
    pub expected_archive: String,
}

#[derive(Debug, Clone, Serialize)]
pub struct FailedLeafInfo {
    pub branch_tag: String,
    pub branch_id: usize,
    pub rec_level: usize,
    pub is_refutation: bool,
    pub reason: String,
    pub archive_path: String,
    pub check_cpu_sec: f64,
}

#[derive(Debug, Clone)]
struct ReplayJob {
    spec: LeafSpec,
    rec: VerifiedRecord,
    archive_path: PathBuf,
}

enum ReplayOutcome {
    Verified {
        check_cpu_sec: f64,
    },
    Failed {
        info: FailedLeafInfo,
        sha_mismatch: bool,
    },
}

fn load_jsonl<T: serde::de::DeserializeOwned>(path: &Path) -> Result<Vec<T>, String> {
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

/// Reconstruct every node's `LeafSpec` from `0..n_base_branches` and `recube_trees_<tid>.jsonl`.
/// Audit §1.4 fix: `obligation_assume_minimal` is frozen across the entire tree — verified leaf
/// records are NEVER allowed to override the obligation's minimality mode.
pub fn reconstruct_leaf_specs(
    target_id: &str,
    n_base_branches: usize,
    edges: &[RecubeTreeEdge],
    obligation_assume_minimal: bool,
) -> HashMap<String, LeafSpec> {
    let mut edge_map: HashMap<&str, &RecubeTreeEdge> = HashMap::with_capacity(edges.len());
    for e in edges {
        edge_map.insert(e.parent_tag.as_str(), e);
    }

    let mut nodes: HashMap<String, LeafSpec> = HashMap::new();
    let mut stack: Vec<LeafSpec> = Vec::with_capacity(n_base_branches * 4);
    for bid in 0..n_base_branches {
        let tag = format!("{target_id}_b{bid:03}");
        stack.push(LeafSpec {
            target_id: target_id.to_string(),
            branch_id: bid,
            branch_tag: tag,
            a_orbit_idx: None,
            b_orbit_idx: None,
            assume_minimal: obligation_assume_minimal,
            is_refutation: false,
            refute_cubes: Vec::new(),
            rec_level: 0,
            cube_lits: Vec::new(),
        });
    }

    let mut seen: HashSet<String> = HashSet::new();
    while let Some(spec) = stack.pop() {
        if !seen.insert(spec.branch_tag.clone()) {
            continue;
        }
        if let Some(edge) = edge_map.get(spec.branch_tag.as_str()) {
            let next_level = edge.next_level.unwrap_or(spec.rec_level + 1);
            stack.push(LeafSpec {
                target_id: target_id.to_string(),
                branch_id: edge.branch_id,
                branch_tag: edge.ref_tag.clone(),
                a_orbit_idx: None,
                b_orbit_idx: None,
                assume_minimal: obligation_assume_minimal,
                is_refutation: true,
                refute_cubes: edge.cubes.clone(),
                rec_level: next_level,
                cube_lits: spec.cube_lits.clone(),
            });
            for (child_tag, cube) in edge.child_tags.iter().zip(&edge.cubes) {
                let mut lits = spec.cube_lits.clone();
                lits.extend(cube);
                stack.push(LeafSpec {
                    target_id: target_id.to_string(),
                    branch_id: edge.branch_id,
                    branch_tag: child_tag.clone(),
                    a_orbit_idx: None,
                    b_orbit_idx: None,
                    assume_minimal: obligation_assume_minimal,
                    is_refutation: false,
                    refute_cubes: Vec::new(),
                    rec_level: next_level,
                    cube_lits: lits,
                });
            }
        }
        nodes.insert(spec.branch_tag.clone(), spec);
    }
    nodes
}

fn find_archive_path(
    repo_root: &Path,
    lrat_dir: &Path,
    target_id: &str,
    rec: &VerifiedRecord,
) -> Option<PathBuf> {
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
        let c3 = if p.is_absolute() {
            p
        } else {
            repo_root.join(&p)
        };
        if c3.is_file() {
            return Some(c3);
        }
    }
    None
}

fn verify_one_leaf(
    tools: &ToolPaths,
    cache: &BaseCnfCache,
    templates: Option<&Kg3Templates>,
    tmp_dir: &Path,
    worker_id: usize,
    job: &ReplayJob,
    timeout_sec: f64,
    stop: &AtomicBool,
) -> ReplayOutcome {
    let fail = |reason: String, check_cpu_sec: f64, sha_mismatch: bool| ReplayOutcome::Failed {
        info: FailedLeafInfo {
            branch_tag: job.spec.branch_tag.clone(),
            branch_id: job.spec.branch_id,
            rec_level: job.spec.rec_level,
            is_refutation: job.spec.is_refutation,
            reason,
            archive_path: job.archive_path.display().to_string(),
            check_cpu_sec,
        },
        sha_mismatch,
    };

    let bd = match cache.get(
        &job.spec.target_id,
        job.spec.branch_id,
        job.spec.assume_minimal,
    ) {
        Ok(b) => b,
        Err(e) => return fail(format!("base_cnf_cache_err: {e}"), 0.0, false),
    };

    let stem = format!("replay_w{}_{:06}", worker_id, job.spec.branch_id);
    let unique = format!("{stem}_{:016x}", rand::random::<u64>());
    let cnf_path = tmp_dir.join(format!("{unique}.cnf"));
    let lrat_path = tmp_dir.join(format!("{unique}.lrat"));
    let out_path = tmp_dir.join(format!("{unique}.lcout"));
    let err_path = tmp_dir.join(format!("{unique}.lcerr"));

    let cleanup = || {
        let _ = fs::remove_file(&cnf_path);
        let _ = fs::remove_file(&lrat_path);
        let _ = fs::remove_file(&out_path);
        let _ = fs::remove_file(&err_path);
    };

    if let Err(e) = cache.write_job(
        &bd,
        &job.spec,
        job.rec.cnf_encoding.as_deref(),
        templates,
        &cnf_path,
    ) {
        cleanup();
        return fail(format!("write_cnf_err: {e}"), 0.0, false);
    }

    // Decompress .lrat.zst -> temporary .lrat
    let mut zcmd = Command::new(&tools.zstd);
    zcmd.arg("-dq")
        .arg("-f")
        .arg(&job.archive_path)
        .arg("-o")
        .arg(&lrat_path)
        .stdout(Stdio::null())
        .stderr(Stdio::null());
    let mut zch = match spawn_in_new_session(&mut zcmd) {
        Ok(c) => c,
        Err(e) => {
            cleanup();
            return fail(format!("zstd_spawn_err: {e}"), 0.0, false);
        }
    };
    let dummy = AtomicBool::new(false);
    let z_dl = Instant::now() + Duration::from_secs(120);
    let (z_stop, z_rc, _) = monitor_child_rusage(&mut zch, 120.0, z_dl, &dummy, stop, None, 0);
    if z_stop.is_some() || z_rc != Some(0) || !lrat_path.is_file() {
        cleanup();
        return fail(
            format!("zstd_decompress_failed: stop={z_stop:?} rc={z_rc:?}"),
            0.0,
            false,
        );
    }

    // Optional SHA-256 verification against recorded raw_lrat_sha256
    if job.rec.raw_lrat_sha256.len() == 64 {
        match sha256_file(&lrat_path) {
            Ok(got) if got != job.rec.raw_lrat_sha256 => {
                cleanup();
                return fail(
                    format!(
                        "raw_lrat_sha256_mismatch: expected={} got={}",
                        job.rec.raw_lrat_sha256, got
                    ),
                    0.0,
                    true,
                );
            }
            Err(e) => {
                cleanup();
                return fail(format!("sha256_err: {e}"), 0.0, false);
            }
            Ok(_) => {}
        }
    }

    let fout = match File::create(&out_path) {
        Ok(f) => f,
        Err(e) => {
            cleanup();
            return fail(format!("lcout_err: {e}"), 0.0, false);
        }
    };
    let ferr = match File::create(&err_path) {
        Ok(f) => f,
        Err(e) => {
            cleanup();
            return fail(format!("lcerr_err: {e}"), 0.0, false);
        }
    };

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
            return fail(format!("lrat_check_spawn_err: {e}"), 0.0, false);
        }
    };
    let l_dl = Instant::now() + Duration::from_secs_f64(timeout_sec.max(10.0));
    let (l_stop, l_rc, ru_cpu) =
        monitor_child_rusage(&mut lch, timeout_sec.max(10.0), l_dl, &dummy, stop, None, 0);
    let check_cpu = if ru_cpu > 0.0 {
        ru_cpu
    } else {
        t0.elapsed().as_secs_f64()
    };

    let mut txt = fs::read_to_string(&out_path).unwrap_or_default();
    txt.push_str(&fs::read_to_string(&err_path).unwrap_or_default());
    cleanup();

    if let Some(st) = l_stop {
        return fail(format!("lrat_check_stopped: {st:?}"), check_cpu, false);
    }
    if l_rc != Some(0) || !checker_success(&txt) {
        let snippet: String = txt.trim().chars().take(240).collect();
        return fail(
            format!("lrat_check_failed: rc={l_rc:?} detail={snippet}"),
            check_cpu,
            false,
        );
    }
    ReplayOutcome::Verified {
        check_cpu_sec: check_cpu,
    }
}

/// Returns `Ok(true)` if stopped early via `.a2/stop` (caller should exit 75),
/// `Ok(false)` on normal completion.
pub fn run_verify_lrat_batch(cfg: ReplayConfig) -> Result<bool, String> {
    // Diagnostic-only batch replay (Audit H5): reject vacuous limit == 0 and empty journals.
    if cfg.limit == Some(0) {
        return Err("verify-lrat-batch refuses --limit 0 (cannot succeed vacuously)".into());
    }
    let t0 = Instant::now();
    fs::create_dir_all(&cfg.tmp_dir).map_err(|e| format!("tmp_dir: {e}"))?;
    let scratch = Scratch::new(&cfg.tmp_dir)
        .map_err(|e| format!("Failed creating private scratch dir: {e}"))?;
    let tools = ToolPaths::from_repo_root(&cfg.repo_root);
    if !tools.lrat_check.is_file() {
        return Err(format!(
            "LRAT checker not found at {} (run tools/ensure_frontier_checker.sh)",
            tools.lrat_check.display()
        ));
    }
    let checker_sha = sha256_file(&tools.lrat_check).map_err(|e| {
        format!(
            "Failed hashing LRAT checker {}: {e}",
            tools.lrat_check.display()
        )
    })?;
    if !is_valid_sha256_hex(&checker_sha) {
        return Err(format!("Unexpected non-64-hex checker SHA-256 '{checker_sha}'"));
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

    let ver_path = cfg
        .run_dir
        .join(format!("verified_{}.jsonl", cfg.target_id));
    let edges_path = cfg
        .run_dir
        .join(format!("recube_trees_{}.jsonl", cfg.target_id));
    let ver_list: Vec<VerifiedRecord> = load_jsonl(&ver_path)?;
    if ver_list.is_empty() {
        return Err(format!(
            "verify-lrat-batch refuses empty verified journal {} (cannot succeed vacuously)",
            ver_path.display()
        ));
    }
    let edges: Vec<RecubeTreeEdge> = load_jsonl(&edges_path)?;

    let mut seen_parents: HashSet<&str> = HashSet::with_capacity(edges.len());
    for e in &edges {
        if !seen_parents.insert(e.parent_tag.as_str()) {
            return Err(format!(
                "Duplicate split parent '{}' in {}",
                e.parent_tag,
                edges_path.display()
            ));
        }
    }

    let mut ver_map: HashMap<String, VerifiedRecord> = HashMap::with_capacity(ver_list.len());
    for r in ver_list {
        if ver_map.insert(r.branch_tag.clone(), r).is_some() {
            return Err(format!(
                "Duplicate verified record in {}",
                ver_path.display()
            ));
        }
    }

    // Reconstruct context fresh in memory (never trust cached spec files for mode).
    let ctx = build_target_context_fresh(&cfg.target_id)?;
    let obligation_am = ctx.default_assume_minimal;
    let nodes = reconstruct_leaf_specs(
        &cfg.target_id,
        target_state.n_base_branches,
        &edges,
        obligation_am,
    );

    let mut sorted_tags: Vec<String> = ver_map.keys().cloned().collect();
    sorted_tags.sort();
    if let Some(lim) = cfg.limit {
        sorted_tags.truncate(lim);
    }

    let total_records = sorted_tags.len();
    let mut jobs: Vec<ReplayJob> = Vec::with_capacity(total_records);
    let mut missing_leaves: Vec<MissingLeafInfo> = Vec::new();
    let mut need_kg3_templates = false;
    let mut branch_modes: HashSet<(usize, bool)> = HashSet::new();

    for tag in &sorted_tags {
        let rec = ver_map.get(tag).unwrap().clone();
        let spec = nodes.get(tag).cloned().ok_or_else(|| {
            format!(
                "Record '{}' not found in reconstructed tree from canonical roots/edges (synthetic empty-cube fallback forbidden)",
                tag
            )
        })?;
        if let Some(arch) = find_archive_path(&cfg.repo_root, &cfg.lrat_dir, &cfg.target_id, &rec)
        {
            if rec.cnf_encoding.as_deref() == Some(KG3_ENCODING) {
                need_kg3_templates = true;
            }
            branch_modes.insert((spec.branch_id, spec.assume_minimal));
            jobs.push(ReplayJob {
                spec,
                rec,
                archive_path: arch,
            });
        } else {
            missing_leaves.push(MissingLeafInfo {
                branch_tag: spec.branch_tag,
                branch_id: spec.branch_id,
                rec_level: spec.rec_level,
                is_refutation: spec.is_refutation,
                assume_minimal: spec.assume_minimal,
                cube_lits: spec.cube_lits,
                refute_cubes: spec.refute_cubes,
                expected_archive: cfg
                    .lrat_dir
                    .join(&cfg.target_id)
                    .join(format!("{}.lrat.zst", rec.branch_tag))
                    .display()
                    .to_string(),
            });
        }
    }

    let cache = Arc::new(BaseCnfCache::new_in_memory(cfg.repo_root.clone()));
    // Preload base branch CNFs once before spawning worker threads.
    for am in [true, false] {
        let mut bids: Vec<usize> = branch_modes
            .iter()
            .filter(|(_, m)| *m == am)
            .map(|(b, _)| *b)
            .collect();
        bids.sort_unstable();
        if !bids.is_empty() {
            cache.preload_target_branches(&cfg.target_id, &bids, am)?;
        }
    }
    let templates = if need_kg3_templates {
        Some(Arc::new(cache.kg3_templates()?))
    } else {
        None
    };

    let telemetry = ReplayPublisher::open_from_env(&cfg.target_id, total_records);
    if let Some(ref pub_) = telemetry {
        let _ = pub_.emit(0, 0, missing_leaves.len(), total_records, 0.0, 0.0, "running");
    }

    let n_workers = cfg.workers.max(1).min(jobs.len().max(1));
    let cpus = discover_cpus(cfg.pin_mode);
    let stop = Arc::new(AtomicBool::new(false));
    let (tx_job, rx_job) = bounded::<ReplayJob>(n_workers * 4);
    let (tx_res, rx_res) = bounded::<ReplayOutcome>(n_workers * 4);

    let done_verified = Arc::new(AtomicUsize::new(0));
    let done_failed = Arc::new(AtomicUsize::new(0));

    let mut handles = Vec::with_capacity(n_workers);
    for w in 0..n_workers {
        let rx = rx_job.clone();
        let tx = tx_res.clone();
        let tools_c = tools.clone();
        let cache_c = Arc::clone(&cache);
        let tmpl_c = templates.clone();
        let tmp_c = scratch.0.clone();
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
            while let Ok(job) = rx.recv() {
                if stop_c.load(Ordering::Relaxed) {
                    break;
                }
                let out = verify_one_leaf(
                    &tools_c,
                    &cache_c,
                    tmpl_c.as_deref(),
                    &tmp_c,
                    w,
                    &job,
                    to_sec,
                    &stop_c,
                );
                if tx.send(out).is_err() {
                    break;
                }
            }
            set_worker_pin_cpu(None);
        }));
    }
    drop(rx_job);
    drop(tx_res);

    let total_archived = jobs.len();
    let stop_feeder = Arc::clone(&stop);
    let feeder = std::thread::spawn(move || {
        for job in jobs {
            if stop_feeder.load(Ordering::Relaxed) {
                break;
            }
            if tx_job.send(job).is_err() {
                break;
            }
        }
    });

    let mut archived_verified = 0usize;
    let mut archived_failed = 0usize;
    let mut sha256_mismatches = 0usize;
    let mut total_check_cpu_sec = 0.0f64;
    let mut failed_leaves: Vec<FailedLeafInfo> = Vec::new();
    let mut a2_stopped = false;
    let mut last_mv = Instant::now();

    for outcome in rx_res {
        match outcome {
            ReplayOutcome::Verified { check_cpu_sec } => {
                archived_verified += 1;
                total_check_cpu_sec += check_cpu_sec;
                done_verified.store(archived_verified, Ordering::Relaxed);
            }
            ReplayOutcome::Failed { info, sha_mismatch } => {
                archived_failed += 1;
                total_check_cpu_sec += info.check_cpu_sec;
                if sha_mismatch {
                    sha256_mismatches += 1;
                }
                failed_leaves.push(info);
                done_failed.store(archived_failed, Ordering::Relaxed);
            }
        }
        if a2_stop_requested() {
            stop.store(true, Ordering::SeqCst);
            a2_stopped = true;
        }
        if last_mv.elapsed() >= Duration::from_secs(30) {
            if let Some(ref pub_) = telemetry {
                let _ = pub_.emit(
                    archived_verified,
                    archived_failed,
                    missing_leaves.len(),
                    total_records,
                    t0.elapsed().as_secs_f64(),
                    total_check_cpu_sec,
                    "running",
                );
            }
            last_mv = Instant::now();
        }
    }

    let mut worker_panic = false;
    if feeder.join().is_err() {
        worker_panic = true;
    }
    for h in handles {
        if h.join().is_err() {
            worker_panic = true;
        }
    }
    drop(scratch);

    let wall_sec = t0.elapsed().as_secs_f64();
    let short_count = !a2_stopped && (archived_verified + archived_failed != total_archived);
    let term_status = if a2_stopped {
        "interrupted"
    } else if archived_failed > 0 || worker_panic || short_count {
        "failed"
    } else {
        "completed"
    };
    if let Some(ref pub_) = telemetry {
        let _ = pub_.emit(
            archived_verified,
            archived_failed,
            missing_leaves.len(),
            total_records,
            wall_sec,
            total_check_cpu_sec,
            term_status,
        );
    }

    let report = json!({
        "ts": utc_now_iso(),
        "diagnostic_only": true,
        "not_a_closure_certificate": true,
        "target_id": cfg.target_id,
        "run_dir": cfg.run_dir.display().to_string(),
        "lrat_dir": cfg.lrat_dir.display().to_string(),
        "checker_path": tools.lrat_check.display().to_string(),
        "checker_sha256": checker_sha,
        "workers": n_workers,
        "pin_mode": cfg.pin_mode.as_str(),
        "total_verified_records": total_records,
        "archived_present": total_archived,
        "archived_verified": archived_verified,
        "archived_failed": archived_failed,
        "sha256_mismatches": sha256_mismatches,
        "missing_leaves_count": missing_leaves.len(),
        "worker_panic": worker_panic,
        "stopped_by_a2": a2_stopped,
        "wall_sec": (wall_sec * 1000.0).round() / 1000.0,
        "total_check_cpu_sec": (total_check_cpu_sec * 1000.0).round() / 1000.0,
        "failed_leaves": failed_leaves,
        "missing_leaves": missing_leaves,
    });
    atomic_write_json(&cfg.out_path, &report, false)
        .map_err(|e| format!("Failed writing {}: {e}", cfg.out_path.display()))?;

    outln!(
        "[VERIFY_LRAT_BATCH:DIAGNOSTIC_ONLY] target={} total={} verified={} failed={} missing={} wall={:.2}s check_cpu={:.2}s out={}",
        cfg.target_id,
        total_records,
        archived_verified,
        archived_failed,
        missing_leaves.len(),
        wall_sec,
        total_check_cpu_sec,
        cfg.out_path.display()
    );

    if a2_stopped {
        acknowledge_a2_stop();
        return Ok(true);
    }
    if worker_panic || short_count {
        return Err(format!(
            "verify-lrat-batch internal failure for {}: worker_panic={} completed={}/{}",
            cfg.target_id,
            worker_panic,
            archived_verified + archived_failed,
            total_archived
        ));
    }
    if archived_failed > 0 || !missing_leaves.is_empty() {
        return Err(format!(
            "verify-lrat-batch failed for {}: failed={} missing={}",
            cfg.target_id,
            archived_failed,
            missing_leaves.len()
        ));
    }
    Ok(false)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reconstruct_leaf_specs_accumulates_cubes_and_refutations() {
        let edges = vec![RecubeTreeEdge {
            parent_tag: "t_b000".into(),
            branch_id: 0,
            rec_level: 0,
            next_level: Some(1),
            reason: None,
            used_fallback_cubes: None,
            ref_tag: "t_b000_R1_ref".into(),
            child_tags: vec!["t_b000_R1_c000".into(), "t_b000_R1_c001".into()],
            n_cubes: 2,
            cubes: vec![vec![5], vec![-5]],
            cuber: Some("factor_lookahead".into()),
            ts: None,
        }];
        let nodes = reconstruct_leaf_specs("t", 1, &edges, true);
        assert_eq!(nodes["t_b000_R1_c000"].cube_lits, vec![5]);
        assert_eq!(nodes["t_b000_R1_c001"].cube_lits, vec![-5]);
        assert!(nodes["t_b000_R1_ref"].is_refutation);
        assert_eq!(nodes["t_b000_R1_ref"].refute_cubes, vec![vec![5], vec![-5]]);
    }

    #[test]
    fn h5_batch_replay_rejects_limit_zero_and_empty_journal() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .unwrap()
            .parent()
            .unwrap()
            .to_path_buf();
        let scratch = Scratch::new(&std::env::temp_dir()).unwrap();
        let run_dir = scratch.0.join("run");
        fs::create_dir_all(&run_dir).unwrap();
        let base_cfg = |limit: Option<usize>| ReplayConfig {
            repo_root: root.clone(),
            run_dir: run_dir.clone(),
            target_id: "rect1x1x1_f2_r1_m0".into(),
            lrat_dir: scratch.0.join("lrat"),
            specs_cache_dir: scratch.0.join("specs"),
            base_cache_dir: scratch.0.join("base"),
            tmp_dir: scratch.0.join("tmp"),
            out_path: scratch.0.join("out.json"),
            workers: 1,
            pin_mode: PinMode::Off,
            timeout_sec: 10.0,
            limit,
        };
        let err0 = run_verify_lrat_batch(base_cfg(Some(0))).unwrap_err();
        assert!(err0.contains("limit 0"), "Unexpected error: {err0}");

        // Write valid state.json with empty verified journal -> MUST fail (not succeed vacuously!)
        let tools = ToolPaths::from_repo_root(&root);
        if !tools.lrat_check.is_file() {
            return;
        }
        let state = json!({
            "version": 1,
            "targets": {
                "rect1x1x1_f2_r1_m0": {
                    "target_id": "rect1x1x1_f2_r1_m0",
                    "status": "ACTIVE",
                    "q": 2,
                    "core_rank": 1,
                    "peel_cost": 0,
                    "implied_full_lb_if_unsat": 2,
                    "core_dims": [1, 1, 1],
                    "mode_perm": [0, 1, 2],
                    "n_base_branches": 1,
                    "aut_meta": {}
                }
            }
        });
        fs::write(run_dir.join("state.json"), serde_json::to_string(&state).unwrap()).unwrap();
        let err_empty = run_verify_lrat_batch(base_cfg(None)).unwrap_err();
        assert!(err_empty.contains("empty verified journal"), "Unexpected error: {err_empty}");
    }
}
