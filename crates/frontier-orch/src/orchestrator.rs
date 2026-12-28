use crate::cnf::{
    leaf_encoding_with_stab, BaseCnfCache, Bcp0Engine, ContractionMode, Kg3Templates,
    AUTO_ENCODING, F3_SYMBOLIC_ENCODING, F3_SYMBOLIC_V2_ENCODING, KG3_ENCODING, KG3_TARGET,
    SYMBOLIC_ENCODING, SYMBOLIC_V2_ENCODING, SYMBOLIC_V3_ENCODING, SYMBOLIC_V4_ENCODING,
};
use crate::controller::{AdaptiveController, ControllerOptions, LeafOutcome, RecubeDepthPolicy};
use crate::features::N_TOTAL_FEATURES;
use crate::solver::{
    generate_tautology_cubes, run_drat_trim, run_march_cu, run_solver_monitored, thread_cpu,
    verify_and_compress_lrat, verify_and_compress_lrat_opts, verify_sat_model_rust, SolveStatus,
    ToolPaths,
};
use crate::storage::{free_gb, ProofStorage, SPILL_PREFIX};
use crate::types::{
    append_durable, append_jsonl, atomic_write_json, sort_pending_specs, utc_now_iso, ArmDecision,
    CampaignState, ControllerMode, CuberMode, LeafSpec, RecubeTreeEdge, SolverKind, TargetState,
    VerifiedRecord,
};
use crossbeam_channel::{bounded, unbounded, Receiver, Sender};
use serde_json::{json, Value};
use std::collections::{HashMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, Condvar, Mutex};
use std::time::{Duration, Instant};

static GLOBAL_STOP_SIG: AtomicBool = AtomicBool::new(false);

extern "C" fn handle_signal(_sig: libc::c_int) {
    GLOBAL_STOP_SIG.store(true, Ordering::SeqCst);
}

/// Graceful-stop signals: SIGINT (Ctrl-C), SIGTERM (kill) and SIGHUP (terminal or pane
/// closed). Each only sets a flag; the main loop drains in-flight leaves back to
/// `pending_specs` and writes the final state.json checkpoint before exiting.
const STOP_SIGNALS: [libc::c_int; 3] = [libc::SIGINT, libc::SIGTERM, libc::SIGHUP];

fn install_signal_handlers() {
    GLOBAL_STOP_SIG.store(false, Ordering::SeqCst);
    for sig in STOP_SIGNALS {
        unsafe {
            libc::signal(sig, handle_signal as *const () as libc::sighandler_t);
        }
    }
}

// ---------------------------------------------------------------------------
// Shared CPU Token Pool (Zero Oversubscription, Priority for Verify Pool)
// ---------------------------------------------------------------------------

#[derive(Debug, Default)]
struct TokenState {
    solve_active: usize,
    verify_active: usize,
    verify_waiting: usize,
    free_cpus: std::collections::VecDeque<usize>,
}

/// Single shared CPU semaphore across `solve_pool` and `verify_pool`.
/// Guarantees `solve_active + verify_active <= max_cpu_slots` AND
/// `verify_active <= max_verify_concurrent` at all times, with priority given
/// to waiting verification workers so completed proofs drain immediately without
/// RAM buildup or CPU oversubscription. When physical/CCD pinning is enabled,
/// each acquired token leases a dedicated CPU core ID that spawned subprocesses
/// bind to via `sched_setaffinity` inside `pre_exec`.
pub struct CpuTokenPool {
    pub max_cpu_slots: usize,
    pub max_verify_concurrent: usize,
    state: Mutex<TokenState>,
    cvar: Condvar,
}

pub struct CpuTokenGuard {
    pool: Arc<CpuTokenPool>,
    is_verify: bool,
    pinned_cpu: Option<usize>,
    prev_pin: Option<usize>,
}

impl Drop for CpuTokenGuard {
    fn drop(&mut self) {
        crate::pin::set_worker_pin_cpu(self.prev_pin);
        let mut st = self.pool.state.lock().unwrap();
        if self.is_verify {
            st.verify_active = st.verify_active.saturating_sub(1);
        } else {
            st.solve_active = st.solve_active.saturating_sub(1);
        }
        if let Some(cpu) = self.pinned_cpu {
            st.free_cpus.push_front(cpu);
        }
        self.pool.cvar.notify_all();
    }
}

impl CpuTokenPool {
    #[allow(dead_code)]
    pub fn new(max_cpu_slots: usize, max_verify_concurrent: usize) -> Arc<Self> {
        Self::new_with_pin(
            max_cpu_slots,
            max_verify_concurrent,
            crate::pin::PinMode::Off,
        )
    }

    pub fn new_with_pin(
        max_cpu_slots: usize,
        max_verify_concurrent: usize,
        pin_mode: crate::pin::PinMode,
    ) -> Arc<Self> {
        let slots = max_cpu_slots.max(1);
        let vmax = max_verify_concurrent.clamp(1, slots);
        let mut free_cpus = std::collections::VecDeque::new();
        if pin_mode != crate::pin::PinMode::Off {
            let discovered = crate::pin::discover_cpus(pin_mode);
            if !discovered.is_empty() {
                for i in 0..slots {
                    free_cpus.push_back(discovered[i % discovered.len()]);
                }
            }
        }
        Arc::new(Self {
            max_cpu_slots: slots,
            max_verify_concurrent: vmax,
            state: Mutex::new(TokenState {
                free_cpus,
                ..TokenState::default()
            }),
            cvar: Condvar::new(),
        })
    }

    pub fn acquire_solve(self: &Arc<Self>) -> CpuTokenGuard {
        let mut st = self.state.lock().unwrap();
        while (st.solve_active + st.verify_active) >= self.max_cpu_slots
            || (st.verify_waiting > 0 && st.verify_active < self.max_verify_concurrent)
        {
            st = self.cvar.wait(st).unwrap();
        }
        st.solve_active += 1;
        let pinned_cpu = st.free_cpus.pop_front();
        drop(st);
        let prev_pin = crate::pin::set_worker_pin_cpu(pinned_cpu);
        if let Some(cpu) = pinned_cpu {
            let _ = crate::pin::pin_current_thread(cpu);
        }
        CpuTokenGuard {
            pool: Arc::clone(self),
            is_verify: false,
            pinned_cpu,
            prev_pin,
        }
    }

    pub fn acquire_verify(self: &Arc<Self>) -> CpuTokenGuard {
        let mut st = self.state.lock().unwrap();
        st.verify_waiting += 1;
        while (st.solve_active + st.verify_active) >= self.max_cpu_slots
            || st.verify_active >= self.max_verify_concurrent
        {
            st = self.cvar.wait(st).unwrap();
        }
        st.verify_waiting -= 1;
        st.verify_active += 1;
        let pinned_cpu = st.free_cpus.pop_front();
        drop(st);
        let prev_pin = crate::pin::set_worker_pin_cpu(pinned_cpu);
        if let Some(cpu) = pinned_cpu {
            let _ = crate::pin::pin_current_thread(cpu);
        }
        CpuTokenGuard {
            pool: Arc::clone(self),
            is_verify: true,
            pinned_cpu,
            prev_pin,
        }
    }

    pub fn snapshot(&self) -> (usize, usize) {
        let st = self.state.lock().unwrap();
        (st.solve_active, st.verify_active)
    }
}

/// Conservative additional headroom estimate, not a reservation or an RSS limit.
fn adaptive_proof_cap(base: f64, upper: Option<f64>, scratch: f64, ram: f64, slots: usize) -> f64 {
    let Some(upper) = upper.filter(|v| v.is_finite() && *v > base) else {
        return base;
    };
    if !scratch.is_finite() || !ram.is_finite() || slots == 0 {
        return base;
    }
    // Allow simultaneous raw and converted proofs and leave host headroom.
    let share = ((scratch - 4.0).max(0.0) / (2.0 * slots as f64))
        .min((ram - 8.0).max(0.0) / (2.0 * slots as f64));
    base.max(upper.min(share))
}

/// Only one exceptional proof may borrow extra capacity across the solve
/// and verification pipeline; dropping the permit releases it on every exit.
struct ProofBoostPermit(Arc<AtomicBool>);

impl ProofBoostPermit {
    fn try_acquire(flag: &Arc<AtomicBool>) -> Option<Self> {
        flag.compare_exchange(false, true, Ordering::AcqRel, Ordering::Acquire)
            .ok()
            .map(|_| Self(Arc::clone(flag)))
    }
}

impl Drop for ProofBoostPermit {
    fn drop(&mut self) {
        self.0.store(false, Ordering::Release);
    }
}

fn job_proof_cap_bytes(
    cfg: &RunConfig,
    boost_slot: &Arc<AtomicBool>,
    storage: &ProofStorage,
    dir: &Path,
    eligible: bool,
) -> (u64, Option<ProofBoostPermit>) {
    let base = cfg.max_raw_lrat_gb;
    let base_bytes = (base * 1073741824.0) as u64;
    if base_bytes == 0 || cfg.adaptive_raw_lrat_max_gb.is_none() || !eligible {
        return (base_bytes, None);
    }
    // Check the actual destination (possibly a quota-limited spill volume).
    let scratch = free_gb(dir);
    let ram = fs::read_to_string("/proc/meminfo")
        .ok()
        .and_then(|s| {
            s.lines().find_map(|l| {
                l.strip_prefix("MemAvailable:")?
                    .split_whitespace()
                    .next()?
                    .parse::<f64>()
                    .ok()
            })
        })
        .unwrap_or(0.0)
        / 1048576.0;
    // With only one boosted job, require four times its cap in currently
    // available scratch/RAM after fixed reserves. Other jobs retain baseline
    // caps. This is a conservative heuristic, not a physical reservation.
    let proposed = (adaptive_proof_cap(base, cfg.adaptive_raw_lrat_max_gb, scratch, ram, 2)
        * 1073741824.0) as u64;
    if proposed <= base_bytes || !storage.can_boost(dir, proposed) {
        return (base_bytes, None);
    }
    match ProofBoostPermit::try_acquire(boost_slot) {
        Some(permit) => (proposed, Some(permit)),
        None => (base_bytes, None),
    }
}

#[cfg(test)]
#[test]
fn proof_boost_permit_is_exclusive_and_released() {
    let flag = Arc::new(AtomicBool::new(false));
    let permit = ProofBoostPermit::try_acquire(&flag).expect("first permit");
    assert!(ProofBoostPermit::try_acquire(&flag).is_none());
    drop(permit);
    assert!(ProofBoostPermit::try_acquire(&flag).is_some());
}

#[cfg(test)]
#[test]
fn adaptive_proof_cap_respects_floor_ceiling_and_headroom() {
    assert_eq!(adaptive_proof_cap(3.0, None, 1000.0, 1000.0, 8), 3.0);
    assert_eq!(adaptive_proof_cap(3.0, Some(7.0), 10.0, 1000.0, 8), 3.0);
    assert_eq!(adaptive_proof_cap(3.0, Some(7.0), 1000.0, 1000.0, 8), 7.0);
    assert_eq!(adaptive_proof_cap(3.0, Some(7.0), 84.0, 1000.0, 8), 5.0);
}

/// Prefer one probe from a family before launching many siblings. Bound the
/// scan to keep dispatch overhead small; retain normal order on ties.
fn sibling_queue_index(pending: &[LeafSpec], in_flight: &HashMap<u64, LeafSpec>) -> usize {
    let Some(first) = pending.first() else {
        return 0;
    };
    if first.is_refutation {
        return 0;
    }
    let family_of = |spec: &LeafSpec| {
        let p = crate::features::infer_parent_tag(&spec.branch_tag);
        if p.is_empty() {
            spec.branch_tag.clone()
        } else {
            p
        }
    };
    let mut counts: HashMap<String, usize> = HashMap::new();
    for spec in in_flight
        .values()
        .filter(|s| s.target_id == first.target_id && !s.is_refutation)
    {
        *counts.entry(family_of(spec)).or_default() += 1;
    }
    let mut best = 0;
    let mut best_count = counts.get(&family_of(first)).copied().unwrap_or(0);
    for (i, spec) in pending.iter().take(256).enumerate().skip(1) {
        if spec.is_refutation || spec.rec_level != first.rec_level {
            break;
        }
        let count = counts.get(&family_of(spec)).copied().unwrap_or(0);
        if count < best_count {
            best = i;
            best_count = count;
            if count == 0 {
                break;
            }
        }
    }
    best
}

pub fn dir_size_bytes(path: &Path) -> u64 {
    if !path.exists() {
        return 0;
    }
    let mut total = 0u64;
    let mut stack = vec![path.to_path_buf()];
    while let Some(cur) = stack.pop() {
        if let Ok(rd) = fs::read_dir(&cur) {
            for ent in rd.flatten() {
                let p = ent.path();
                if let Ok(md) = ent.metadata() {
                    if md.is_dir() {
                        if !ent.file_name().to_string_lossy().starts_with(SPILL_PREFIX) {
                            stack.push(p);
                        }
                    } else {
                        total += md.len();
                    }
                }
            }
        }
    }
    total
}

// Fields 14..17 of /proc/PID/stat are user, system and waited-for child
// ticks. A live child moves into its parent's counters when wait() reaps it.
fn process_ticks(stat: &str) -> Option<(u64, u64)> {
    let mut fields = stat.rsplit_once(')')?.1.split_whitespace().skip(11);
    let mut next = || fields.next()?.parse::<u64>().ok();
    Some((next()? + next()?, next()? + next()?))
}

fn reaped_ticks() -> Option<u64> {
    process_ticks(&fs::read_to_string("/proc/self/stat").ok()?).map(|(_, ticks)| ticks)
}

#[test]
fn process_ticks_handles_parentheses_and_missing_fields() {
    let stat = "12 (a ) b) S 1 2 3 4 5 6 7 8 9 10 101 102 201 202 99";
    assert_eq!(process_ticks(stat), Some((203, 403)));
    assert_eq!(process_ticks("12 (short) S 1"), None);
}

/// Sample total CPU ticks consumed by descendant worker subprocesses (reaped + live)
/// for computing `worker_cpu_sec` and `effective_parallelism`.
fn sample_worker_ticks() -> Option<u64> {
    let self_pid = std::process::id();
    let reaped = reaped_ticks()?;
    let mut cpu_by_pid = HashMap::new();
    let mut children: HashMap<u32, Vec<u32>> = HashMap::new();
    if let Ok(rd) = fs::read_dir("/proc") {
        for ent in rd.flatten() {
            let Some(name) = ent.file_name().to_str().map(|s| s.to_string()) else {
                continue;
            };
            let Ok(pid) = name.parse::<u32>() else {
                continue;
            };
            let Ok(stat) = fs::read_to_string(ent.path().join("stat")) else {
                continue;
            };
            let Some(rparen) = stat.rfind(')') else {
                continue;
            };
            let parts: Vec<&str> = stat[rparen + 1..].split_whitespace().collect();
            if parts.len() > 2 {
                if let Ok(ppid) = parts[1].parse::<u32>() {
                    children.entry(ppid).or_default().push(pid);
                    if let Some((own, waited)) = process_ticks(&stat) {
                        cpu_by_pid.insert(pid, own + waited);
                    }
                }
            }
        }
    }

    let mut stack = vec![self_pid];
    let mut seen = HashSet::new();
    while let Some(p) = stack.pop() {
        if !seen.insert(p) {
            continue;
        }
        if let Some(ch) = children.get(&p) {
            for &cpid in ch {
                stack.push(cpid);
            }
        }
    }

    // Discard a sample that raced with wait() instead of counting a job twice.
    (reaped == reaped_ticks()?).then(|| {
        reaped
            + seen
                .iter()
                .filter(|&&pid| pid != self_pid)
                .filter_map(|pid| cpu_by_pid.get(pid))
                .sum::<u64>()
    })
}

fn enforce_lrat_archive_budget(
    repo_root: &Path,
    lrat_dir: &Path,
    max_archive_gb: f64,
    run_dir: &Path,
    protected_targets: &HashSet<String>,
) -> (usize, f64) {
    if max_archive_gb <= 0.0 || !lrat_dir.exists() {
        return (0, 0.0);
    }
    let max_bytes = (max_archive_gb * (1024.0 * 1024.0 * 1024.0)) as u64;
    let target_bytes = ((max_bytes as f64) * 0.85) as u64;

    let mut entries: Vec<(u64, bool, PathBuf)> = Vec::new();
    let mut total = 0u64;
    let mut stack = vec![lrat_dir.to_path_buf()];
    while let Some(cur) = stack.pop() {
        let is_prot = cur
            .strip_prefix(lrat_dir)
            .ok()
            .and_then(|r| r.components().next())
            .and_then(|c| c.as_os_str().to_str())
            .map(|t| protected_targets.contains(t))
            .unwrap_or(false);
        if let Ok(rd) = fs::read_dir(&cur) {
            for ent in rd.flatten() {
                let p = ent.path();
                if let Ok(md) = ent.metadata() {
                    if md.is_dir() {
                        stack.push(p);
                    } else if p.to_string_lossy().ends_with(".lrat.zst") {
                        let sz = md.len();
                        total += sz;
                        let is_ref = p.to_string_lossy().ends_with("_ref.lrat.zst");
                        entries.push((sz, is_ref || is_prot, p));
                    }
                }
            }
        }
    }
    if total <= max_bytes {
        return (0, 0.0);
    }
    entries.sort_by(|a, b| a.1.cmp(&b.1).then_with(|| b.0.cmp(&a.0)));
    let mut pruned = 0usize;
    let mut freed = 0u64;
    let prune_log = run_dir.join("pruned_lrat_archives.jsonl");
    for (sz, keep, p) in entries {
        if total <= target_bytes {
            break;
        }
        if keep {
            continue;
        }
        if fs::remove_file(&p).is_ok() {
            total = total.saturating_sub(sz);
            freed += sz;
            pruned += 1;
            let rel = p
                .strip_prefix(repo_root)
                .map(|r| r.display().to_string())
                .unwrap_or_else(|_| p.display().to_string());
            let _ = append_jsonl(
                &prune_log,
                &json!({"path": rel, "bytes": sz, "ts": utc_now_iso()}),
            );
        }
    }
    (
        pruned,
        ((freed as f64 / (1024.0 * 1024.0 * 1024.0)) * 1000.0).round() / 1000.0,
    )
}

#[derive(Debug, Clone)]
pub struct RunConfig {
    pub repo_root: PathBuf,
    pub run_dir: PathBuf,
    pub lrat_dir: PathBuf,
    pub witness_dir: PathBuf,
    pub tmp_dir: PathBuf,
    pub specs_cache_dir: PathBuf,
    pub base_cache_dir: PathBuf,
    pub targets: Vec<String>,
    #[allow(dead_code)]
    pub workers: usize,
    pub max_cpu_slots: usize,
    pub max_verify_concurrent: usize,
    pub wall_budget_sec: f64,
    pub disk_min_gb: f64,
    pub ss3_timeout: f64,
    pub hard_timeout: f64,
    pub drat_trim_timeout: f64,
    pub max_raw_lrat_gb: f64,
    pub max_rec_level: usize,
    pub recube_depth_policy: RecubeDepthPolicy,
    pub status_interval: f64,
    pub state_interval: f64,
    pub kg3_tight: bool,
    pub contraction_mode: ContractionMode,
    pub stabilizer_c0: bool,
    pub fresh_controller: bool,
    pub actual_recube_cost: bool,
    pub sibling_aware_queue: bool,
    pub horizon_ml: bool,
    pub explore_cpu_pct: Option<f64>,
    pub closure_telemetry: bool,
    pub retain_all_lrat: bool,
    pub archive_coverage_only: bool,
    pub adaptive_binary_recube: bool,
    pub no_timeout_shortening: bool,
    pub adaptive_timeout_max: Option<f64>,
    pub adaptive_raw_lrat_max_gb: Option<f64>,
    pub retry_hard_timeouts: bool,
    pub archive_lrat: bool,
    pub max_lrat_archive_gb: f64,
    pub solver: String,
    pub pin_mode: crate::pin::PinMode,
    pub cuber_mode: CuberMode,
    pub controller_mode: ControllerMode,
    pub controller_tier2_min_leaves: usize,
    pub controller_refit_every_leaves: usize,
    pub controller_refit_interval: f64,
    pub controller_explore_workers: usize,
    pub controller_warm_start: Option<PathBuf>,
    pub controller_arms: Option<Vec<String>>,
    pub controller_log_decisions: bool,
}

struct SolveJob {
    max_raw_bytes: u64,
    proof_boost: Option<ProofBoostPermit>,
    proof_stem: PathBuf,
    job_id: u64,
    spec: LeafSpec,
    q: u32,
    decision: ArmDecision,
    features: [f64; N_TOTAL_FEATURES],
    archive_lrat: bool,
    cancel_flag: Arc<AtomicBool>,
    paired_base_cpu: Option<f64>,
    paired_base_arm: Option<String>,
}

#[derive(Debug, Clone)]
struct SpecialistHandoff {
    orig_arm_id: String,
    cap_sec: f64,
    specialist_cpu_sec: f64,
    specialist_conflicts: u64,
}

struct VerifyJob {
    job_id: u64,
    spec: LeafSpec,
    q: u32,
    decision: ArmDecision,
    features: [f64; N_TOTAL_FEATURES],
    cnf_path: PathBuf,
    proof_path: PathBuf,
    lrat_path: PathBuf,
    dest_zst_path: PathBuf,
    archive_lrat: bool,
    max_raw_bytes: u64,
    _proof_boost: Option<ProofBoostPermit>,
    n_vars: usize,
    solve_cpu_sec: f64,
    solve_wall_sec: f64,
    conflicts: u64,
    cancel_flag: Arc<AtomicBool>,
    t0: Instant,
    handoff: Option<SpecialistHandoff>,
}

enum CompletedEvent {
    Unsat {
        job_id: u64,
        spec: LeafSpec,
        q: u32,
        decision: ArmDecision,
        features: [f64; N_TOTAL_FEATURES],
        solver_label: String,
        conflicts: u64,
        solve_cpu_sec: f64,
        drat_trim_sec: f64,
        lrat_check_sec: f64,
        zstd_sec: f64,
        wall_sec: f64,
        raw_lrat_bytes: u64,
        raw_lrat_sha256: String,
        lrat_zst_bytes: u64,
        lrat_zst_sha256: String,
        lrat_zst_path: String,
        fallback_triggered: bool,
        paired_base_cpu: Option<f64>,
        paired_base_arm: Option<String>,
        handoff: Option<SpecialistHandoff>,
    },
    Sat {
        job_id: u64,
        spec: LeafSpec,
        q: u32,
        decision: ArmDecision,
        features: [f64; N_TOTAL_FEATURES],
        conflicts: u64,
        cpu_sec: f64,
        wall_sec: f64,
        witness_file: String,
        paired_base_cpu: Option<f64>,
        paired_base_arm: Option<String>,
        handoff: Option<SpecialistHandoff>,
    },
    Recubed {
        job_id: u64,
        spec: LeafSpec,
        q: u32,
        decision: ArmDecision,
        features: [f64; N_TOTAL_FEATURES],
        reason: String,
        cuber_used: String,
        used_fallback_cubes: bool,
        cubes: Vec<Vec<i32>>,
        ref_tag: String,
        ref_verified: Option<VerifiedRecord>,
        child_tags: Vec<String>,
        children: Vec<LeafSpec>,
        conflicts: u64,
        solve_cpu_sec: f64,
        total_cpu_sec: f64,
        handoff: Option<SpecialistHandoff>,
    },
    NonTerminal {
        job_id: u64,
        spec: LeafSpec,
        q: u32,
        decision: ArmDecision,
        features: [f64; N_TOTAL_FEATURES],
        status: String,
        conflicts: u64,
        cpu_sec: f64,
        fallback_triggered: bool,
        paired_base_cpu: Option<f64>,
        paired_base_arm: Option<String>,
        handoff: Option<SpecialistHandoff>,
    },
}

fn solver_label_for(decision: &ArmDecision, fell_back: bool) -> String {
    if fell_back {
        return "cadical-3.1.0-unsat-fallback".to_string();
    }
    match decision.solver {
        SolverKind::Kissat => format!("kissat-4.0.4:{}", decision.arm_id),
        SolverKind::Cadical => format!("cadical-3.1.0:{}", decision.arm_id),
        SolverKind::Nodus => format!("nodus:{}", decision.arm_id),
    }
}

/// `factor:F/march:M` (plus `/factor2:N` once the opt-in two-ply cuber was used).
fn cubers_log_fragment((f, f2, m): (u64, u64, u64)) -> String {
    if f2 > 0 {
        format!("factor:{}/factor2:{}/march:{}", f, f2, m)
    } else {
        format!("factor:{}/march:{}", f, m)
    }
}

/// Select recube cubes according to `cuber_mode` and field `q`:
/// - `CuberMode::Auto`: uses native CSR primary-factor lookahead (`factor_lookahead`) on F_2 (`q == 2`)
///   or on F_3 (`q == 3`) when an F3 contraction encoding (`f3-v1` / `f3-v2`) is active,
///   whenever exact factor variables are available and lookahead yields >= 2 cubes with non-trivial
///   propagation; seamlessly falls back to `march_cu` otherwise.
/// - `CuberMode::FactorLookahead`: attempts `factor_lookahead` first, falling back to `march_cu` if `None`.
/// - `CuberMode::FactorLookahead2Ply` (opt-in only): attempts the two-ply `factor_lookahead_2ply`
///   split first, falling back to `march_cu` if `None`.
/// - `CuberMode::MarchCu`: always uses `march_cu`.
///
/// Writes the base CNF to `cnf_path` lazily only right before invoking `march_cu`
/// (when `encoding.is_some()` or `cnf_path` does not yet exist).
///
/// Returns `(cubes, cuber_label, used_fallback_tautology, cuber_cpu_sec)`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn select_recube_cubes(
    tools: &ToolPaths,
    bd: &crate::cnf::BaseBranchData,
    active_bcp0: &Bcp0Engine,
    encoding: Option<&str>,
    cuber_mode: CuberMode,
    q: u32,
    cube_lits: &[i32],
    depth: usize,
    cnf_path: &Path,
    cubes_path: &Path,
) -> (Vec<Vec<i32>>, &'static str, bool, f64) {
    let f3_contraction_active = matches!(
        encoding,
        Some(F3_SYMBOLIC_ENCODING | F3_SYMBOLIC_V2_ENCODING)
    );
    let try_factor = match cuber_mode {
        CuberMode::Auto => {
            !bd.primary_factor_vars.is_empty() && (q == 2 || (q == 3 && f3_contraction_active))
        }
        CuberMode::FactorLookahead | CuberMode::FactorLookahead2Ply => {
            !bd.primary_factor_vars.is_empty()
        }
        CuberMode::MarchCu => false,
    };

    let mut cuber_sec = 0.0;
    if try_factor {
        let t_fc = thread_cpu();
        let (fc_res, label) = if cuber_mode == CuberMode::FactorLookahead2Ply {
            (
                active_bcp0.try_factor_lookahead_2ply_cubes(
                    cube_lits,
                    &bd.primary_factor_vars,
                    depth,
                ),
                "factor_lookahead_2ply",
            )
        } else {
            (
                active_bcp0.try_factor_lookahead_cubes(cube_lits, &bd.primary_factor_vars, depth),
                "factor_lookahead",
            )
        };
        cuber_sec += thread_cpu() - t_fc;
        match fc_res {
            Ok(Some(fc_cubes)) => return (fc_cubes, label, false, cuber_sec),
            Ok(None) => {}
            Err(e) => {
                errln!("[CUBER_ERR] {} rejected assumptions: {}", label, e);
            }
        }
    }

    // Lazily ensure `cnf_path` holds the uncontracted base CNF right before `march_cu`.
    // Selectors from contraction encodings must not leak into march_cu or persistent cubes.
    if encoding.is_some() || !cnf_path.exists() {
        if let Err(e) = bd.write_leaf_cnf(cnf_path, cube_lits, &[]) {
            errln!("[WRITE_ERR] march_cu base CNF {}: {}", cnf_path.display(), e);
        }
    }

    let (ok_mc, mut cubes, mc_sec) = run_march_cu(tools, cnf_path, cubes_path, depth, 15.0);
    cuber_sec += mc_sec;
    let used_fallback = !ok_mc || cubes.len() < 2;
    if used_fallback {
        let used: HashSet<i32> = cube_lits.iter().map(|x| x.abs()).collect();
        let cands: Vec<i32> = bd
            .meta
            .layout
            .fallback_cand_vars
            .iter()
            .copied()
            .filter(|v| !used.contains(v))
            .take(depth.clamp(1, 3))
            .collect();
        cubes = generate_tautology_cubes(&cands);
    }
    (cubes, "march_cu", used_fallback, cuber_sec)
}

/// Emit a direct ASCII LRAT resolution refutation when `cubes` forms a complete binary
/// decision tree of depth `1..=4` (e.g., from `factor_lookahead`, `factor_lookahead_2ply`,
/// or `generate_tautology_cubes`). The trailing DIMACS clauses corresponding to `cubes` are
/// assumed to be negated cubes occupying IDs `n_base_plus_cube_clauses + 1 ..= + cubes.len()`.
pub(crate) fn emit_tautology_split_lrat(
    n_base_plus_cube_clauses: usize,
    cubes: &[Vec<i32>],
    out_lrat: &Path,
) -> bool {
    if cubes.len() < 2 || cubes.len() > 16 {
        return false;
    }
    // Validate cubes and convert each cube `c` into its negated CNF clause `(-l for l in c)`.
    let mut nodes: Vec<(usize, Vec<i32>)> = Vec::with_capacity(cubes.len());
    for (idx, c) in cubes.iter().enumerate() {
        if c.is_empty() || c.len() > 4 {
            return false;
        }
        let mut neg_lits = Vec::with_capacity(c.len());
        let mut seen = Vec::with_capacity(c.len());
        for &lit in c {
            if lit == 0 {
                return false;
            }
            let var = lit.unsigned_abs();
            if seen.contains(&var) {
                return false;
            }
            seen.push(var);
            neg_lits.push(-lit);
        }
        nodes.push((n_base_plus_cube_clauses + 1 + idx, neg_lits));
    }

    fn build_resolution_tree(
        nodes: &[(usize, Vec<i32>)],
        prefix: &[i32],
        depth: usize,
        next_id: &mut usize,
        lines: &mut String,
    ) -> Option<usize> {
        if nodes.is_empty() || depth > 4 {
            return None;
        }
        if nodes.len() == 1 {
            return nodes[0].1.is_empty().then_some(nodes[0].0);
        }
        // Pick a pivot variable appearing in every remaining clause, with both polarities present.
        let mut pivot: Option<u32> = None;
        for &cand_lit in &nodes[0].1 {
            let v = cand_lit.unsigned_abs();
            let mut has_pos = false;
            let mut has_neg = false;
            let mut all_present = true;
            for (_, lits) in nodes {
                if lits.iter().any(|&l| l == v as i32) {
                    has_pos = true;
                } else if lits.iter().any(|&l| l == -(v as i32)) {
                    has_neg = true;
                } else {
                    all_present = false;
                    break;
                }
            }
            if all_present && has_pos && has_neg {
                pivot = Some(v);
                break;
            }
        }
        let p = pivot? as i32;
        let mut pos_nodes = Vec::with_capacity(nodes.len());
        let mut neg_nodes = Vec::with_capacity(nodes.len());
        for (cid, lits) in nodes {
            let mut rem = Vec::with_capacity(lits.len().saturating_sub(1));
            let mut is_pos = false;
            for &l in lits {
                if l == p {
                    is_pos = true;
                } else if l == -p {
                    // stripped
                } else {
                    rem.push(l);
                }
            }
            if is_pos {
                pos_nodes.push((*cid, rem));
            } else {
                neg_nodes.push((*cid, rem));
            }
        }

        let mut p_pos = Vec::with_capacity(prefix.len() + 1);
        p_pos.extend_from_slice(prefix);
        p_pos.push(p);
        let id_pos = build_resolution_tree(&pos_nodes, &p_pos, depth + 1, next_id, lines)?;

        let mut p_neg = Vec::with_capacity(prefix.len() + 1);
        p_neg.extend_from_slice(prefix);
        p_neg.push(-p);
        let id_neg = build_resolution_tree(&neg_nodes, &p_neg, depth + 1, next_id, lines)?;

        let id = *next_id;
        *next_id += 1;
        lines.push_str(&id.to_string());
        for &l in prefix {
            lines.push(' ');
            lines.push_str(&l.to_string());
        }
        lines.push_str(" 0 ");
        lines.push_str(&id_pos.to_string());
        lines.push(' ');
        lines.push_str(&id_neg.to_string());
        lines.push_str(" 0\n");
        Some(id)
    }

    let mut next_id = n_base_plus_cube_clauses + cubes.len() + 1;
    let mut lines = String::new();
    let Some(empty_id) = build_resolution_tree(&nodes, &[], 0, &mut next_id, &mut lines) else {
        return false;
    };
    if empty_id == 0 || lines.is_empty() {
        return false;
    }
    fs::write(out_lrat, lines).is_ok()
}

#[allow(clippy::too_many_arguments)]
fn execute_recube_inline(
    tools: &ToolPaths,
    cache: &BaseCnfCache,
    bd: &crate::cnf::BaseBranchData,
    cfg: &RunConfig,
    job: &SolveJob,
    encoding: Option<&str>,
    cnf_path: &Path,
    reason: &str,
    solve_cpu: f64,
    conflicts: u64,
    deadline: Instant,
    global_stop: &AtomicBool,
    max_raw_bytes: u64,
) -> CompletedEvent {
    let pid_tag = format!(
        "r{}_{}_{}",
        std::process::id(),
        job.job_id,
        job.spec.branch_tag
    );
    let cubes_path = cfg.tmp_dir.join(format!("{}.cubes", pid_tag));
    let ref_cnf_path = cfg.tmp_dir.join(format!("{}_ref.cnf", pid_tag));
    let ref_lrat_path = job.proof_stem.with_extension("lrat");

    let failed = |status: &str, cpu_sec| {
        let _ = fs::remove_file(cnf_path);
        let _ = fs::remove_file(&ref_cnf_path);
        let _ = fs::remove_file(&cubes_path);
        CompletedEvent::NonTerminal {
            job_id: job.job_id,
            spec: job.spec.clone(),
            q: job.q,
            decision: job.decision.clone(),
            features: job.features,
            status: status.into(),
            conflicts,
            cpu_sec,
            fallback_triggered: false,
            paired_base_cpu: None,
            paired_base_arm: None,
            handoff: None,
        }
    };
    let sym_arc = encoding
        .filter(|e| *e != KG3_ENCODING)
        .and_then(|enc| cache.symbolic_contraction(bd, enc).ok());
    let active_bcp0 = sym_arc.as_ref().map(|s| s.bcp0(bd)).unwrap_or(&bd.bcp0);

    let (cubes, cuber_label, used_fallback, mc_sec) = select_recube_cubes(
        tools,
        bd,
        active_bcp0,
        encoding,
        cfg.cuber_mode,
        job.q,
        &job.spec.cube_lits,
        job.decision.recube_depth,
        cnf_path,
        &cubes_path,
    );

    if !crate::recovery::valid_cubes(&cubes, bd.meta.n_vars) {
        errln!(
            "[INVALID_SPLIT] {}: keeping parent unresolved",
            job.spec.branch_tag
        );
        return failed("INVALID_SPLIT", solve_cpu + mc_sec);
    }
    let next_lvl = job.spec.rec_level + 1;
    let ref_tag = format!("{}_R{}_ref", job.spec.branch_tag, next_lvl);
    let ref_extra: Vec<Vec<i32>> = cubes
        .iter()
        .map(|c| c.iter().map(|&l| -l).collect())
        .collect();
    let (n_vars_ref, total_clauses_ref) =
        match bd.write_leaf_cnf(&ref_cnf_path, &job.spec.cube_lits, &ref_extra) {
            Ok(info) => info,
            Err(e) => {
                errln!("[WRITE_ERR] {}: {}", ref_tag, e);
                return failed("WRITE_ERR", solve_cpu + mc_sec);
            }
        };

    let ref_timeout = deadline
        .saturating_duration_since(Instant::now())
        .as_secs_f64()
        .sub_clamped(5.0)
        .clamp(30.0, 90.0);
    let ref_start = Instant::now();
    let dest_ref_zst = cfg
        .lrat_dir
        .join(&job.spec.target_id)
        .join(format!("{}.lrat.zst", ref_tag));
    let mut ref_verified: Option<VerifiedRecord> = None;
    let mut children: Vec<LeafSpec> = Vec::with_capacity(cubes.len() + 1);
    let mut ref_cpu = 0.0;
    let mut ref_conflicts = 0u64;

    // Fast path: emit a direct ASCII LRAT resolution refutation for complete binary-tree splits
    // (depth 1..=4) and verify with `lrat-check-frontier`, skipping CaDiCaL completely.
    let n_base_plus_cube_clauses = total_clauses_ref.saturating_sub(cubes.len());
    if emit_tautology_split_lrat(n_base_plus_cube_clauses, &cubes, &ref_lrat_path) {
        let ver = verify_and_compress_lrat(
            tools,
            &ref_cnf_path,
            &ref_lrat_path,
            Some(&dest_ref_zst),
            cfg.archive_lrat,
            ref_timeout,
            deadline,
            &job.cancel_flag,
            global_stop,
        );
        ref_cpu += ver.lrat_check_sec + ver.zstd_sec;
        if ver.ok {
            ref_verified = Some(VerifiedRecord {
                cnf_encoding: None,
                assume_minimal: Some(job.spec.assume_minimal),
                branch_tag: ref_tag.clone(),
                branch_id: job.spec.branch_id,
                is_refutation: true,
                rec_level: next_lvl,
                solver: "direct-tautology-lrat".to_string(),
                drat_trim_sec: 0.0,
                conflicts: 0,
                cpu_sec: (ref_cpu * 1000.0).round() / 1000.0,
                wall_sec: (ref_start.elapsed().as_secs_f64() * 1000.0).round() / 1000.0,
                raw_lrat_bytes: ver.raw_lrat_bytes,
                raw_lrat_sha256: ver.raw_lrat_sha256,
                lrat_zst_bytes: ver.lrat_zst_bytes,
                lrat_zst_sha256: ver.lrat_zst_sha256,
                lrat_zst_path: ver.lrat_zst_path,
                lrat_verified: true,
                ts: utc_now_iso(),
                arm_id: Some("direct_tautology_lrat".to_string()),
            });
        } else {
            let _ = fs::remove_file(&ref_lrat_path);
        }
    }

    if ref_verified.is_none() {
        let mut ref_raw = run_solver_monitored(
            tools,
            SolverKind::Cadical,
            &["--unsat".to_string()],
            &ref_cnf_path,
            &ref_lrat_path,
            n_vars_ref,
            ref_timeout,
            deadline,
            &job.cancel_flag,
            global_stop,
            max_raw_bytes,
        );
        ref_conflicts = ref_raw.conflicts;
        ref_cpu += ref_raw.solver_sec;

        if ref_raw.status == SolveStatus::Sat {
            if let Some(ref model_txt) = ref_raw.model_text {
                if let Ok(w_file) = verify_sat_model_rust(
                    tools,
                    &job.spec.target_id,
                    job.spec.branch_id,
                    job.spec.assume_minimal,
                    &cfg.specs_cache_dir,
                    &ref_tag,
                    &cfg.witness_dir,
                    &cfg.tmp_dir,
                    model_txt,
                    &mut ref_raw.solver_sec,
                ) {
                    job.cancel_flag.store(true, Ordering::SeqCst);
                    let _ = fs::remove_file(&ref_cnf_path);
                    let _ = fs::remove_file(&ref_lrat_path);
                    let _ = fs::remove_file(cnf_path);
                    return CompletedEvent::Sat {
                        job_id: job.job_id,
                        spec: LeafSpec {
                            branch_tag: ref_tag,
                            is_refutation: true,
                            rec_level: next_lvl,
                            ..job.spec.clone()
                        },
                        q: job.q,
                        decision: job.decision.clone(),
                        features: job.features,
                        conflicts: conflicts + ref_raw.conflicts,
                        cpu_sec: solve_cpu + mc_sec + ref_raw.solver_sec,
                        wall_sec: solve_cpu + mc_sec + ref_raw.wall_sec,
                        witness_file: w_file,
                        paired_base_cpu: None,
                        paired_base_arm: None,
                        handoff: None,
                    };
                }
            }
        }

        if ref_raw.status == SolveStatus::Unsat {
            let ver = verify_and_compress_lrat(
                tools,
                &ref_cnf_path,
                &ref_lrat_path,
                Some(&dest_ref_zst),
                cfg.archive_lrat,
                ref_timeout,
                deadline,
                &job.cancel_flag,
                global_stop,
            );
            ref_cpu += ver.lrat_check_sec + ver.zstd_sec;
            if ver.ok {
                ref_verified = Some(VerifiedRecord {
                    cnf_encoding: None,
                    assume_minimal: Some(job.spec.assume_minimal),
                    branch_tag: ref_tag.clone(),
                    branch_id: job.spec.branch_id,
                    is_refutation: true,
                    rec_level: next_lvl,
                    solver: "cadical-3.1.0-unsat".to_string(),
                    drat_trim_sec: 0.0,
                    conflicts: ref_raw.conflicts,
                    cpu_sec: (ref_cpu * 1000.0).round() / 1000.0,
                    wall_sec: (ref_start.elapsed().as_secs_f64() * 1000.0).round() / 1000.0,
                    raw_lrat_bytes: ver.raw_lrat_bytes,
                    raw_lrat_sha256: ver.raw_lrat_sha256,
                    lrat_zst_bytes: ver.lrat_zst_bytes,
                    lrat_zst_sha256: ver.lrat_zst_sha256,
                    lrat_zst_path: ver.lrat_zst_path,
                    lrat_verified: true,
                    ts: utc_now_iso(),
                    arm_id: Some("cadical_unsat".to_string()),
                });
            }
        }
    }

    if ref_verified.is_none() {
        children.push(LeafSpec {
            target_id: job.spec.target_id.clone(),
            branch_id: job.spec.branch_id,
            branch_tag: ref_tag.clone(),
            a_orbit_idx: job.spec.a_orbit_idx,
            b_orbit_idx: job.spec.b_orbit_idx,
            assume_minimal: job.spec.assume_minimal,
            is_refutation: true,
            refute_cubes: cubes.clone(),
            rec_level: next_lvl,
            cube_lits: job.spec.cube_lits.clone(),
        });
    }

    let mut child_tags = Vec::with_capacity(cubes.len());
    for (ci, cl) in cubes.iter().enumerate() {
        let ctag = format!("{}_R{}_c{:03}", job.spec.branch_tag, next_lvl, ci);
        child_tags.push(ctag.clone());
        let mut comb = job.spec.cube_lits.clone();
        comb.extend_from_slice(cl);
        children.push(LeafSpec {
            target_id: job.spec.target_id.clone(),
            branch_id: job.spec.branch_id,
            branch_tag: ctag,
            a_orbit_idx: job.spec.a_orbit_idx,
            b_orbit_idx: job.spec.b_orbit_idx,
            assume_minimal: job.spec.assume_minimal,
            is_refutation: false,
            refute_cubes: Vec::new(),
            rec_level: next_lvl,
            cube_lits: comb,
        });
    }

    let _ = fs::remove_file(&ref_cnf_path);
    let _ = fs::remove_file(&ref_lrat_path);
    let _ = fs::remove_file(&cubes_path);
    let _ = fs::remove_file(cnf_path);

    CompletedEvent::Recubed {
        job_id: job.job_id,
        spec: job.spec.clone(),
        q: job.q,
        decision: job.decision.clone(),
        features: job.features,
        reason: reason.to_string(),
        cuber_used: cuber_label.to_string(),
        used_fallback_cubes: used_fallback,
        cubes,
        ref_tag,
        ref_verified,
        child_tags,
        children,
        conflicts: conflicts + ref_conflicts,
        solve_cpu_sec: solve_cpu,
        total_cpu_sec: solve_cpu + mc_sec + ref_cpu,
        handoff: None,
    }
}

trait SubClamped {
    fn sub_clamped(self, rhs: f64) -> f64;
}
impl SubClamped for f64 {
    fn sub_clamped(self, rhs: f64) -> f64 {
        (self - rhs).max(0.0)
    }
}

// Both solvers take integer seconds. Use the remaining wall budget even
// when the specialist was descheduled or consumed its entire allocation.
fn handoff_budget(timeout: f64, elapsed_wall: f64) -> Option<f64> {
    let remaining = (timeout - elapsed_wall).floor();
    (remaining.is_finite() && remaining >= 1.).then_some(remaining)
}

#[test]
fn specialist_handoff_respects_the_original_wall_budget() {
    assert_eq!(handoff_budget(1., 1.01), None);
    assert_eq!(handoff_budget(1.5, 1.), None);
    assert_eq!(handoff_budget(31., 25.04), Some(5.));
    assert_eq!(handoff_budget(460., 25.2), Some(434.));
    assert_eq!(handoff_budget(690., 25.), Some(665.));
    assert_eq!(handoff_budget(920., 15.), Some(905.));
}

#[allow(clippy::too_many_arguments)]
fn solve_worker_loop(
    rx_solve: Receiver<SolveJob>,
    tx_verify: Sender<VerifyJob>,
    tx_done: Sender<CompletedEvent>,
    tools: ToolPaths,
    cache: Arc<BaseCnfCache>,
    templates: Option<Arc<Kg3Templates>>,
    cfg: Arc<RunConfig>,
    cpu_pool: Arc<CpuTokenPool>,
    deadline: Instant,
    global_stop: Arc<AtomicBool>,
) {
    while let Ok(mut job) = rx_solve.recv() {
        let t0 = Instant::now();
        if job.cancel_flag.load(Ordering::Relaxed) {
            let _ = tx_done.send(CompletedEvent::NonTerminal {
                job_id: job.job_id,
                spec: job.spec,
                q: job.q,
                decision: job.decision,
                features: job.features,
                status: "CANCELLED_SAT".to_string(),
                conflicts: 0,
                cpu_sec: 0.0,
                fallback_triggered: false,
                paired_base_cpu: job.paired_base_cpu,
                paired_base_arm: job.paired_base_arm,
                handoff: None,
            });
            continue;
        }

        // Acquire shared CPU token before spawning any CPU-bound subprocess (zero oversubscription!)
        let _cpu_guard = cpu_pool.acquire_solve();
        let max_raw_bytes = job.max_raw_bytes;
        let proof_boost = job.proof_boost.take();
        if cfg.adaptive_raw_lrat_max_gb.is_some() && !job.decision.is_explore {
            outln!(
                "[PROOF_CAP] {} bytes={}",
                job.spec.branch_tag,
                max_raw_bytes
            );
        }

        if global_stop.load(Ordering::Relaxed) || Instant::now() >= deadline {
            let _ = tx_done.send(CompletedEvent::NonTerminal {
                job_id: job.job_id,
                spec: job.spec,
                q: job.q,
                decision: job.decision,
                features: job.features,
                status: "BUDGET_STOP".to_string(),
                conflicts: 0,
                cpu_sec: 0.0,
                fallback_triggered: false,
                paired_base_cpu: job.paired_base_cpu,
                paired_base_arm: job.paired_base_arm,
                handoff: None,
            });
            continue;
        }

        let bd = match cache.get(
            &job.spec.target_id,
            job.spec.branch_id,
            job.spec.assume_minimal,
        ) {
            Ok(b) => b,
            Err(e) => {
                errln!("[SOLVE_ERR] {}: {}", job.spec.branch_tag, e);
                let _ = tx_done.send(CompletedEvent::NonTerminal {
                    job_id: job.job_id,
                    spec: job.spec,
                    q: job.q,
                    decision: job.decision,
                    features: job.features,
                    status: "CACHE_ERR".to_string(),
                    conflicts: 0,
                    cpu_sec: 0.0,
                    fallback_triggered: true,
                    paired_base_cpu: job.paired_base_cpu,
                    paired_base_arm: job.paired_base_arm,
                    handoff: None,
                });
                continue;
            }
        };

        let stem = format!(
            "j{}_{}_{}",
            job.job_id,
            if job.decision.is_explore {
                "exp"
            } else {
                "run"
            },
            job.spec.branch_tag
        );
        let cnf_path = cfg.tmp_dir.join(format!("{}.cnf", stem));
        let proof_ext = match job.decision.solver {
            SolverKind::Kissat => "drat",
            SolverKind::Cadical | SolverKind::Nodus => "lrat",
        };
        let mut proof_path = job.proof_stem.with_extension(proof_ext);
        let lrat_path = job.proof_stem.with_extension("lrat");

        let encoding = leaf_encoding_with_stab(
            &job.spec,
            job.q,
            cfg.kg3_tight,
            cfg.contraction_mode,
            cfg.stabilizer_c0,
        );
        if job.decision.early_recube && !job.decision.is_explore && !job.spec.is_refutation {
            let ev = execute_recube_inline(
                &tools,
                &cache,
                &bd,
                &cfg,
                &job,
                encoding.as_deref(),
                &cnf_path,
                "EARLY_RECUBE",
                0.0,
                0,
                deadline,
                &global_stop,
                max_raw_bytes,
            );
            let _ = tx_done.send(ev);
            continue;
        }

        let write_start = thread_cpu();
        let written = cache.write_job(
            &bd,
            &job.spec,
            encoding.as_deref(),
            templates.as_deref(),
            &cnf_path,
        );
        let (n_vars, _) = match written {
            Ok(x) => x,
            Err(e) => {
                errln!(
                    "[WRITE_ERR] {} {}: {}",
                    job.spec.branch_tag,
                    cnf_path.display(),
                    e
                );
                let _ = fs::remove_file(&cnf_path);
                let _ = tx_done.send(CompletedEvent::NonTerminal {
                    job_id: job.job_id,
                    spec: job.spec,
                    q: job.q,
                    decision: job.decision,
                    features: job.features,
                    status: "WRITE_ERR".to_string(),
                    conflicts: 0,
                    cpu_sec: thread_cpu() - write_start,
                    fallback_triggered: true,
                    paired_base_cpu: job.paired_base_cpu,
                    paired_base_arm: job.paired_base_arm,
                    handoff: None,
                });
                continue;
            }
        };
        let write_cpu = thread_cpu() - write_start;

        let first_timeout = job
            .decision
            .specialist_cap_sec
            .unwrap_or(job.decision.timeout_sec);
        let mut raw = run_solver_monitored(
            &tools,
            job.decision.solver,
            &job.decision.extra_solver_flags,
            &cnf_path,
            &proof_path,
            n_vars,
            first_timeout,
            deadline,
            &job.cancel_flag,
            &global_stop,
            max_raw_bytes,
        );

        // Fast specialist escape hatch (e.g. F2 cadical_unsat hitting 15-25s cap):
        // Do NOT recube and do NOT mark as proof-soundness fallback — hand off immediately
        // to the best active Kissat arm for the remaining timeout budget.
        let mut handoff_info: Option<SpecialistHandoff> = None;
        if !job.decision.is_explore
            && job.decision.specialist_cap_sec.is_some()
            && raw.status == SolveStatus::Timeout
            && !job.cancel_flag.load(Ordering::Relaxed)
            && !global_stop.load(Ordering::Relaxed)
        {
            if let (Some(handoff_arm), Some(rem_timeout)) = (
                job.decision.handoff_arm.take(),
                handoff_budget(job.decision.timeout_sec, raw.wall_sec),
            ) {
                let _ = fs::remove_file(&proof_path);
                let orig_arm = job.decision.arm_id.clone();
                let spec_cpu = raw.solver_sec;
                let spec_conf = raw.conflicts;
                outln!(
                    "[SPECIALIST_HANDOFF] {}:{} {} -> {} cap={:.1}s pred_cpu={:.2}s rem_timeout={:.0}s",
                    job.spec.target_id,
                    job.spec.branch_tag,
                    orig_arm,
                    handoff_arm.arm_id,
                    first_timeout,
                    job.decision.expected_cpu_sec,
                    rem_timeout,
                );
                handoff_info = Some(SpecialistHandoff {
                    orig_arm_id: orig_arm,
                    cap_sec: first_timeout,
                    specialist_cpu_sec: spec_cpu,
                    specialist_conflicts: spec_conf,
                });
                job.decision.arm_id = handoff_arm.arm_id;
                job.decision.solver = handoff_arm.solver;
                job.decision.extra_solver_flags = handoff_arm.extra_flags;
                job.decision.specialist_cap_sec = None;
                let next_ext = match job.decision.solver {
                    SolverKind::Kissat => "drat",
                    SolverKind::Cadical | SolverKind::Nodus => "lrat",
                };
                proof_path = job.proof_stem.with_extension(next_ext);
                raw = run_solver_monitored(
                    &tools,
                    job.decision.solver,
                    &job.decision.extra_solver_flags,
                    &cnf_path,
                    &proof_path,
                    n_vars,
                    rem_timeout,
                    deadline,
                    &job.cancel_flag,
                    &global_stop,
                    max_raw_bytes,
                );
            }
        }

        raw.solver_sec += write_cpu;
        match raw.status {
            SolveStatus::Sat => {
                let _ = fs::remove_file(&proof_path);
                let _ = fs::remove_file(&cnf_path);
                if job.decision.is_explore {
                    let _ = tx_done.send(CompletedEvent::NonTerminal {
                        job_id: job.job_id,
                        spec: job.spec,
                        q: job.q,
                        decision: job.decision,
                        features: job.features,
                        status: "SAT".to_string(),
                        conflicts: raw.conflicts,
                        cpu_sec: raw.solver_sec,
                        fallback_triggered: false,
                        paired_base_cpu: job.paired_base_cpu,
                        paired_base_arm: job.paired_base_arm,
                        handoff: handoff_info,
                    });
                    continue;
                }
                let model_txt = raw.model_text.unwrap_or_default();
                match verify_sat_model_rust(
                    &tools,
                    &job.spec.target_id,
                    job.spec.branch_id,
                    job.spec.assume_minimal,
                    &cfg.specs_cache_dir,
                    &job.spec.branch_tag,
                    &cfg.witness_dir,
                    &cfg.tmp_dir,
                    &model_txt,
                    &mut raw.solver_sec,
                ) {
                    Ok(w_file) => {
                        job.cancel_flag.store(true, Ordering::SeqCst);
                        let _ = tx_done.send(CompletedEvent::Sat {
                            job_id: job.job_id,
                            spec: job.spec,
                            q: job.q,
                            decision: job.decision,
                            features: job.features,
                            conflicts: raw.conflicts,
                            cpu_sec: raw.solver_sec,
                            wall_sec: t0.elapsed().as_secs_f64(),
                            witness_file: w_file,
                            paired_base_cpu: job.paired_base_cpu,
                            paired_base_arm: job.paired_base_arm,
                            handoff: handoff_info,
                        });
                    }
                    Err(e) => {
                        errln!("[FATAL_SAT_VERIFY] {}: {}", job.spec.branch_tag, e);
                        let _ = tx_done.send(CompletedEvent::NonTerminal {
                            job_id: job.job_id,
                            spec: job.spec,
                            q: job.q,
                            decision: job.decision,
                            features: job.features,
                            status: "SAT_VERIFY_ERR".to_string(),
                            conflicts: raw.conflicts,
                            cpu_sec: raw.solver_sec,
                            fallback_triggered: true,
                            paired_base_cpu: job.paired_base_cpu,
                            paired_base_arm: job.paired_base_arm,
                            handoff: handoff_info,
                        });
                    }
                }
            }

            SolveStatus::Unsat => {
                if job.decision.is_explore {
                    // Explore jobs verify inline under their already-held CPU token
                    let mut dt_sec = 0.0;
                    let mut dt_status = "OK".to_string();
                    if job.decision.solver == SolverKind::Kissat {
                        let (st, s, _) = run_drat_trim(
                            &tools,
                            &cnf_path,
                            &proof_path,
                            &lrat_path,
                            (job.decision.timeout_sec * 2.0).max(60.0),
                            deadline,
                            &job.cancel_flag,
                            &global_stop,
                            max_raw_bytes,
                        );
                        dt_sec = s;
                        dt_status = st;
                    }
                    if dt_status == "BUDGET_STOP" || dt_status == "CANCELLED_SAT" {
                        let _ = fs::remove_file(&cnf_path);
                        let _ = fs::remove_file(&proof_path);
                        let _ = fs::remove_file(&lrat_path);
                        let _ = tx_done.send(CompletedEvent::NonTerminal {
                            job_id: job.job_id,
                            spec: job.spec,
                            q: job.q,
                            decision: job.decision,
                            features: job.features,
                            status: dt_status,
                            conflicts: raw.conflicts,
                            cpu_sec: raw.solver_sec + dt_sec,
                            fallback_triggered: false,
                            paired_base_cpu: job.paired_base_cpu,
                            paired_base_arm: job.paired_base_arm,
                            handoff: None,
                        });
                        continue;
                    }
                    let mut lc_sec = 0.0;
                    let mut verified = false;
                    let mut ver_status = "EXPLORE_VERIFY_FAIL".to_string();
                    let mut raw_bytes = 0u64;
                    let mut raw_sha = String::new();
                    if dt_status == "OK" {
                        let ver = verify_and_compress_lrat_opts(
                            &tools,
                            &cnf_path,
                            &lrat_path,
                            None,
                            false,
                            120.0,
                            deadline,
                            &job.cancel_flag,
                            &global_stop,
                            false,
                        );
                        lc_sec = ver.lrat_check_sec + ver.zstd_sec;
                        verified = ver.ok;
                        ver_status = ver.status;
                        raw_bytes = ver.raw_lrat_bytes;
                        raw_sha = ver.raw_lrat_sha256;
                    }
                    let _ = fs::remove_file(&cnf_path);
                    let _ = fs::remove_file(&proof_path);
                    let _ = fs::remove_file(&lrat_path);

                    if verified {
                        let _ = tx_done.send(CompletedEvent::Unsat {
                            job_id: job.job_id,
                            spec: job.spec,
                            q: job.q,
                            solver_label: solver_label_for(&job.decision, false),
                            decision: job.decision,
                            features: job.features,
                            conflicts: raw.conflicts,
                            solve_cpu_sec: raw.solver_sec,
                            drat_trim_sec: dt_sec,
                            lrat_check_sec: lc_sec,
                            zstd_sec: 0.0,
                            wall_sec: t0.elapsed().as_secs_f64(),
                            raw_lrat_bytes: raw_bytes,
                            raw_lrat_sha256: raw_sha,
                            lrat_zst_bytes: 0,
                            lrat_zst_sha256: String::new(),
                            lrat_zst_path: String::new(),
                            fallback_triggered: false,
                            paired_base_cpu: job.paired_base_cpu,
                            paired_base_arm: job.paired_base_arm,
                            handoff: None,
                        });
                    } else {
                        let is_benign =
                            ver_status == "BUDGET_STOP" || ver_status == "CANCELLED_SAT";
                        let _ = tx_done.send(CompletedEvent::NonTerminal {
                            job_id: job.job_id,
                            spec: job.spec,
                            q: job.q,
                            decision: job.decision,
                            features: job.features,
                            status: if is_benign {
                                ver_status
                            } else {
                                "EXPLORE_VERIFY_FAIL".to_string()
                            },
                            conflicts: raw.conflicts,
                            cpu_sec: raw.solver_sec + dt_sec + lc_sec,
                            fallback_triggered: !is_benign,
                            paired_base_cpu: job.paired_base_cpu,
                            paired_base_arm: job.paired_base_arm,
                            handoff: None,
                        });
                    }
                } else {
                    // Release CPU token BEFORE blocking on bounded verify channel so verify_pool
                    // immediately inherits the freed slot with zero deadlock risk!
                    drop(_cpu_guard);
                    let dest_zst = cfg
                        .lrat_dir
                        .join(&job.spec.target_id)
                        .join(format!("{}.lrat.zst", job.spec.branch_tag));
                    let vj = VerifyJob {
                        job_id: job.job_id,
                        spec: job.spec,
                        q: job.q,
                        decision: job.decision,
                        features: job.features,
                        cnf_path,
                        proof_path,
                        lrat_path,
                        dest_zst_path: dest_zst,
                        archive_lrat: job.archive_lrat,
                        max_raw_bytes,
                        _proof_boost: proof_boost,
                        n_vars,
                        solve_cpu_sec: raw.solver_sec,
                        solve_wall_sec: raw.wall_sec,
                        conflicts: raw.conflicts,
                        cancel_flag: job.cancel_flag,
                        t0,
                        handoff: handoff_info,
                    };
                    if tx_verify.send(vj).is_err() {
                        break;
                    }
                }
            }

            SolveStatus::BudgetStop | SolveStatus::CancelledSat => {
                let _ = fs::remove_file(&proof_path);
                let _ = fs::remove_file(&cnf_path);
                let st = if raw.status == SolveStatus::BudgetStop {
                    "BUDGET_STOP"
                } else {
                    "CANCELLED_SAT"
                };
                let _ = tx_done.send(CompletedEvent::NonTerminal {
                    job_id: job.job_id,
                    spec: job.spec,
                    q: job.q,
                    decision: job.decision,
                    features: job.features,
                    status: st.to_string(),
                    conflicts: raw.conflicts,
                    cpu_sec: raw.solver_sec,
                    fallback_triggered: false,
                    paired_base_cpu: job.paired_base_cpu,
                    paired_base_arm: job.paired_base_arm,
                    handoff: handoff_info,
                });
            }

            SolveStatus::Timeout | SolveStatus::ProofSizeCap => {
                let _ = fs::remove_file(&proof_path);
                let reason = if raw.status == SolveStatus::ProofSizeCap {
                    "LRAT_SIZE_CAP"
                } else {
                    "TIMEOUT"
                };
                let near_deadline =
                    deadline.saturating_duration_since(Instant::now()) <= Duration::from_secs(30);
                let can_recube = !job.decision.is_explore
                    && !job.spec.is_refutation
                    && job.spec.rec_level < cfg.max_rec_level
                    && !near_deadline
                    && !job.cancel_flag.load(Ordering::Relaxed)
                    && !global_stop.load(Ordering::Relaxed);

                if can_recube {
                    let mut ev = execute_recube_inline(
                        &tools,
                        &cache,
                        &bd,
                        &cfg,
                        &job,
                        encoding.as_deref(),
                        &cnf_path,
                        reason,
                        raw.solver_sec,
                        raw.conflicts,
                        deadline,
                        &global_stop,
                        max_raw_bytes,
                    );
                    match &mut ev {
                        CompletedEvent::Recubed { handoff, .. }
                        | CompletedEvent::NonTerminal { handoff, .. }
                        | CompletedEvent::Sat { handoff, .. } => *handoff = handoff_info,
                        CompletedEvent::Unsat { .. } => unreachable!(),
                    }
                    let _ = tx_done.send(ev);
                } else {
                    let _ = fs::remove_file(&cnf_path);
                    let is_exp = job.decision.is_explore;
                    let term_status = if is_exp {
                        reason.to_string()
                    } else if near_deadline || global_stop.load(Ordering::Relaxed) {
                        "BUDGET_STOP".to_string()
                    } else {
                        "HARD_TIMEOUT".to_string()
                    };
                    let _ = tx_done.send(CompletedEvent::NonTerminal {
                        job_id: job.job_id,
                        spec: job.spec,
                        q: job.q,
                        decision: job.decision,
                        features: job.features,
                        status: term_status,
                        conflicts: raw.conflicts,
                        cpu_sec: raw.solver_sec,
                        fallback_triggered: false,
                        paired_base_cpu: job.paired_base_cpu,
                        paired_base_arm: job.paired_base_arm,
                        handoff: handoff_info,
                    });
                }
            }

            SolveStatus::Error(rc) => {
                let _ = fs::remove_file(&proof_path);
                let _ = fs::remove_file(&cnf_path);
                let _ = tx_done.send(CompletedEvent::NonTerminal {
                    job_id: job.job_id,
                    spec: job.spec,
                    q: job.q,
                    decision: job.decision,
                    features: job.features,
                    status: format!("ERROR_{}", rc),
                    conflicts: raw.conflicts,
                    cpu_sec: raw.solver_sec,
                    fallback_triggered: true,
                    paired_base_cpu: job.paired_base_cpu,
                    paired_base_arm: job.paired_base_arm,
                    handoff: handoff_info,
                });
            }
        }
    }
}

/// A verification step that fails while the run is stopping (Ctrl-C / SIGTERM, or the wall
/// budget has already passed) was cut short by the shutdown, not refuted by a checker: the
/// leaf is re-queued (`BUDGET_STOP`) instead of becoming a fallback / hard timeout. Nothing is
/// accepted on this path, so it never affects soundness; a genuine failure before shutdown
/// still takes the fallback path.
pub(crate) fn shutdown_stop_label(status: &str, stopping: bool) -> Option<String> {
    match status {
        "BUDGET_STOP" | "CANCELLED_SAT" => Some(status.to_string()),
        "OK" => None,
        _ if stopping => Some("BUDGET_STOP".to_string()),
        _ => None,
    }
}

#[allow(clippy::too_many_arguments)]
fn verify_worker_loop(
    rx_verify: Receiver<VerifyJob>,
    tx_done: Sender<CompletedEvent>,
    tools: ToolPaths,
    cfg: Arc<RunConfig>,
    cpu_pool: Arc<CpuTokenPool>,
    deadline: Instant,
    global_stop: Arc<AtomicBool>,
) {
    let stopping = || global_stop.load(Ordering::Relaxed) || Instant::now() >= deadline;

    while let Ok(vj) = rx_verify.recv() {
        let max_raw_bytes = vj.max_raw_bytes;
        // Priority acquisition from shared CPU token pool (capped at max_verify_concurrent)
        let _cpu_guard = cpu_pool.acquire_verify();

        let mut solve_cpu = vj.solve_cpu_sec;
        let mut conflicts = vj.conflicts;
        let mut dt_sec = 0.0;
        let mut check_cpu = 0.0;
        let mut archive_cpu = 0.0;
        let mut need_fallback = false;
        let mut stop_label: Option<String> = None;

        if vj.decision.solver == SolverKind::Kissat {
            let (dt_st, s, detail) = run_drat_trim(
                &tools,
                &vj.cnf_path,
                &vj.proof_path,
                &vj.lrat_path,
                cfg.drat_trim_timeout,
                deadline,
                &vj.cancel_flag,
                &global_stop,
                max_raw_bytes,
            );
            dt_sec = s;
            if let Some(sl) = shutdown_stop_label(&dt_st, stopping()) {
                stop_label = Some(sl);
            } else if dt_st != "OK" {
                errln!(
                    "[VERIFY_ERR] {} {} cpu={:.2}s detail={:?}",
                    vj.spec.branch_tag,
                    dt_st,
                    s,
                    detail
                );
                need_fallback = true;
            }
        }

        if let Some(sl) = stop_label {
            let _ = fs::remove_file(&vj.cnf_path);
            let _ = fs::remove_file(&vj.proof_path);
            let _ = fs::remove_file(&vj.lrat_path);
            let _ = tx_done.send(CompletedEvent::NonTerminal {
                job_id: vj.job_id,
                spec: vj.spec,
                q: vj.q,
                decision: vj.decision,
                features: vj.features,
                status: sl,
                conflicts,
                cpu_sec: solve_cpu + dt_sec + check_cpu + archive_cpu,
                fallback_triggered: false,
                paired_base_cpu: None,
                paired_base_arm: None,
                handoff: vj.handoff,
            });
            continue;
        }

        let mut ver_opt = None;
        let mut benign_stop: Option<String> = None;
        if !need_fallback {
            let ver = verify_and_compress_lrat(
                &tools,
                &vj.cnf_path,
                &vj.lrat_path,
                Some(&vj.dest_zst_path),
                vj.archive_lrat,
                cfg.drat_trim_timeout.max(120.0),
                deadline,
                &vj.cancel_flag,
                &global_stop,
            );
            let _ = fs::remove_file(&vj.lrat_path);
            check_cpu += ver.lrat_check_sec;
            archive_cpu += ver.zstd_sec;
            if ver.ok {
                ver_opt = Some(ver);
            } else if let Some(bs) = shutdown_stop_label(&ver.status, stopping()) {
                // Budget/SAT stop during lrat-check: re-enqueue, NOT a fallback!
                benign_stop = Some(bs);
            } else {
                errln!(
                    "[VERIFY_ERR] {} {} detail={:?}",
                    vj.spec.branch_tag,
                    ver.status,
                    ver.detail
                );
                need_fallback = vj.decision.solver == SolverKind::Kissat
                    && ver.status != "PROOF_STORAGE_FAILED";
            }
        }
        // Never start a fallback re-solve once the run is stopping.
        if benign_stop.is_none() && need_fallback && stopping() {
            benign_stop = Some("BUDGET_STOP".to_string());
        }

        if let Some(bs) = benign_stop {
            let _ = fs::remove_file(&vj.cnf_path);
            let _ = fs::remove_file(&vj.proof_path);
            let _ = fs::remove_file(&vj.lrat_path);
            let _ = tx_done.send(CompletedEvent::NonTerminal {
                job_id: vj.job_id,
                spec: vj.spec,
                q: vj.q,
                decision: vj.decision,
                features: vj.features,
                status: bs,
                conflicts,
                cpu_sec: solve_cpu + dt_sec + check_cpu + archive_cpu,
                fallback_triggered: false,
                paired_base_cpu: None,
                paired_base_arm: None,
                handoff: vj.handoff,
            });
            continue;
        }

        let mut fell_back = false;
        if need_fallback && vj.decision.solver == SolverKind::Kissat {
            fell_back = true;
            let _ = fs::remove_file(&vj.proof_path);
            let _ = fs::remove_file(&vj.lrat_path);
            let fb_raw = run_solver_monitored(
                &tools,
                SolverKind::Cadical,
                &["--unsat".to_string()],
                &vj.cnf_path,
                &vj.lrat_path,
                vj.n_vars,
                vj.decision.timeout_sec,
                deadline,
                &vj.cancel_flag,
                &global_stop,
                max_raw_bytes,
            );
            solve_cpu += fb_raw.solver_sec;
            conflicts += fb_raw.conflicts;
            if fb_raw.status == SolveStatus::Unsat {
                let ver = verify_and_compress_lrat(
                    &tools,
                    &vj.cnf_path,
                    &vj.lrat_path,
                    Some(&vj.dest_zst_path),
                    vj.archive_lrat,
                    cfg.drat_trim_timeout.max(120.0),
                    deadline,
                    &vj.cancel_flag,
                    &global_stop,
                );
                let _ = fs::remove_file(&vj.lrat_path);
                check_cpu += ver.lrat_check_sec;
                archive_cpu += ver.zstd_sec;
                if ver.ok {
                    ver_opt = Some(ver);
                } else {
                    errln!(
                        "[VERIFY_ERR] {} fallback={} detail={:?}",
                        vj.spec.branch_tag,
                        ver.status,
                        ver.detail
                    );
                }
            } else if fb_raw.status == SolveStatus::Sat {
                errln!(
                    "[VERIFY_ERR_SAT_FALLBACK] {} Kissat returned UNSAT but CaDiCaL fallback returned SAT (model_present={})",
                    vj.spec.branch_tag,
                    fb_raw.model_text.is_some()
                );
                if let Some(ref model_txt) = fb_raw.model_text {
                    let mut verify_cpu = 0.0;
                    match verify_sat_model_rust(
                        &tools,
                        &vj.spec.target_id,
                        vj.spec.branch_id,
                        vj.spec.assume_minimal,
                        &cfg.specs_cache_dir,
                        &vj.spec.branch_tag,
                        &cfg.witness_dir,
                        &cfg.tmp_dir,
                        model_txt,
                        &mut verify_cpu,
                    ) {
                        Ok(w_file) => {
                            vj.cancel_flag.store(true, Ordering::SeqCst);
                            let _ = fs::remove_file(&vj.cnf_path);
                            let _ = fs::remove_file(&vj.proof_path);
                            let _ = fs::remove_file(&vj.lrat_path);
                            let _ = tx_done.send(CompletedEvent::Sat {
                                job_id: vj.job_id,
                                spec: vj.spec,
                                q: vj.q,
                                decision: vj.decision,
                                features: vj.features,
                                conflicts,
                                cpu_sec: solve_cpu + dt_sec + check_cpu + archive_cpu + verify_cpu,
                                wall_sec: vj.t0.elapsed().as_secs_f64().max(vj.solve_wall_sec),
                                witness_file: w_file,
                                paired_base_cpu: None,
                                paired_base_arm: None,
                                handoff: vj.handoff,
                            });
                            continue;
                        }
                        Err(e) => {
                            errln!(
                                "[VERIFY_ERR_SAT_FALLBACK] {} witness verification failed: {}",
                                vj.spec.branch_tag,
                                e
                            );
                        }
                    }
                }
            } else {
                errln!(
                    "[VERIFY_ERR] {} fallback={:?}",
                    vj.spec.branch_tag,
                    fb_raw.status
                );
            }
        }

        let _ = fs::remove_file(&vj.cnf_path);
        let _ = fs::remove_file(&vj.proof_path);
        let _ = fs::remove_file(&vj.lrat_path);

        if let Some(ver) = ver_opt {
            let _ = tx_done.send(CompletedEvent::Unsat {
                job_id: vj.job_id,
                spec: vj.spec,
                q: vj.q,
                solver_label: solver_label_for(&vj.decision, fell_back),
                decision: vj.decision,
                features: vj.features,
                conflicts,
                solve_cpu_sec: solve_cpu,
                drat_trim_sec: dt_sec,
                lrat_check_sec: check_cpu,
                zstd_sec: archive_cpu,
                wall_sec: vj.t0.elapsed().as_secs_f64().max(vj.solve_wall_sec),
                raw_lrat_bytes: ver.raw_lrat_bytes,
                raw_lrat_sha256: ver.raw_lrat_sha256,
                lrat_zst_bytes: ver.lrat_zst_bytes,
                lrat_zst_sha256: ver.lrat_zst_sha256,
                lrat_zst_path: ver.lrat_zst_path,
                fallback_triggered: fell_back,
                paired_base_cpu: None,
                paired_base_arm: None,
                handoff: vj.handoff,
            });
        } else {
            // A fallback cut short by the shutdown re-queues the leaf as well.
            let stopped = stopping();
            let _ = tx_done.send(CompletedEvent::NonTerminal {
                job_id: vj.job_id,
                spec: vj.spec,
                q: vj.q,
                decision: vj.decision,
                features: vj.features,
                status: if stopped {
                    "BUDGET_STOP"
                } else {
                    "VERIFY_FAILED"
                }
                .to_string(),
                conflicts,
                cpu_sec: solve_cpu + dt_sec + check_cpu + archive_cpu,
                fallback_triggered: !stopped,
                paired_base_cpu: None,
                paired_base_arm: None,
                handoff: vj.handoff,
            });
        }
    }
}

fn init_target_native(
    cache: &BaseCnfCache,
    tid: &str,
    run_dir: &Path,
    contraction_mode: ContractionMode,
    stabilizer_c0: bool,
) -> Result<TargetState, String> {
    let ctx = cache.target_context(tid)?;
    let n_branches = ctx.branch_specs.len();
    let am = ctx.default_assume_minimal;
    let all_bids: Vec<usize> = (0..n_branches).collect();
    cache.preload_target_branches(tid, &all_bids, am)?;

    let mut aut_meta = ctx.aut_meta.clone();
    if let Some(obj) = aut_meta.as_object_mut() {
        obj.insert("stabilizer_c0".to_string(), serde_json::json!(stabilizer_c0));
        if stabilizer_c0 {
            obj.insert(
                "stabilizer_tag".to_string(),
                serde_json::json!(crate::stabilizer::STAB_H_V2_TAG),
            );
        }
    }

    let mut pending: Vec<LeafSpec> = Vec::new();
    let tree_log = run_dir.join(format!("recube_trees_{tid}.jsonl"));

    // H1: Under stabilizer_c0=true, never silently adopt a pre-existing split journal that
    // could have been generated before root-frozen stab-h-v2 was bound.
    if stabilizer_c0 && tree_log.exists() {
        let existing = fs::read_to_string(&tree_log).map_err(|e| e.to_string())?;
        if !existing.trim().is_empty() {
            return Err(format!(
                "Refusing to initialize stabilizer_c0=true target '{tid}' over pre-existing non-empty split journal {}",
                tree_log.display()
            ));
        }
    }

    if n_branches < 16 {
        // Load any pre-existing durable L0 rows on crash recovery before first checkpoint.
        let mut initial: HashMap<String, RecubeTreeEdge> = HashMap::new();
        if tree_log.exists() {
            let text = fs::read_to_string(&tree_log).map_err(|e| e.to_string())?;
            if !text.is_empty() && !text.ends_with('\n') {
                return Err(format!("Incomplete initial split journal {}", tree_log.display()));
            }
            for line in text.lines().filter(|l| !l.trim().is_empty()) {
                let row: RecubeTreeEdge = serde_json::from_str(line).map_err(|e| e.to_string())?;
                if !crate::recovery::valid_shape(&row)
                    || row.branch_id >= n_branches
                    || row.rec_level != 0
                {
                    return Err(format!(
                        "Invalid initial split edge '{}' in {}",
                        row.parent_tag,
                        tree_log.display()
                    ));
                }
                if initial.insert(row.parent_tag.clone(), row).is_some() {
                    return Err(format!("Duplicate parent in {}", tree_log.display()));
                }
            }
        }
        for (bid, sp) in ctx.branch_specs.iter().enumerate() {
            let root_tag = format!("{tid}_b{bid:03}");
            let root_spec = LeafSpec {
                target_id: tid.to_string(),
                branch_id: bid,
                branch_tag: root_tag.clone(),
                a_orbit_idx: sp.a_orbit_idx,
                b_orbit_idx: sp.b_orbit_idx,
                assume_minimal: am,
                is_refutation: false,
                refute_cubes: Vec::new(),
                rec_level: 0,
                cube_lits: Vec::new(),
            };
            if let Some(prior) = initial.get(&root_tag) {
                pending.push(LeafSpec {
                    target_id: tid.to_string(),
                    branch_id: bid,
                    branch_tag: prior.ref_tag.clone(),
                    a_orbit_idx: sp.a_orbit_idx,
                    b_orbit_idx: sp.b_orbit_idx,
                    assume_minimal: am,
                    is_refutation: true,
                    refute_cubes: prior.cubes.clone(),
                    rec_level: 1,
                    cube_lits: Vec::new(),
                });
                for (ctag, cube) in prior.child_tags.iter().zip(&prior.cubes) {
                    pending.push(LeafSpec {
                        target_id: tid.to_string(),
                        branch_id: bid,
                        branch_tag: ctag.clone(),
                        a_orbit_idx: sp.a_orbit_idx,
                        b_orbit_idx: sp.b_orbit_idx,
                        assume_minimal: am,
                        is_refutation: false,
                        refute_cubes: Vec::new(),
                        rec_level: 1,
                        cube_lits: cube.clone(),
                    });
                }
                continue;
            }
            // Generate initial depth-4 cubes purely in Rust via factor_lookahead on root CNF.
            let bd = cache.get(tid, bid, am)?;
            let enc = leaf_encoding_with_stab(&root_spec, ctx.q, false, contraction_mode, stabilizer_c0);
            let sym_arc = enc
                .as_deref()
                .filter(|e| *e != KG3_ENCODING)
                .and_then(|e| cache.symbolic_contraction(&bd, e).ok());
            let active_bcp0 = sym_arc.as_ref().map(|s| s.bcp0(&bd)).unwrap_or(&bd.bcp0);
            let cubes_opt = active_bcp0.try_factor_lookahead_cubes(&[], &bd.primary_factor_vars, 4)?;
            if let Some(cubes) = cubes_opt {
                let ref_tag = format!("{root_tag}_L1_ref");
                let child_tags: Vec<String> = (0..cubes.len())
                    .map(|ci| format!("{root_tag}_L1_c{ci:03}"))
                    .collect();
                let edge = RecubeTreeEdge {
                    parent_tag: root_tag.clone(),
                    branch_id: bid,
                    rec_level: 0,
                    next_level: Some(1),
                    reason: Some("INITIAL_DEPTH4".to_string()),
                    used_fallback_cubes: Some(false),
                    ref_tag: ref_tag.clone(),
                    child_tags: child_tags.clone(),
                    n_cubes: cubes.len(),
                    cubes: cubes.clone(),
                    cuber: Some("factor-lookahead".to_string()),
                    ts: Some(utc_now_iso()),
                };
                append_durable(&tree_log, &edge).map_err(|e| e.to_string())?;
                pending.push(LeafSpec {
                    target_id: tid.to_string(),
                    branch_id: bid,
                    branch_tag: ref_tag,
                    a_orbit_idx: sp.a_orbit_idx,
                    b_orbit_idx: sp.b_orbit_idx,
                    assume_minimal: am,
                    is_refutation: true,
                    refute_cubes: cubes.clone(),
                    rec_level: 1,
                    cube_lits: Vec::new(),
                });
                for (ctag, cube) in child_tags.into_iter().zip(cubes.into_iter()) {
                    pending.push(LeafSpec {
                        target_id: tid.to_string(),
                        branch_id: bid,
                        branch_tag: ctag,
                        a_orbit_idx: sp.a_orbit_idx,
                        b_orbit_idx: sp.b_orbit_idx,
                        assume_minimal: am,
                        is_refutation: false,
                        refute_cubes: Vec::new(),
                        rec_level: 1,
                        cube_lits: cube,
                    });
                }
            } else {
                pending.push(root_spec);
            }
        }
    } else {
        for (bid, sp) in ctx.branch_specs.iter().enumerate() {
            pending.push(LeafSpec {
                target_id: tid.to_string(),
                branch_id: bid,
                branch_tag: format!("{tid}_b{bid:03}"),
                a_orbit_idx: sp.a_orbit_idx,
                b_orbit_idx: sp.b_orbit_idx,
                assume_minimal: am,
                is_refutation: false,
                refute_cubes: Vec::new(),
                rec_level: 0,
                cube_lits: Vec::new(),
            });
        }
    }

    sort_pending_specs(&mut pending);
    Ok(TargetState {
        target_id: tid.to_string(),
        status: "ACTIVE".to_string(),
        q: ctx.q,
        core_rank: ctx.core_rank,
        peel_cost: ctx.peel_cost,
        implied_full_lb_if_unsat: ctx.implied_full_lb_if_unsat,
        core_dims: ctx.tc.dims.to_vec(),
        mode_perm: ctx.mode_perm.to_vec(),
        n_base_branches: n_branches,
        aut_meta,
        imported_from: None,
        imported_verified_count: 0,
        new_verified_count: 0,
        recubed_count: 0,
        hard_timeout_count: 0,
        total_conflicts: 0,
        total_cpu_sec: 0.0,
        lrat_zst_bytes: 0,
        witness_file: None,
        verified_tags: Vec::new(),
        pending_specs: pending,
        hard_timeout_specs: Vec::new(),
    })
}

fn validate_resumed_stabilizer_policies(
    targets: &[String],
    state: &CampaignState,
    stabilizer_c0: bool,
) -> Result<(), String> {
    // H1: check EVERY existing resumed target (never stop at the first ready target!)
    // and enforce bidirectional root stabilizer consistency (cannot retroactively add OR drop it).
    for tid in targets {
        if let Some(existing) = state.targets.get(tid) {
            let existing_stab = existing
                .aut_meta
                .get("stabilizer_c0")
                .and_then(|v| v.as_bool())
                .unwrap_or(false);
            if stabilizer_c0 {
                let authorized = existing_stab
                    && existing.imported_from.is_none()
                    && existing.imported_verified_count == 0;
                if !authorized {
                    return Err(format!(
                        "Cannot enable --stabilizer-c0 retroactively on existing target '{}' (root-only placement required)",
                        tid
                    ));
                }
            } else if existing_stab {
                return Err(format!(
                    "Cannot omit --stabilizer-c0 when resuming target '{}' that froze root stabilizer_c0=true",
                    tid
                ));
            }
        }
    }
    Ok(())
}

#[allow(dead_code)]
pub fn run_orchestrator(cfg: RunConfig) -> Result<(), String> {
    run_orchestrator_with_exit(cfg).map(|_| ())
}

pub fn run_orchestrator_with_exit(mut cfg: RunConfig) -> Result<i32, String> {
    if cfg.archive_coverage_only && (!cfg.archive_lrat || cfg.retain_all_lrat) {
        return Err("Conflicting proof archive policies".into());
    }
    let preserve_archives = cfg.retain_all_lrat || cfg.archive_coverage_only;
    if cfg.retain_all_lrat && !cfg.archive_lrat {
        return Err("--retain-all-lrat conflicts with --no-archive-lrat".into());
    }
    install_signal_handlers();

    fs::create_dir_all(&cfg.run_dir).map_err(|e| e.to_string())?;
    fs::create_dir_all(&cfg.lrat_dir).map_err(|e| e.to_string())?;
    fs::create_dir_all(&cfg.witness_dir).map_err(|e| e.to_string())?;
    fs::create_dir_all(&cfg.tmp_dir).map_err(|e| e.to_string())?;
    fs::create_dir_all(&cfg.specs_cache_dir).map_err(|e| e.to_string())?;
    fs::create_dir_all(&cfg.base_cache_dir).map_err(|e| e.to_string())?;

    // Never sweep a user-supplied directory. Only this invocation owns the
    // newly created child. Reusable base CNFs live outside it.
    let scratch = crate::storage::Scratch::new(&cfg.tmp_dir).map_err(|e| e.to_string())?;
    cfg.tmp_dir = scratch.0.clone();

    let state_path = cfg.run_dir.join("state.json");
    let status_path = cfg.run_dir.join("status.json");
    let ctrl_events_path = if cfg.controller_mode == ControllerMode::Off {
        None
    } else {
        Some(cfg.run_dir.join("controller_events.jsonl"))
    };
    let ctrl_refits_path = if cfg.controller_mode == ControllerMode::Off {
        None
    } else {
        Some(cfg.run_dir.join("controller_refits.jsonl"))
    };

    let mut state: CampaignState = if state_path.exists() {
        let txt = fs::read_to_string(&state_path).map_err(|e| e.to_string())?;
        let mut st: CampaignState = serde_json::from_str(&txt)
            .map_err(|e| format!("Failed parsing {}: {}", state_path.display(), e))?;
        st.runs_count += 1;
        if st.target_order.is_empty() {
            st.target_order = cfg.targets.clone();
        }
        st
    } else {
        CampaignState {
            version: 1,
            created_utc: utc_now_iso(),
            updated_utc: utc_now_iso(),
            target_order: cfg.targets.clone(),
            runs_count: 1,
            cumulative_wall_sec: 0.0,
            cumulative_cpu_sec: 0.0,
            cumulative_conflicts: 0,
            final_flag: false,
            targets: HashMap::new(),
            adaptive_controller: None,
        }
    };

    let mut controller = AdaptiveController::new(ControllerOptions {
        mode: cfg.controller_mode,
        tier2_min_leaves: cfg.controller_tier2_min_leaves,
        refit_every_leaves: cfg.controller_refit_every_leaves,
        refit_interval_sec: cfg.controller_refit_interval,
        explore_workers: cfg.controller_explore_workers,
        default_ss3_timeout: cfg.ss3_timeout,
        default_hard_timeout: cfg.hard_timeout,
        recube_depth_policy: cfg.recube_depth_policy,
        max_rec_level: cfg.max_rec_level,
        allowed_arms: cfg.controller_arms.clone(),
        log_decisions: cfg.controller_log_decisions,
        events_log_path: ctrl_events_path,
        refits_log_path: ctrl_refits_path,
    });
    controller.adaptive_timeout_max = cfg.adaptive_timeout_max;
    controller.adaptive_binary_recube = cfg.adaptive_binary_recube;
    controller.no_timeout_shortening = cfg.no_timeout_shortening;
    controller.explore_cpu_pct = cfg.explore_cpu_pct;
    controller.horizon_ml = cfg.horizon_ml;
    controller.actual_recube_cost = cfg.actual_recube_cost;
    if !cfg.fresh_controller {
        if let Some(ref cstate) = state.adaptive_controller {
            controller.load_state_json(cstate);
        }
    } else {
        outln!("[CONTROLLER] Fresh performance history; proof state retained.");
    }

    let tools = ToolPaths::from_repo_root(&cfg.repo_root);
    let cache = Arc::new(BaseCnfCache::new(
        cfg.repo_root.clone(),
        cfg.specs_cache_dir.clone(),
        cfg.base_cache_dir.clone(),
    ));

    let mut verified_sets: HashMap<String, HashSet<String>> = HashMap::new();
    let mut cancel_flags: HashMap<String, Arc<AtomicBool>> = HashMap::new();

    validate_resumed_stabilizer_policies(&cfg.targets, &state, cfg.stabilizer_c0)?;

    for tid in &cfg.targets {
        let ready = state
            .targets
            .get(tid)
            .map(|tm| tm.status != "UNSAT_LRAT" && tm.status != "SAT")
            .unwrap_or(true);
        if ready {
            if !state.targets.contains_key(tid) {
                let tm = init_target_native(
                    &cache,
                    tid,
                    &cfg.run_dir,
                    cfg.contraction_mode,
                    cfg.stabilizer_c0,
                )?;
                state.targets.insert(tid.clone(), tm);
            }
            break;
        }
    }

    let templates = if cfg.kg3_tight {
        if !cfg.targets.iter().any(|tid| tid == KG3_TARGET) {
            return Err(format!("--kg3-tight requires target {}", KG3_TARGET));
        }
        let templates = cache.kg3_templates()?;
        outln!(
            "[ENCODING] {} ordinary minimal leaves: {}",
            KG3_TARGET,
            KG3_ENCODING
        );
        Some(Arc::new(templates))
    } else {
        None
    };

    match cfg.contraction_mode {
        ContractionMode::Off => {}
        ContractionMode::Symbolic => {
            outln!(
                "[ENCODING] ordinary F2 leaves: {} (experimental)",
                SYMBOLIC_ENCODING
            );
        }
        ContractionMode::Auto => {
            outln!(
                "[ENCODING] ordinary F2 leaves: {} (experimental)",
                AUTO_ENCODING
            );
        }
        ContractionMode::SymbolicV2 => {
            outln!(
                "[ENCODING] ordinary F2 leaves: {} (experimental)",
                SYMBOLIC_V2_ENCODING
            );
        }
        ContractionMode::SymbolicV3 => {
            outln!(
                "[ENCODING] ordinary leaves: {} / {} (experimental)",
                SYMBOLIC_V3_ENCODING,
                F3_SYMBOLIC_ENCODING
            );
        }
        ContractionMode::SymbolicV4 => {
            outln!(
                "[ENCODING] ordinary leaves: {} / {} (experimental)",
                SYMBOLIC_V4_ENCODING,
                F3_SYMBOLIC_V2_ENCODING
            );
        }
    }

    // Automatic JSONL crash-recovery sync + deduplicate pending vs verified
    for (tid, tm) in &mut state.targets {
        let vset = crate::recovery::reconcile_for_target(&cfg.run_dir, Some(&cfg.repo_root), tid, tm)?;
        if cfg.retry_hard_timeouts
            && cfg.targets.contains(tid)
            && tm.status != "SAT"
            && tm.status != "UNSAT_LRAT"
            && !tm.hard_timeout_specs.is_empty()
        {
            outln!(
                "[RETRY] {} requeuing {} unresolved leaves",
                tid,
                tm.hard_timeout_specs.len()
            );
            tm.pending_specs.append(&mut tm.hard_timeout_specs);
            tm.hard_timeout_count = 0;
        }
        let mut seen = HashSet::new();
        tm.pending_specs
            .retain(|s| !vset.contains(&s.branch_tag) && seen.insert(s.branch_tag.clone()));
        sort_pending_specs(&mut tm.pending_specs);
        verified_sets.insert(tid.clone(), vset);
        cancel_flags.insert(tid.clone(), Arc::new(AtomicBool::new(tm.status == "SAT")));
    }

    outln!(
        "[{}] Rust Frontier Orchestrator starting | pid={} max_cpu_slots={} max_verify_concurrent={} wall_budget={}s solver={} cuber={} controller={:?} explore_workers={} tier2_min={} recube_depth={:?}",
        utc_now_iso(),
        std::process::id(),
        cfg.max_cpu_slots,
        cfg.max_verify_concurrent,
        cfg.wall_budget_sec,
        cfg.solver,
        cfg.cuber_mode.as_str(),
        cfg.controller_mode,
        cfg.controller_explore_workers,
        cfg.controller_tier2_min_leaves,
        cfg.recube_depth_policy,
    );

    // Optional warm-start from historical verified_*.jsonl + recube_trees_*.jsonl (prints [REFIT] at launch!)
    if cfg.controller_mode != ControllerMode::Off && !cfg.fresh_controller {
        let mut t_qs = HashMap::new();
        for (tid, tm) in &state.targets {
            t_qs.insert(tid.clone(), tm.q);
        }
        if let Some(ref warm_p) = cfg.controller_warm_start {
            match controller.warm_start_from_path(warm_p, &cfg.targets, &t_qs, &cache) {
                Ok(n_loaded) => {
                    outln!(
                        "[{}] [WARM_START] Loaded {} historical samples from {}",
                        utc_now_iso(),
                        n_loaded,
                        warm_p.display()
                    );
                }
                Err(e) => {
                    errln!("[WARM_START_WARN] {}", e);
                }
            }
        }
        // Resume-safe rehydration: if run_dir already has verified_<tid>.jsonl (+ recube_trees_<tid>.jsonl)
        // and the controller training buffer is empty, rehydrate and immediately run an initial [REFIT].
        match controller.rehydrate_from_run_dir(&cfg.run_dir, &cfg.targets, &t_qs, &cache) {
            Ok(n_rehydrated) if n_rehydrated > 0 => {
                outln!(
                    "[{}] [RESUME_REHYDRATE] Rehydrated {} samples from {}",
                    utc_now_iso(),
                    n_rehydrated,
                    cfg.run_dir.display()
                );
            }
            Ok(_) => {}
            Err(e) => {
                errln!("[RESUME_REHYDRATE_WARN] {}", e);
            }
        }
    }

    let protected_targets: HashSet<String> = state
        .targets
        .iter()
        .filter(|(_, tm)| tm.status == "UNSAT_LRAT")
        .map(|(tid, _)| tid.clone())
        .collect();

    let mut archive_bytes_est = dir_size_bytes(&cfg.lrat_dir);
    if !preserve_archives
        && cfg.archive_lrat
        && cfg.max_lrat_archive_gb > 0.0
        && archive_bytes_est > (cfg.max_lrat_archive_gb * (1024.0 * 1024.0 * 1024.0)) as u64
    {
        let _ = enforce_lrat_archive_budget(
            &cfg.repo_root,
            &cfg.lrat_dir,
            cfg.max_lrat_archive_gb,
            &cfg.run_dir,
            &protected_targets,
        );
        archive_bytes_est = dir_size_bytes(&cfg.lrat_dir);
    }

    let mut storage = ProofStorage::new(
        &cfg.tmp_dir,
        &cfg.lrat_dir,
        cfg.disk_min_gb,
        cfg.max_raw_lrat_gb,
        cfg.max_verify_concurrent + cfg.controller_explore_workers,
    )
    .map_err(|e| format!("Cannot prepare proof storage: {}", e))?;
    outln!(
        "[SCRATCH] available_tmp={:.3}GiB available_disk={:.3}GiB proof_cap={:.3}GiB",
        free_gb(&cfg.tmp_dir),
        free_gb(&cfg.lrat_dir),
        cfg.max_raw_lrat_gb
    );
    let initial_ticks = reaped_ticks();
    let ticks_per_sec = unsafe { libc::sysconf(libc::_SC_CLK_TCK) };
    let t_start = Instant::now();
    let deadline = t_start + Duration::from_secs_f64(cfg.wall_budget_sec);
    let global_stop = Arc::new(AtomicBool::new(false));
    let next_job_id = AtomicU64::new(1);

    // Shared CPU token pool (strictly <= max_cpu_slots active CPU-bound processes,
    // with optional dedicated physical/CCD CPU pinning!)
    let cpu_pool =
        CpuTokenPool::new_with_pin(cfg.max_cpu_slots, cfg.max_verify_concurrent, cfg.pin_mode);

    let n_solve_threads = cfg.max_cpu_slots.max(1);
    let n_verify_threads = cfg.max_verify_concurrent.max(1);
    let (tx_solve, rx_solve) = bounded::<SolveJob>(n_solve_threads * 2);
    let (tx_verify, rx_verify) = bounded::<VerifyJob>(n_verify_threads * 2);
    let (tx_done, rx_done) = unbounded::<CompletedEvent>();

    let cfg_arc = Arc::new(cfg.clone());
    let mut worker_handles = Vec::new();
    let boost_slot = Arc::new(AtomicBool::new(false));

    for _ in 0..n_solve_threads {
        let rx_s = rx_solve.clone();
        let tx_v = tx_verify.clone();
        let tx_d = tx_done.clone();
        let tools_c = tools.clone();
        let cache_c = Arc::clone(&cache);
        let templates_c = templates.clone();
        let cfg_c = Arc::clone(&cfg_arc);
        let pool_c = Arc::clone(&cpu_pool);
        let gs = Arc::clone(&global_stop);
        worker_handles.push(std::thread::spawn(move || {
            solve_worker_loop(
                rx_s,
                tx_v,
                tx_d,
                tools_c,
                cache_c,
                templates_c,
                cfg_c,
                pool_c,
                deadline,
                gs,
            );
        }));
    }
    drop(tx_verify);

    let mut verify_handles = Vec::new();
    for _ in 0..n_verify_threads {
        let rx_v = rx_verify.clone();
        let tx_d = tx_done.clone();
        let tools_c = tools.clone();
        let cfg_c = Arc::clone(&cfg_arc);
        let pool_c = Arc::clone(&cpu_pool);
        let gs = Arc::clone(&global_stop);
        verify_handles.push(std::thread::spawn(move || {
            verify_worker_loop(rx_v, tx_d, tools_c, cfg_c, pool_c, deadline, gs);
        }));
    }
    drop(tx_done);

    let mut in_flight_exploit: HashMap<u64, LeafSpec> = HashMap::new();
    let mut in_flight_explore: HashSet<u64> = HashSet::new();
    let mut session_cpu = 0.0f64;
    let mut session_solved = 0u64;
    let mut session_leaves = 0u64;
    let mut session_conflicts = 0u64;
    let mut session_fallbacks = 0u64;
    let initial_explore_cpu = controller.total_explore_cpu_sec;
    let mut disk_low = false;
    let mut archive_limit_hit = false;
    let campaign_state: String;

    let mut last_status_ts = Instant::now();
    let mut last_state_ts = Instant::now();
    let mut last_archive_sync_ts = Instant::now();

    let save_state = |state: &CampaignState,
                      in_flight_exploit: &HashMap<u64, LeafSpec>,
                      controller: &AdaptiveController,
                      session_cpu: f64,
                      session_conflicts: u64,
                      final_flag: bool| {
        let elapsed = t_start.elapsed().as_secs_f64();
        let mut by_tid: HashMap<String, Vec<LeafSpec>> = HashMap::new();
        for sp in in_flight_exploit.values() {
            by_tid
                .entry(sp.target_id.clone())
                .or_default()
                .push(sp.compact());
        }
        let mut snap = state.clone();
        snap.updated_utc = utc_now_iso();
        snap.cumulative_wall_sec =
            ((state.cumulative_wall_sec + elapsed) * 1000.0).round() / 1000.0;
        snap.cumulative_cpu_sec =
            ((state.cumulative_cpu_sec + session_cpu) * 1000.0).round() / 1000.0;
        snap.cumulative_conflicts = state.cumulative_conflicts + session_conflicts;
        snap.final_flag = final_flag;
        for (tid, tm) in &mut snap.targets {
            if let Some(infl) = by_tid.remove(tid) {
                let mut combined = infl;
                combined.extend(tm.pending_specs.iter().cloned());
                tm.pending_specs = combined;
            }
        }
        if cfg.controller_mode != ControllerMode::Off {
            snap.adaptive_controller = Some(controller.state_json());
        }
        atomic_write_json(&state_path, &snap, true)
            .map_err(|e| format!("Cannot save campaign checkpoint: {e}"))
    };

    let telemetry = crate::visualis::Publisher::from_env_with_meta(
        &cfg.run_dir,
        crate::visualis::RunMeta {
            budget_s: Some(cfg.wall_budget_sec),
            cadence_s: Some(cfg.status_interval),
        },
    );
    let write_status = |label: &str,
                        state: &CampaignState,
                        in_flight_exploit: &HashMap<u64, LeafSpec>,
                        in_flight_explore: &HashSet<u64>,
                        controller: &AdaptiveController,
                        session_cpu: f64,
                        session_solved: u64,
                        session_leaves: u64,
                        session_conflicts: u64,
                        session_fallbacks: u64,
                        archive_bytes_est: u64,
                        disk_proofs: usize,
                        pool: &CpuTokenPool| {
        let elapsed = t_start.elapsed().as_secs_f64().max(0.001);
        let remaining = deadline
            .saturating_duration_since(Instant::now())
            .as_secs_f64();
        let (solve_act, verify_act) = pool.snapshot();
        let mut t_sum = serde_json::Map::new();
        let mut active_target: Option<String> = None;
        for tid in &cfg.targets {
            if let Some(tm) = state.targets.get(tid) {
                if active_target.is_none() && tm.status != "UNSAT_LRAT" && tm.status != "SAT" {
                    active_target = Some(tid.clone());
                }
                let infl_t = in_flight_exploit
                    .values()
                    .filter(|s| s.target_id == *tid)
                    .count();
                let mut target_status = json!({
                    "status": tm.status,
                    "unverified_until_strict_closure": true,
                    "imported_verified": tm.imported_verified_count,
                    "new_verified": tm.new_verified_count,
                    "total_verified": tm.imported_verified_count + tm.new_verified_count,
                    "recubed": tm.recubed_count,
                    "pending": tm.pending_specs.len(),
                    "in_flight": infl_t,
                    "hard_timeout": tm.hard_timeout_count,
                    "conflicts": tm.total_conflicts,
                    "cpu_sec": (tm.total_cpu_sec * 10.0).round() / 10.0,
                    "lrat_zst_gb": ((tm.lrat_zst_bytes as f64 / (1024.0 * 1024.0 * 1024.0)) * 1000.0).round() / 1000.0,
                    "witness_file": tm.witness_file,
                });
                if cfg.closure_telemetry {
                    target_status["advisory_closure"] =
                        crate::closure::summarize(&cfg.run_dir, tm);
                }
                t_sum.insert(tid.clone(), target_status);
            } else {
                if active_target.is_none() {
                    active_target = Some(tid.clone());
                }
                t_sum.insert(tid.clone(), json!({"status": "QUEUED"}));
            }
        }
        let (cuber_factor_tot, cuber_factor2_tot, cuber_march_tot) = controller.cuber_totals();
        let ts_now = utc_now_iso();
        let worker_cpu = sample_worker_ticks()
            .zip(initial_ticks)
            .filter(|_| ticks_per_sec > 0)
            .map(|(now, start)| now.saturating_sub(start) as f64 / ticks_per_sec as f64)
            .unwrap_or(session_cpu);
        let parallelism = ((worker_cpu / elapsed) * 100.0).round() / 100.0;
        let payload = json!({
            "ts": ts_now,
            "timestamp_utc": ts_now,
            "pid": std::process::id(),
            "engine": "rust-frontier-orch",
            "state": label,
            "solver_mode": cfg.solver,
            "cuber_mode": cfg.cuber_mode.as_str(),
            "cuber_counts": crate::controller::cuber_counts_json(
                cuber_factor_tot,
                cuber_factor2_tot,
                cuber_march_tot,
            ),
            "controller_mode": format!("{:?}", cfg.controller_mode).to_lowercase(),
            "max_cpu_slots": cfg.max_cpu_slots,
            "max_verify_concurrent": cfg.max_verify_concurrent,
            "active_solve_tokens": solve_act,
            "active_verify_tokens": verify_act,
            "session_fallbacks": session_fallbacks,
            "active_target": active_target,
            "elapsed_sec": (elapsed * 10.0).round() / 10.0,
            "remaining_sec": (remaining * 10.0).round() / 10.0,
            "wall_budget_sec": cfg.wall_budget_sec,
            "active_workers": in_flight_exploit.len() + in_flight_explore.len(),
            "active_exploit_jobs": in_flight_exploit.len(),
            "active_explore_jobs": in_flight_explore.len(),
            "max_workers": cfg.max_cpu_slots,
            "free_disk_gb": free_gb(&cfg.lrat_dir),
            "disk_proofs": disk_proofs,
            "free_tmp_gb": free_gb(&cfg.tmp_dir),
            "lrat_archive_gb": ((archive_bytes_est as f64 / (1024.0 * 1024.0 * 1024.0)) * 1000.0).round() / 1000.0,
            "archive_lrat": cfg.archive_lrat,
            "retain_all_lrat": cfg.retain_all_lrat,
            "archive_coverage_only": cfg.archive_coverage_only,
            "max_lrat_archive_gb": cfg.max_lrat_archive_gb,
            "session_solved": session_solved,
            "session_verified_leaves": session_leaves,
            "verified_leaves_per_hour": (session_leaves as f64 * 36000.0 / elapsed).round() / 10.0,
            "solved_per_hour": ((session_solved as f64 * 3600.0 / elapsed) * 10.0).round() / 10.0,
            "session_conflicts": session_conflicts,
            "session_cpu_sec": (session_cpu * 10.0).round() / 10.0,
            "worker_cpu_sec": (worker_cpu * 10.0).round() / 10.0,
            "effective_parallelism": parallelism,
            "adaptive_controller": controller.telemetry_json(),
            "targets": Value::Object(t_sum),
        });
        let _ = atomic_write_json(&status_path, &payload, false);
        if let Some(writer) = &telemetry {
            writer.submit(&payload);
        }
        parallelism
    };

    write_status(
        "RUNNING",
        &state,
        &in_flight_exploit,
        &in_flight_explore,
        &controller,
        session_cpu,
        session_solved,
        session_leaves,
        session_conflicts,
        session_fallbacks,
        archive_bytes_est,
        storage.spilled(),
        &cpu_pool,
    );
    save_state(
        &state,
        &in_flight_exploit,
        &controller,
        session_cpu,
        session_conflicts,
        false,
    )?;

    // Main scheduling loop
    let mut a2_stopped = false;
    loop {
        if GLOBAL_STOP_SIG.load(Ordering::Relaxed) {
            global_stop.store(true, Ordering::SeqCst);
        }
        if !a2_stopped && crate::visualis::a2_stop_requested() {
            outln!(
                "[{}] Detected .a2/stop — draining workers for clean checkpoint (exit 75)",
                utc_now_iso()
            );
            a2_stopped = true;
            global_stop.store(true, Ordering::SeqCst);
        }

        // Keep pipeline queued up to `max_cpu_slots + max_verify_concurrent` total in-flight;
        // actual runnable CPU subprocesses are strictly bounded by `cpu_pool` (<= max_cpu_slots)!
        let max_total_inflight = cfg.max_cpu_slots + cfg.max_verify_concurrent;
        while (in_flight_exploit.len() + in_flight_explore.len()) < max_total_inflight
            && tx_solve.len() < n_solve_threads
        {
            if global_stop.load(Ordering::Relaxed)
                || Instant::now() + Duration::from_secs(2) >= deadline
            {
                break;
            }
            archive_limit_hit = preserve_archives
                && cfg.max_lrat_archive_gb > 0.0
                && archive_bytes_est as f64 >= cfg.max_lrat_archive_gb * 1073741824.0;
            if archive_limit_hit {
                break;
            }
            let fd = free_gb(&cfg.lrat_dir);
            let ft = free_gb(&cfg.tmp_dir);
            let dest = storage.destination();
            if fd < cfg.disk_min_gb || ft < 4.0 || dest.is_none() {
                // A full reservation pool is normal while proofs are in flight.
                // Keep draining workers and retry admission on completion.
                let blocked = fd < cfg.disk_min_gb
                    || ft < 4.0
                    || (in_flight_exploit.is_empty() && in_flight_explore.is_empty());
                if blocked && !disk_low {
                    outln!(
                        "[{}] [DISK_LOW] Waiting for proof space: disk={:.2}GiB tmp={:.2}GiB cap={:.2}GiB",
                        utc_now_iso(), fd, ft, cfg.max_raw_lrat_gb,
                    );
                }
                disk_low = blocked;
                break;
            }
            disk_low = false;
            let proof_dir = dest.unwrap();

            let explore_budget_ok = exploration_allowed(
                cfg.explore_cpu_pct,
                session_cpu,
                controller.total_explore_cpu_sec - initial_explore_cpu,
                in_flight_explore.len(),
            );
            // Paired Explore worker check (soft measured-CPU budget; one job may overshoot).
            let mut launched_explore = false;
            if cfg.controller_mode != ControllerMode::Off
                && cfg.controller_explore_workers > 0
                && explore_budget_ok
                && in_flight_explore.len() < cfg.controller_explore_workers
                && cfg.max_cpu_slots >= 4
            {
                for tid in &cfg.targets {
                    if let Some(tm) = state.targets.get(tid) {
                        if tm.status != "UNSAT_LRAT" && tm.status != "SAT" {
                            let pend = tm.pending_specs.len();
                            if let Some((esp, edec, b_cpu, b_arm, b_feat)) =
                                controller.sample_explore_job(tid, pend, cfg.max_cpu_slots)
                            {
                                let jid = next_job_id.fetch_add(1, Ordering::Relaxed);
                                let cf = cancel_flags
                                    .entry(tid.clone())
                                    .or_insert_with(|| Arc::new(AtomicBool::new(false)))
                                    .clone();
                                let proof_stem = proof_dir.join(format!("j{}_exp", jid));
                                let max_raw_bytes = (cfg.max_raw_lrat_gb * 1073741824.0) as u64;
                                if tx_solve
                                    .try_send(SolveJob {
                                        max_raw_bytes,
                                        proof_boost: None,
                                        proof_stem: proof_stem.clone(),
                                        job_id: jid,
                                        spec: esp,
                                        q: tm.q,
                                        decision: edec,
                                        features: b_feat,
                                        archive_lrat: false,
                                        cancel_flag: cf,
                                        paired_base_cpu: Some(b_cpu),
                                        paired_base_arm: Some(b_arm),
                                    })
                                    .is_ok()
                                {
                                    storage.reserve(jid, proof_stem, max_raw_bytes);
                                    in_flight_explore.insert(jid);
                                    launched_explore = true;
                                }
                                break;
                            }
                        }
                    }
                }
            }
            if launched_explore {
                continue;
            }

            let mut next_job: Option<(String, u32, usize, LeafSpec)> = None;
            for tid in &cfg.targets {
                if !state.targets.contains_key(tid) {
                    let mut tm = init_target_native(
                        &cache,
                        tid,
                        &cfg.run_dir,
                        cfg.contraction_mode,
                        cfg.stabilizer_c0,
                    )?;
                    let vset = crate::recovery::reconcile(&cfg.run_dir, &mut tm)?;
                    sort_pending_specs(&mut tm.pending_specs);
                    verified_sets.insert(tid.clone(), vset);
                    cancel_flags.insert(tid.clone(), Arc::new(AtomicBool::new(false)));
                    state.targets.insert(tid.clone(), tm);
                }
                if let Some(tm) = state.targets.get_mut(tid) {
                    if tm.status == "UNSAT_LRAT" || tm.status == "SAT" {
                        continue;
                    }
                    if !tm.pending_specs.is_empty() {
                        let index = if cfg.sibling_aware_queue {
                            sibling_queue_index(&tm.pending_specs, &in_flight_exploit)
                        } else {
                            0
                        };
                        let spec = tm.pending_specs.remove(index);
                        let pend = tm.pending_specs.len();
                        next_job = Some((tid.clone(), tm.q, pend, spec));
                        break;
                    }
                }
            }

            let Some((tid, q, pend_after, spec)) = next_job else {
                break;
            };

            let bd = match cache.get(&tid, spec.branch_id, spec.assume_minimal) {
                Ok(b) => b,
                Err(e) => {
                    errln!("[CACHE_ERR] {}:{}: {}", tid, spec.branch_tag, e);
                    if let Some(tm) = state.targets.get_mut(&tid) {
                        tm.hard_timeout_count += 1;
                        tm.hard_timeout_specs.push(spec.compact());
                    }
                    continue;
                }
            };

            let enc = leaf_encoding_with_stab(
                &spec,
                q,
                cfg.kg3_tight,
                cfg.contraction_mode,
                cfg.stabilizer_c0,
            );
            let sym_arc = enc
                .as_deref()
                .filter(|e| *e != KG3_ENCODING)
                .and_then(|e| cache.symbolic_contraction(&bd, e).ok());
            let active_bcp0 = sym_arc.as_ref().map(|s| s.bcp0(&bd)).unwrap_or(&bd.bcp0);
            let (decision, features) =
                controller.decide(&tid, q, &spec, &bd, active_bcp0, pend_after, &cfg.solver);

            let want_arch = request_archive(
                cfg.archive_lrat,
                cfg.retain_all_lrat,
                cfg.archive_coverage_only,
                spec.is_refutation,
                archive_bytes_est,
                cfg.max_lrat_archive_gb,
            );
            let jid = next_job_id.fetch_add(1, Ordering::Relaxed);
            let cf = cancel_flags
                .entry(tid.clone())
                .or_insert_with(|| Arc::new(AtomicBool::new(false)))
                .clone();

            let proof_stem = proof_dir.join(format!("j{}_run", jid));
            let (max_raw_bytes, proof_boost) = job_proof_cap_bytes(
                &cfg,
                &boost_slot,
                &storage,
                &proof_dir,
                !spec.is_refutation && spec.rec_level >= 3,
            );
            match tx_solve.try_send(SolveJob {
                max_raw_bytes,
                proof_boost,
                proof_stem: proof_stem.clone(),
                job_id: jid,
                spec: spec.clone(),
                q,
                decision,
                features,
                archive_lrat: want_arch,
                cancel_flag: cf,
                paired_base_cpu: None,
                paired_base_arm: None,
            }) {
                Ok(()) => {
                    storage.reserve(jid, proof_stem, max_raw_bytes);
                    in_flight_exploit.insert(jid, spec);
                }
                Err(err) => {
                    if let Some(tm) = state.targets.get_mut(&tid) {
                        tm.pending_specs.insert(0, err.into_inner().spec);
                    }
                    break;
                }
            }
        }

        if in_flight_exploit.is_empty() && in_flight_explore.is_empty() {
            if global_stop.load(Ordering::Relaxed) {
                campaign_state = "STOPPED".to_string();
                break;
            }
            if Instant::now() + Duration::from_secs(2) >= deadline {
                campaign_state = "BUDGET_EXPIRED".to_string();
                break;
            }
            if archive_limit_hit {
                outln!("[ARCHIVE_LIMIT] Preserving archives. Resume with a larger cap or zero.");
                campaign_state = "ARCHIVE_LIMIT".to_string();
                break;
            }
            if disk_low {
                write_status(
                    "DISK_LOW",
                    &state,
                    &in_flight_exploit,
                    &in_flight_explore,
                    &controller,
                    session_cpu,
                    session_solved,
                    session_leaves,
                    session_conflicts,
                    session_fallbacks,
                    archive_bytes_est,
                    storage.spilled(),
                    &cpu_pool,
                );
                save_state(
                    &state,
                    &in_flight_exploit,
                    &controller,
                    session_cpu,
                    session_conflicts,
                    false,
                )?;
                std::thread::sleep(Duration::from_secs(10));
                continue;
            }
            let any_pending = cfg.targets.iter().any(|tid| {
                state
                    .targets
                    .get(tid)
                    .map(|tm| {
                        tm.status != "UNSAT_LRAT"
                            && tm.status != "SAT"
                            && !tm.pending_specs.is_empty()
                    })
                    .unwrap_or(false)
            });
            if !any_pending {
                for tid in &cfg.targets {
                    if let Some(tm) = state.targets.get_mut(tid) {
                        if tm.status != "UNSAT_LRAT"
                            && tm.status != "SAT"
                            && tm.pending_specs.is_empty()
                            && tm.hard_timeout_specs.is_empty()
                        {
                            crate::recovery::check_complete_for_target(&cfg.run_dir, tid, tm)?;
                            tm.status = "UNSAT_LRAT".to_string();
                            // C3: Reserve certification language strictly for independent `verify-closure`.
                            outln!(
                                "[{}] *** [FRONTIER_COMPLETE_UNVERIFIED] {}: {} local verified leaves | CPU={:.1}s (run verify-closure for strict certification) ***",
                                utc_now_iso(),
                                tid,
                                tm.new_verified_count,
                                tm.total_cpu_sec,
                            );
                        }
                    }
                }
                campaign_state = if cfg.targets.iter().any(|id| {
                    state
                        .targets
                        .get(id)
                        .is_some_and(|t| t.status != "SAT" && !t.hard_timeout_specs.is_empty())
                }) {
                    "UNRESOLVED"
                } else {
                    "COMPLETED"
                }
                .to_string();
                break;
            }
        }

        let ev_opt = rx_done.recv_timeout(Duration::from_millis(200)).ok();
        let mut batch = Vec::new();
        if let Some(ev) = ev_opt {
            batch.push(ev);
            while let Ok(ev2) = rx_done.try_recv() {
                batch.push(ev2);
            }
        }

        for ev in batch {
            // Charge once, before any SAT, cancellation, exploration or retry
            // branch can return. The future-child estimate is never CPU usage.
            let (jid, leaf, cpu, conflicts, handoff) = match &ev {
                CompletedEvent::Unsat {
                    job_id,
                    spec,
                    solve_cpu_sec,
                    drat_trim_sec,
                    lrat_check_sec,
                    zstd_sec,
                    conflicts,
                    handoff,
                    ..
                } => (
                    job_id,
                    spec,
                    solve_cpu_sec + drat_trim_sec + lrat_check_sec + zstd_sec,
                    conflicts,
                    handoff,
                ),
                CompletedEvent::Sat {
                    job_id,
                    spec,
                    cpu_sec,
                    conflicts,
                    handoff,
                    ..
                }
                | CompletedEvent::Recubed {
                    job_id,
                    spec,
                    total_cpu_sec: cpu_sec,
                    conflicts,
                    handoff,
                    ..
                }
                | CompletedEvent::NonTerminal {
                    job_id,
                    spec,
                    cpu_sec,
                    conflicts,
                    handoff,
                    ..
                } => (job_id, spec, *cpu_sec, conflicts, handoff),
            };
            storage.release(*jid);
            let specialist_cpu = handoff.as_ref().map_or(0.0, |h| h.specialist_cpu_sec);
            let charged_cpu = cpu + specialist_cpu;
            let charged_conflicts =
                conflicts + handoff.as_ref().map_or(0, |h| h.specialist_conflicts);
            session_cpu += charged_cpu;
            session_conflicts += charged_conflicts;
            if let Some(tm) = state.targets.get_mut(&leaf.target_id) {
                tm.total_cpu_sec += charged_cpu;
                tm.total_conflicts += charged_conflicts;
            }
            match ev {
                CompletedEvent::Unsat {
                    job_id,
                    spec,
                    q,
                    decision,
                    features,
                    solver_label,
                    conflicts,
                    solve_cpu_sec,
                    drat_trim_sec,
                    lrat_check_sec,
                    zstd_sec,
                    wall_sec,
                    raw_lrat_bytes,
                    raw_lrat_sha256,
                    lrat_zst_bytes,
                    lrat_zst_sha256,
                    lrat_zst_path,
                    fallback_triggered,
                    paired_base_cpu,
                    paired_base_arm,
                    handoff,
                } => {
                    let is_exp = in_flight_explore.remove(&job_id);
                    if !is_exp {
                        in_flight_exploit.remove(&job_id);
                    }
                    let tot_cpu = solve_cpu_sec + drat_trim_sec + lrat_check_sec + zstd_sec;
                    if !is_exp && !fallback_triggered && handoff.is_none() {
                        controller.record_horizon_observation(
                            &spec, q, &decision, &features, tot_cpu, true,
                        );
                    }
                    if fallback_triggered {
                        session_fallbacks += 1;
                    }
                    if let Some(ref ho) = handoff {
                        controller.record_specialist_handoff(
                            &spec.target_id,
                            q,
                            &spec,
                            &ho.orig_arm_id,
                            &decision.arm_id,
                            decision.expected_cpu_sec,
                            ho.cap_sec,
                            ho.specialist_cpu_sec,
                            tot_cpu,
                            "UNSAT",
                        );
                    }

                    controller.record_outcome(
                        &spec.target_id,
                        q,
                        &spec,
                        &features,
                        &decision,
                        &LeafOutcome {
                            status: "UNSAT".to_string(),
                            solve_cpu_sec,
                            drat_trim_sec,
                            lrat_check_sec,
                            zstd_sec,
                            conflicts,
                            recubed: false,
                            fallback_triggered,
                            specialist_cpu_sec: specialist_cpu,
                            n_children_spawned: 0,
                        },
                        paired_base_cpu,
                        paired_base_arm.as_deref(),
                    );

                    if is_exp {
                        continue;
                    }

                    if let Some(tm) = state.targets.get_mut(&spec.target_id) {
                        if tm.status == "SAT" {
                            continue;
                        }
                        let vset = verified_sets.entry(spec.target_id.clone()).or_default();
                        if vset.insert(spec.branch_tag.clone()) {
                            tm.verified_tags.push(spec.branch_tag.clone());
                            tm.new_verified_count += 1;
                            tm.lrat_zst_bytes += lrat_zst_bytes;
                            archive_bytes_est += lrat_zst_bytes;
                            session_solved += 1;
                            session_leaves += 1;
                            let rec = VerifiedRecord {
                                assume_minimal: Some(spec.assume_minimal),
                                cnf_encoding: leaf_encoding_with_stab(
                                    &spec,
                                    q,
                                    cfg.kg3_tight,
                                    cfg.contraction_mode,
                                    cfg.stabilizer_c0,
                                ),
                                branch_tag: spec.branch_tag.clone(),
                                branch_id: spec.branch_id,
                                is_refutation: spec.is_refutation,
                                rec_level: spec.rec_level,
                                solver: solver_label,
                                drat_trim_sec: (drat_trim_sec * 1000.0).round() / 1000.0,
                                conflicts: charged_conflicts,
                                cpu_sec: (charged_cpu * 1000.0).round() / 1000.0,
                                wall_sec: (wall_sec * 1000.0).round() / 1000.0,
                                raw_lrat_bytes,
                                raw_lrat_sha256,
                                lrat_zst_bytes,
                                lrat_zst_sha256,
                                lrat_zst_path,
                                lrat_verified: true,
                                ts: utc_now_iso(),
                                arm_id: Some(decision.arm_id),
                            };
                            crate::types::append_durable(
                                &cfg.run_dir
                                    .join(format!("verified_{}.jsonl", spec.target_id)),
                                &rec,
                            )
                            .map_err(|e| format!("Cannot persist proof tree: {e}"))?;
                        }
                        let rem_infl = in_flight_exploit
                            .values()
                            .filter(|s| s.target_id == spec.target_id)
                            .count();
                        if tm.pending_specs.is_empty()
                            && rem_infl == 0
                            && tm.hard_timeout_specs.is_empty()
                        {
                            crate::recovery::check_complete_for_target(
                                &cfg.run_dir,
                                &spec.target_id,
                                tm,
                            )?;
                            tm.status = "UNSAT_LRAT".to_string();
                            // C3: Reserve certification language strictly for independent `verify-closure`.
                            outln!(
                                "[{}] *** [FRONTIER_COMPLETE_UNVERIFIED] {}: {} local verified leaves | CPU={:.1}s (run verify-closure for strict certification) ***",
                                utc_now_iso(),
                                spec.target_id,
                                tm.new_verified_count,
                                tm.total_cpu_sec,
                            );
                        }
                    }
                }

                CompletedEvent::Sat {
                    job_id,
                    spec,
                    q,
                    decision,
                    features,
                    conflicts,
                    cpu_sec,
                    wall_sec,
                    witness_file,
                    paired_base_cpu,
                    paired_base_arm,
                    handoff,
                } => {
                    let is_exp = in_flight_explore.remove(&job_id);
                    if !is_exp {
                        in_flight_exploit.remove(&job_id);
                    }
                    if let Some(ref ho) = handoff {
                        controller.record_specialist_handoff(
                            &spec.target_id,
                            q,
                            &spec,
                            &ho.orig_arm_id,
                            &decision.arm_id,
                            decision.expected_cpu_sec,
                            ho.cap_sec,
                            ho.specialist_cpu_sec,
                            cpu_sec,
                            "SAT",
                        );
                    }
                    controller.record_outcome(
                        &spec.target_id,
                        q,
                        &spec,
                        &features,
                        &decision,
                        &LeafOutcome {
                            status: "SAT".to_string(),
                            solve_cpu_sec: cpu_sec,
                            drat_trim_sec: 0.0,
                            lrat_check_sec: 0.0,
                            zstd_sec: 0.0,
                            conflicts,
                            recubed: false,
                            fallback_triggered: false,
                            specialist_cpu_sec: specialist_cpu,
                            n_children_spawned: 0,
                        },
                        paired_base_cpu,
                        paired_base_arm.as_deref(),
                    );
                    if !is_exp {
                        if let Some(tm) = state.targets.get_mut(&spec.target_id) {
                            if tm.status != "SAT" {
                                tm.status = "SAT".to_string();
                                tm.witness_file = Some(witness_file.clone());
                                tm.pending_specs.clear();
                                tm.hard_timeout_specs.clear();
                                if let Some(cf) = cancel_flags.get(&spec.target_id) {
                                    cf.store(true, Ordering::SeqCst);
                                }
                                outln!(
                                    "[{}] *** [VERIFIED SAT WITNESS] {} ({}) in {:.2}s -> {} ***",
                                    utc_now_iso(),
                                    spec.target_id,
                                    spec.branch_tag,
                                    wall_sec,
                                    witness_file,
                                );
                            }
                        }
                    }
                }

                CompletedEvent::Recubed {
                    job_id,
                    spec,
                    q,
                    decision,
                    features,
                    reason,
                    cuber_used,
                    used_fallback_cubes,
                    cubes,
                    ref_tag,
                    ref_verified,
                    child_tags,
                    children,
                    conflicts,
                    solve_cpu_sec,
                    total_cpu_sec,
                    handoff,
                } => {
                    in_flight_exploit.remove(&job_id);
                    controller.record_cuber(&spec.target_id, q, &cuber_used);
                    controller.register_child_cuber(&spec.target_id, q, &child_tags, &cuber_used);
                    if handoff.is_none() && (reason == "TIMEOUT" || reason == "LRAT_SIZE_CAP") {
                        controller.record_horizon_observation(
                            &spec,
                            q,
                            &decision,
                            &features,
                            solve_cpu_sec,
                            false,
                        );
                    }
                    if let Some(ref ho) = handoff {
                        controller.record_specialist_handoff(
                            &spec.target_id,
                            q,
                            &spec,
                            &ho.orig_arm_id,
                            &decision.arm_id,
                            decision.expected_cpu_sec,
                            ho.cap_sec,
                            ho.specialist_cpu_sec,
                            total_cpu_sec,
                            "RECUBED",
                        );
                    }

                    controller.register_recube_parent(
                        &spec.target_id,
                        q,
                        &spec.branch_tag,
                        &reason,
                        cubes.len(),
                        solve_cpu_sec,
                        conflicts,
                        &child_tags,
                        &cubes,
                    );
                    controller.record_outcome(
                        &spec.target_id,
                        q,
                        &spec,
                        &features,
                        &decision,
                        &LeafOutcome {
                            status: "RECUBED".to_string(),
                            solve_cpu_sec: total_cpu_sec,
                            drat_trim_sec: 0.0,
                            lrat_check_sec: 0.0,
                            zstd_sec: 0.0,
                            conflicts,
                            recubed: true,
                            fallback_triggered: false,
                            specialist_cpu_sec: specialist_cpu,
                            n_children_spawned: cubes.len(),
                        },
                        None,
                        None,
                    );

                    if let Some(tm) = state.targets.get_mut(&spec.target_id) {
                        if tm.status == "SAT" {
                            continue;
                        }
                        tm.recubed_count += 1;
                        let edge = RecubeTreeEdge {
                            parent_tag: spec.branch_tag.clone(),
                            branch_id: spec.branch_id,
                            rec_level: spec.rec_level,
                            next_level: Some(spec.rec_level + 1),
                            reason: Some(reason.clone()),
                            used_fallback_cubes: Some(used_fallback_cubes),
                            ref_tag: ref_tag.clone(),
                            child_tags: child_tags.clone(),
                            n_cubes: cubes.len(),
                            cubes,
                            cuber: Some(cuber_used),
                            ts: Some(utc_now_iso()),
                        };
                        crate::types::append_durable(
                            &cfg.run_dir
                                .join(format!("recube_trees_{}.jsonl", spec.target_id)),
                            &edge,
                        )
                        .map_err(|e| format!("Cannot persist proof tree: {e}"))?;
                        let vset = verified_sets.entry(spec.target_id.clone()).or_default();
                        if let Some(ref_rec) = ref_verified {
                            if vset.insert(ref_rec.branch_tag.clone()) {
                                tm.verified_tags.push(ref_rec.branch_tag.clone());
                                tm.new_verified_count += 1;
                                tm.lrat_zst_bytes += ref_rec.lrat_zst_bytes;
                                archive_bytes_est += ref_rec.lrat_zst_bytes;
                                session_solved += 1;
                                crate::types::append_durable(
                                    &cfg.run_dir
                                        .join(format!("verified_{}.jsonl", spec.target_id)),
                                    &ref_rec,
                                )
                                .map_err(|e| format!("Cannot persist proof tree: {e}"))?;
                            }
                        }
                        for ch in children {
                            if !vset.contains(&ch.branch_tag) {
                                tm.pending_specs.push(ch.compact());
                            }
                        }
                        sort_pending_specs(&mut tm.pending_specs);
                    }
                }

                CompletedEvent::NonTerminal {
                    job_id,
                    spec,
                    q,
                    decision,
                    features,
                    status,
                    conflicts,
                    cpu_sec,
                    fallback_triggered,
                    paired_base_cpu,
                    paired_base_arm,
                    handoff,
                } => {
                    let is_exp = in_flight_explore.remove(&job_id);
                    if !is_exp {
                        in_flight_exploit.remove(&job_id);
                    }
                    if let Some(ref ho) = handoff {
                        controller.record_specialist_handoff(
                            &spec.target_id,
                            q,
                            &spec,
                            &ho.orig_arm_id,
                            &decision.arm_id,
                            decision.expected_cpu_sec,
                            ho.cap_sec,
                            ho.specialist_cpu_sec,
                            cpu_sec,
                            &status,
                        );
                    }
                    if fallback_triggered {
                        session_fallbacks += 1;
                    }
                    if !is_exp
                        && !fallback_triggered
                        && handoff.is_none()
                        && (status == "HARD_TIMEOUT"
                            || status == "TIMEOUT"
                            || status == "LRAT_SIZE_CAP")
                    {
                        controller.record_horizon_observation(
                            &spec, q, &decision, &features, cpu_sec, false,
                        );
                    }
                    if is_exp && matches!(status.as_str(), "BUDGET_STOP" | "CANCELLED_SAT") {
                        controller.charge_cancelled_exploration(&spec.target_id, charged_cpu);
                    }
                    if status != "BUDGET_STOP" && status != "CANCELLED_SAT" {
                        controller.record_outcome(
                            &spec.target_id,
                            q,
                            &spec,
                            &features,
                            &decision,
                            &LeafOutcome {
                                status: status.clone(),
                                solve_cpu_sec: cpu_sec,
                                drat_trim_sec: 0.0,
                                lrat_check_sec: 0.0,
                                zstd_sec: 0.0,
                                conflicts,
                                recubed: false,
                                fallback_triggered,
                                specialist_cpu_sec: specialist_cpu,
                                n_children_spawned: 0,
                            },
                            paired_base_cpu,
                            paired_base_arm.as_deref(),
                        );
                    }
                    if is_exp {
                        continue;
                    }
                    if let Some(tm) = state.targets.get_mut(&spec.target_id) {
                        if status == "BUDGET_STOP" {
                            if tm.status != "UNSAT_LRAT" && tm.status != "SAT" {
                                tm.pending_specs.insert(0, spec.compact());
                            }
                        } else if status != "CANCELLED_SAT" && tm.status != "SAT" {
                            tm.hard_timeout_count += 1;
                            tm.hard_timeout_specs.push(spec.compact());
                        }
                    }
                }
            }
        }

        // Periodic ML refit (prints [REFIT] directly inside controller.maybe_refit!)
        let _ = controller.maybe_refit(false);

        // Periodic status.json + stdout progress + dedicated [CTRL] telemetry line
        if last_status_ts.elapsed().as_secs_f64() >= cfg.status_interval {
            if last_archive_sync_ts.elapsed().as_secs_f64() >= 600.0 {
                archive_bytes_est = dir_size_bytes(&cfg.lrat_dir);
                last_archive_sync_ts = Instant::now();
            }
            if !preserve_archives
                && cfg.archive_lrat
                && cfg.max_lrat_archive_gb > 0.0
                && archive_bytes_est > (cfg.max_lrat_archive_gb * (1024.0 * 1024.0 * 1024.0)) as u64
            {
                let _ = enforce_lrat_archive_budget(
                    &cfg.repo_root,
                    &cfg.lrat_dir,
                    cfg.max_lrat_archive_gb,
                    &cfg.run_dir,
                    &protected_targets,
                );
                archive_bytes_est = dir_size_bytes(&cfg.lrat_dir);
            }
            let parallelism = write_status(
                if disk_low { "DISK_LOW" } else { "RUNNING" },
                &state,
                &in_flight_exploit,
                &in_flight_explore,
                &controller,
                session_cpu,
                session_solved,
                session_leaves,
                session_conflicts,
                session_fallbacks,
                archive_bytes_est,
                storage.spilled(),
                &cpu_pool,
            );
            let el = t_start.elapsed().as_secs_f64().max(0.001);
            let (s_tok, v_tok) = cpu_pool.snapshot();
            let cubers = cubers_log_fragment(controller.cuber_totals());
            outln!(
                "[{}] [t={:6.1}s/{:.0}s eff={:5.2}/{} tokens=S:{}+V:{}/{} solved={} ({:.0}/hr) cubers={} fallbacks={}]",
                utc_now_iso(),
                el,
                cfg.wall_budget_sec,
                parallelism,
                cfg.max_cpu_slots,
                s_tok,
                v_tok,
                cfg.max_cpu_slots,
                session_solved,
                session_solved as f64 * 3600.0 / el,
                cubers,
                session_fallbacks,
            );
            controller.print_status_lines(&cfg.targets);
            last_status_ts = Instant::now();
        }

        if last_state_ts.elapsed().as_secs_f64() >= cfg.state_interval {
            save_state(
                &state,
                &in_flight_exploit,
                &controller,
                session_cpu,
                session_conflicts,
                false,
            )?;
            last_state_ts = Instant::now();
        }
    }

    drop(tx_solve);
    for h in worker_handles {
        let _ = h.join();
    }
    for h in verify_handles {
        let _ = h.join();
    }

    save_state(
        &state,
        &in_flight_exploit,
        &controller,
        session_cpu,
        session_conflicts,
        true,
    )?;
    write_status(
        &campaign_state,
        &state,
        &in_flight_exploit,
        &in_flight_explore,
        &controller,
        session_cpu,
        session_solved,
        session_leaves,
        session_conflicts,
        session_fallbacks,
        archive_bytes_est,
        storage.spilled(),
        &cpu_pool,
    );

    let el = t_start.elapsed().as_secs_f64().max(0.001);
    controller.print_status_lines(&cfg.targets);
    let cubers = cubers_log_fragment(controller.cuber_totals());
    outln!(
        "[{}] Rust Orchestrator exited cleanly | state={} | wall={:.2}s | cpu={:.1}s | eff_par={:.2}/{} | solved={} | cubers={} | fallbacks={} | explore_jobs={} ({:.1}s)",
        utc_now_iso(),
        campaign_state,
        el,
        session_cpu,
        session_cpu / el,
        cfg.max_cpu_slots,
        session_solved,
        cubers,
        session_fallbacks,
        controller.total_explore_jobs,
        controller.total_explore_cpu_sec,
    );
    if a2_stopped {
        crate::visualis::acknowledge_a2_stop();
        return Ok(75);
    }
    Ok(0)
}

#[cfg(test)]
mod signal_tests {
    use super::*;

    #[test]
    fn stop_signals_set_flag_instead_of_terminating() {
        for sig in STOP_SIGNALS {
            install_signal_handlers();
            assert!(!GLOBAL_STOP_SIG.load(Ordering::SeqCst));
            // Default disposition would kill the test process; the handler must catch it.
            assert_eq!(unsafe { libc::raise(sig) }, 0);
            assert!(
                GLOBAL_STOP_SIG.load(Ordering::SeqCst),
                "signal {sig} did not set the stop flag"
            );
        }
        GLOBAL_STOP_SIG.store(false, Ordering::SeqCst);
    }
}

fn exploration_allowed(pct: Option<f64>, total: f64, spent: f64, active: usize) -> bool {
    pct.is_none_or(|p| {
        active == 0 && p.is_finite() && p > 0.0 && spent.max(0.) < total * (p.min(10.) / 100.)
    })
}

#[test]
fn exploration_uses_only_this_session_and_one_overshoot() {
    assert!(exploration_allowed(None, 0., 0., 1));
    assert!(!exploration_allowed(Some(2.), 0., 0., 0));
    assert!(!exploration_allowed(Some(2.), 50., 1., 0));
    assert!(exploration_allowed(Some(2.), 51., 1., 0));
    assert!(!exploration_allowed(Some(2.), 51., 1., 1));
    assert!(!exploration_allowed(Some(0.), 500., 0., 0));
}

#[test]
fn sibling_scan_is_stable_and_respects_priority() {
    let leaf = |family: &str| -> LeafSpec {
        serde_json::from_value(json!({"branch_tag":format!("{family}_R1_c000"),
            "branch_id":0,"target_id":"t","rec_level":1}))
        .unwrap()
    };
    let a = leaf("a");
    let b = leaf("b");
    let active = HashMap::from([(1, a.clone())]);
    assert_eq!(sibling_queue_index(&[a.clone(), b.clone()], &active), 1);
    let mut list = vec![a.clone(); 256];
    list.push(b.clone());
    assert_eq!(sibling_queue_index(&list, &active), 0);
    let mut deeper = b.clone();
    deeper.rec_level = 2;
    assert_eq!(sibling_queue_index(&[a.clone(), deeper], &active), 0);
    let mut coverage = a.clone();
    coverage.is_refutation = true;
    assert_eq!(sibling_queue_index(&[coverage, b.clone()], &active), 0);
    // Finite work drains even if the same family remains in flight.
    let mut queue = vec![a.clone(), b.clone(), a, b];
    let mut seen = vec![];
    while !queue.is_empty() {
        seen.push(
            queue
                .remove(sibling_queue_index(&queue, &active))
                .branch_tag,
        );
    }
    assert_eq!(seen.len(), 4);
    assert!(seen[3].starts_with("a_"));
}

fn request_archive(
    enabled: bool,
    all: bool,
    coverage_only: bool,
    is_ref: bool,
    used: u64,
    cap_gib: f64,
) -> bool {
    enabled
        && (is_ref
            || all
            || (!coverage_only && (cap_gib <= 0. || (used as f64) < cap_gib * 1073741824.0 * 0.92)))
}

#[test]
fn archive_policies_respect_coverage_and_never_request_disabled_archives() {
    for used in [0, 23_u64 << 30, 35_u64 << 30] {
        assert!(request_archive(true, false, true, true, used, 0.));
        assert!(!request_archive(true, false, true, false, used, 0.));
        assert!(request_archive(true, true, false, false, used, 24.));
        assert!(!request_archive(false, false, false, true, used, 24.));
        assert_eq!(
            request_archive(true, false, false, false, used, 24.),
            used == 0
        );
    }
}

#[test]
fn direct_tautology_split_lrat_verifies_depth_1_2_3_and_2ply() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap();
    let lrat_bin = root.join("work/bin/lrat-check-frontier");
    let tmp = std::env::temp_dir().join(format!("taut_lrat_test_{}", std::process::id()));
    let _ = fs::create_dir_all(&tmp);
    let tools = ToolPaths {
        repo_root: root.to_path_buf(),
        kissat: lrat_bin.clone(),
        cadical: lrat_bin.clone(),
        nodus: lrat_bin.clone(),
        drat_trim: lrat_bin.clone(),
        lrat_check: lrat_bin.clone(),
        march_cu: root.join("work/bin/march_cu"),
        zstd: PathBuf::from("zstd"),
    };

    let base_clauses = vec![vec![1, 2], vec![-1, 3], vec![4]];
    let n_vars = 20;
    let cases: Vec<(&str, Vec<Vec<i32>>, usize)> = vec![
        ("depth1", generate_tautology_cubes(&[5]), 1),
        ("depth2", generate_tautology_cubes(&[5, 7]), 3),
        ("depth3", generate_tautology_cubes(&[5, 7, 9]), 7),
        (
            "nonuniform_2ply",
            vec![vec![5, 7], vec![5, -7], vec![-5, 9], vec![-5, -9]],
            3,
        ),
        (
            "asymmetric_2ply",
            vec![vec![5], vec![-5, 9], vec![-5, -9]],
            2,
        ),
    ];

    for (name, cubes, expected_lines) in cases {
        let cnf_path = tmp.join(format!("{}.cnf", name));
        let lrat_path = tmp.join(format!("{}.lrat", name));
        let mut cnf = format!("p cnf {} {}\n", n_vars, base_clauses.len() + cubes.len());
        for cl in &base_clauses {
            for &l in cl {
                cnf.push_str(&format!("{} ", l));
            }
            cnf.push_str("0\n");
        }
        for c in &cubes {
            for &l in c {
                cnf.push_str(&format!("{} ", -l));
            }
            cnf.push_str("0\n");
        }
        fs::write(&cnf_path, cnf).unwrap();

        assert!(
            emit_tautology_split_lrat(base_clauses.len(), &cubes, &lrat_path),
            "expected direct LRAT proof for {}",
            name
        );
        let proof_txt = fs::read_to_string(&lrat_path).unwrap();
        assert_eq!(
            proof_txt.lines().count(),
            expected_lines,
            "unexpected proof line count for {}: {}",
            name,
            proof_txt
        );
        if lrat_bin.exists() {
            let dl = Instant::now() + Duration::from_secs(10);
            let no = AtomicBool::new(false);
            let ver = verify_and_compress_lrat_opts(
                &tools, &cnf_path, &lrat_path, None, false, 10.0, dl, &no, &no, false,
            );
            assert!(ver.ok, "{} failed lrat-check: {:?}", name, ver);
        }
    }

    // Non-tautological / malformed splits must return false and fall back cleanly.
    let bad_path = tmp.join("bad.lrat");
    assert!(!emit_tautology_split_lrat(3, &[vec![5]], &bad_path));
    assert!(!emit_tautology_split_lrat(
        3,
        &[vec![5], vec![6]],
        &bad_path
    ));
    assert!(!emit_tautology_split_lrat(
        3,
        &[vec![5, 7], vec![5, -7], vec![-5, 9]],
        &bad_path
    ));
    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn h1_resume_checks_all_targets_bidirectionally_for_stabilizer_policy() {
    let mk_tm = |tid: &str, stab: bool| -> TargetState {
        serde_json::from_value(serde_json::json!({
            "target_id": tid,
            "status": "ACTIVE",
            "q": 2,
            "core_rank": 1,
            "peel_cost": 0,
            "implied_full_lb_if_unsat": 2,
            "core_dims": [1, 1, 1],
            "mode_perm": [0, 1, 2],
            "n_base_branches": 1,
            "aut_meta": { "stabilizer_c0": stab },
            "verified_tags": [],
            "pending_specs": [],
            "hard_timeout_specs": []
        }))
        .unwrap()
    };
    let mut targets_map = HashMap::new();
    // First target is ACTIVE (ready) with stab=true; second target is later in the queue with stab=false!
    targets_map.insert("t1".to_string(), mk_tm("t1", true));
    targets_map.insert("t2".to_string(), mk_tm("t2", false));
    let state = CampaignState {
        version: 1,
        created_utc: utc_now_iso(),
        updated_utc: utc_now_iso(),
        target_order: vec!["t1".into(), "t2".into()],
        runs_count: 1,
        cumulative_wall_sec: 0.0,
        cumulative_cpu_sec: 0.0,
        cumulative_conflicts: 0,
        final_flag: false,
        targets: targets_map,
        adaptive_controller: None,
    };
    // Enabling stabilizer_c0=true must catch t2 even though t1 is ready first!
    let err1 = validate_resumed_stabilizer_policies(&["t1".into(), "t2".into()], &state, true)
        .expect_err("Must catch retroactive stabilizer injection on second target t2");
    assert!(err1.contains("t2"), "Unexpected err: {err1}");
    // Disabling stabilizer_c0=false must catch dropping frozen stabilizer on t1!
    let err2 = validate_resumed_stabilizer_policies(&["t1".into(), "t2".into()], &state, false)
        .expect_err("Must catch dropping stabilizer policy on t1");
    assert!(err2.contains("t1"), "Unexpected err: {err2}");
}
