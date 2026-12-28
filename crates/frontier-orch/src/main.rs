/// Print a line to stdout, ignoring write errors. `println!` panics when the reader has gone
/// away (e.g. `| tee` killed by the terminal's Ctrl-C), which would abort the graceful
/// shutdown before the final state.json checkpoint.
macro_rules! outln {
    ($($t:tt)*) => {{
        use std::io::Write as _;
        let _ = writeln!(std::io::stdout(), $($t)*);
    }};
}

/// Like `outln!`, for stderr.
macro_rules! errln {
    ($($t:tt)*) => {{
        use std::io::Write as _;
        let _ = writeln!(std::io::stderr(), $($t)*);
    }};
}

mod bench;
mod closure;
mod cnf;
mod contraction;
mod controller;
mod encoder;
mod features;
mod fixtures;
mod horizon;
mod ml;
mod offline;
mod orchestrator;
mod pin;
mod recovery;
mod replay;
mod solver;
mod stabilizer;
mod storage;
mod strict_closure;
mod tensor;
mod types;
mod visualis;

use clap::{Parser, Subcommand, ValueEnum};
use controller::RecubeDepthPolicy;
use pin::PinMode;
use std::path::PathBuf;
use types::{ControllerMode, CuberMode};

#[derive(Clone, Copy, ValueEnum)]
enum CliPinMode {
    Physical,
    Ccd0,
    Off,
}

impl From<CliPinMode> for PinMode {
    fn from(m: CliPinMode) -> Self {
        match m {
            CliPinMode::Physical => PinMode::Physical,
            CliPinMode::Ccd0 => PinMode::Ccd0,
            CliPinMode::Off => PinMode::Off,
        }
    }
}

#[derive(Clone, Copy, ValueEnum)]
enum CliControllerMode {
    Off,
    Shadow,
    Active,
}

impl From<CliControllerMode> for ControllerMode {
    fn from(m: CliControllerMode) -> Self {
        match m {
            CliControllerMode::Off => ControllerMode::Off,
            CliControllerMode::Shadow => ControllerMode::Shadow,
            CliControllerMode::Active => ControllerMode::Active,
        }
    }
}

#[derive(Clone, Copy, ValueEnum)]
enum CliCuberMode {
    Auto,
    FactorLookahead,
    #[value(name = "factor-lookahead-2ply")]
    FactorLookahead2Ply,
    MarchCu,
}

impl From<CliCuberMode> for CuberMode {
    fn from(m: CliCuberMode) -> Self {
        match m {
            CliCuberMode::Auto => CuberMode::Auto,
            CliCuberMode::FactorLookahead => CuberMode::FactorLookahead,
            CliCuberMode::FactorLookahead2Ply => CuberMode::FactorLookahead2Ply,
            CliCuberMode::MarchCu => CuberMode::MarchCu,
        }
    }
}

fn seconds(text: &str) -> Result<f64, String> {
    let v = text.parse::<f64>().map_err(|e| e.to_string())?;
    if v > 0.0
        && std::time::Duration::try_from_secs_f64(v)
            .is_ok_and(|d| !d.is_zero() && std::time::Instant::now().checked_add(d).is_some())
    {
        Ok(v)
    } else {
        Err("Expected a finite positive duration".into())
    }
}

fn gib(text: &str) -> Result<f64, String> {
    let v = text.parse::<f64>().map_err(|e| e.to_string())?;
    let bytes = v * 1073741824.0;
    if v == 0.0 || (1.0..u64::MAX as f64).contains(&bytes) {
        Ok(v)
    } else {
        Err("Expected a nonnegative, representable capacity in GiB".into())
    }
}

fn positive_count(text: &str) -> Result<usize, String> {
    let n = text.parse::<usize>().map_err(|e| e.to_string())?;
    if n > 0 {
        Ok(n)
    } else {
        Err("Expected a positive count".into())
    }
}

fn explorer_count(text: &str) -> Result<usize, String> {
    match text {
        "0" => Ok(0),
        "1" => Ok(1),
        _ => Err("Expected zero or one".into()),
    }
}

fn exploration_pct(text: &str) -> Result<f64, String> {
    let pct = text.parse::<f64>().map_err(|e| e.to_string())?;
    if (0.0..=10.0).contains(&pct) {
        Ok(pct)
    } else {
        Err("Expected 0 to 10 percent".into())
    }
}

#[derive(Parser)]
#[command(
    name = "frontier-orch",
    about = "Rust SAT/LRAT Frontier Orchestrator & Adaptive ML Controller"
)]
struct Cli {
    #[arg(long, default_value = ".")]
    repo_root: PathBuf,

    #[command(subcommand)]
    command: Commands,
}

#[derive(Subcommand)]
enum Commands {
    /// Print the path of the proof checker selected for a run in this checkout.
    CheckerPath,
    /// Phase 1: Offline strictly chronological predictability & BCP-0 audit
    EvalOffline {
        #[arg(long, default_value = "runs/2026-12-07-overnight-frontier-campaign")]
        campaign_dir: PathBuf,
        #[arg(long, default_value = "/tmp/rust_orch_scratch/specs_cache")]
        specs_cache_dir: PathBuf,
        #[arg(long, default_value = "/tmp/rust_orch_scratch/base_cache")]
        base_cache_dir: PathBuf,
        #[arg(
            long,
            default_value = "runs/rust-adaptive-dev/phase1_offline_audit.json"
        )]
        out: PathBuf,
        #[arg(long)]
        include_live_kissat: Option<PathBuf>,
    },
    /// Phase 2: Paired end-to-end A/B arm discovery & recube_depth benchmark
    BenchArms {
        #[arg(long, default_value = "runs/2026-12-07-overnight-frontier-campaign")]
        campaign_dir: PathBuf,
        #[arg(long, default_value = "/tmp/rust_orch_scratch/specs_cache")]
        specs_cache_dir: PathBuf,
        #[arg(long, default_value = "/tmp/rust_orch_scratch/base_cache")]
        base_cache_dir: PathBuf,
        #[arg(long, default_value = "/tmp/rust_orch_scratch/bench_tmp")]
        tmp_dir: PathBuf,
        #[arg(
            long,
            default_value = "runs/rust-adaptive-dev/phase2_arm_benchmarks.json"
        )]
        out: PathBuf,
        #[arg(long, default_value_t = 16, value_parser = positive_count)]
        workers: usize,
        #[arg(long, default_value_t = 45.0, value_parser = seconds)]
        timeout_sec: f64,
        #[arg(long, default_value_t = 42)]
        seed: u64,
    },
    /// Deterministic benchmark suite (Suite A / Suite B) with strict LRAT & SAT verification
    BenchSuite {
        #[arg(long, default_value = "work/opt_swarm/suite_v1.json")]
        manifest: PathBuf,
        #[arg(long, default_value = "work/opt_swarm/specs_cache")]
        specs_cache_dir: PathBuf,
        #[arg(long, default_value = "work/opt_swarm/base_cache")]
        base_cache_dir: PathBuf,
        #[arg(long, default_value = "work/opt_swarm/bench_tmp")]
        tmp_dir: PathBuf,
        #[arg(long)]
        out: PathBuf,
        #[arg(long, default_value = "baseline")]
        run_tag: String,
        #[arg(long, default_value = "all", value_parser = ["all", "a", "b"])]
        suite: String,
        #[arg(long, default_value = "kissat-smallproof", value_parser = ["kissat-smallproof", "kissat-unsat", "kissat-noelim", "cadical-unsat", "cadical-default", "nodus-xor", "nodus-noxor", "nodus-unsat", "nodus-unsat-noxor"])]
        solver: String,
        #[arg(long = "extra-flag", allow_hyphen_values = true)]
        extra_flag: Vec<String>,
        #[arg(long, default_value = "kg3-tight-v1", value_parser = ["base", "kg3-tight-v1", "symbolic", "symbolic-v2", "symbolic-v3", "symbolic-v4", "auto"])]
        kg3_encoding: String,
        #[arg(long, default_value = "symbolic", value_parser = ["base", "symbolic", "symbolic-v2", "symbolic-v3", "symbolic-v4", "auto"])]
        ss3_encoding: String,
        #[arg(long, default_value = "base", value_parser = ["base", "symbolic", "symbolic-v2", "symbolic-v3", "symbolic-v4", "auto"])]
        kt4_encoding: String,
        #[arg(long, default_value = "base", value_parser = ["base", "f3-v1", "f3-v2"])]
        f3_encoding: String,
        #[arg(long, default_value_t = 16, value_parser = positive_count)]
        workers: usize,
        #[arg(long, value_enum, default_value_t = CliPinMode::Physical)]
        pin_mode: CliPinMode,
        #[arg(long, default_value_t = 25.0, value_parser = seconds)]
        timeout_a: f64,
        #[arg(long, default_value_t = 30.0, value_parser = seconds)]
        timeout_b: f64,
        #[arg(long, default_value_t = 5.0, value_parser = seconds)]
        status_interval: f64,
    },
    /// Run decoupled two-stage SAT/LRAT frontier orchestrator with shared CPU token pool
    Run {
        /// Campaign state/log directory (holds state.json, status.json, verified_*.jsonl, controller_events.jsonl, controller_refits.jsonl)
        #[arg(long, default_value = "runs/rust-adaptive-dev/live_run")]
        run_dir: PathBuf,
        /// Directory for verified .lrat.zst proof archives
        #[arg(long, default_value = "/tmp/rust_orch_scratch/lrat_archives")]
        lrat_dir: PathBuf,
        /// Directory for independently verified SAT witnesses
        #[arg(long, default_value = "/tmp/rust_orch_scratch/witnesses")]
        witness_dir: PathBuf,
        /// Scratch for CNFs and proofs. Excess raw proofs use temporary space under --lrat-dir.
        #[arg(long, default_value = "/tmp/rust_orch_scratch/run_tmp")]
        tmp_dir: PathBuf,
        /// Optional target_specs_cache directory (defaults to <run-dir>/target_specs_cache)
        #[arg(long)]
        specs_cache_dir: Option<PathBuf>,
        /// Optional base DIMACS cache directory (defaults to <tmp-dir>/base_cnf_cache)
        #[arg(long)]
        base_cache_dir: Option<PathBuf>,
        /// Comma-separated target priority queue
        #[arg(
            long,
            default_value = "ss3_f2_r10,kg3_f2_r12,st3_f3_r7,kt4_d1_f2_r11,wt3_f3_r7"
        )]
        targets: String,
        /// Nominal worker count (default value for --max-cpu-slots when unset)
        #[arg(long, default_value_t = 16, value_parser = positive_count)]
        workers: usize,
        /// Hard cap on total concurrent CPU-bound subprocesses across solve_pool + verify_pool (default: --workers)
        #[arg(long, value_parser = positive_count)]
        max_cpu_slots: Option<usize>,
        /// Maximum concurrent verification workers (drat-trim/lrat-check) with priority token acquisition (default: min(6, max(2, max_cpu_slots / 2)))
        #[arg(long, value_parser = positive_count)]
        max_verify_concurrent: Option<usize>,
        /// Wall-clock budget in seconds
        #[arg(long, default_value_t = 28800.0, value_parser = seconds)]
        wall_budget: f64,
        /// Minimum free disk space (GB) before DISK_LOW pause
        #[arg(long, default_value_t = 10.0, value_parser = gib)]
        disk_min_gb: f64,
        /// Per-leaf soft timeout (s) for ss3_f2_r10
        #[arg(long, default_value_t = 420.0, value_parser = seconds)]
        ss3_timeout: f64,
        /// Per-leaf soft timeout (s) for general targets
        #[arg(long, default_value_t = 360.0, value_parser = seconds)]
        hard_timeout: f64,
        /// Dedicated timeout (s) for drat-trim -L conversion
        #[arg(long, default_value_t = 480.0, value_parser = seconds)]
        drat_trim_timeout: f64,
        /// Per-worker raw proof size cap (GB) before re-cubing
        #[arg(long, default_value_t = 2.5, value_parser = gib)]
        max_raw_lrat_gb: f64,
        /// Maximum adaptive re-cube recursion depth (default: 24 when --recube-depth is auto, 1 or 2, else 12)
        #[arg(long)]
        max_rec_level: Option<usize>,
        /// Adaptive re-cube lookahead depth: auto (adaptive {2,3,4} in active mode, 2 otherwise) or fixed 1|2|3|4
        #[arg(long, default_value = "auto")]
        recube_depth: String,
        /// Seconds between status.json updates and stdout [CTRL] summary lines
        #[arg(long, default_value_t = 30.0, value_parser = seconds)]
        status_interval: f64,
        /// Seconds between atomic state.json checkpoints
        #[arg(long, default_value_t = 60.0, value_parser = seconds)]
        state_interval: f64,
        /// Add rank-tight contraction constraints to ordinary kg3_f2_r13_m1 leaves.
        #[arg(long)]
        kg3_tight: bool,
        /// Experimental generic symbolic contraction encoding for ordinary F2/F3 leaves.
        /// Off by default; --kg3-tight takes precedence for legacy KG3 leaves.
        #[arg(long, default_value = "off", value_parser = ["off", "auto", "symbolic", "symbolic-v2", "symbolic-v3", "symbolic-v4"])]
        contraction_tight: String,
        /// Enable root-level stabilizer H C[:,0] canonicalization (`stab-h-v2`, plain-LRAT compatible).
        /// Strictly root-only: frozen into the target obligation before cube splitting.
        #[arg(long)]
        stabilizer_c0: bool,
        /// Start with fresh controller performance history, without changing proof state.
        #[arg(long, conflicts_with = "controller_warm_start")]
        fresh_controller: bool,
        /// Experimental controller cost uses actual spawned children, not requested split width.
        #[arg(long)]
        actual_recube_cost: bool,
        /// Experimental family-diverse scheduling among equal-depth ordinary leaves.
        #[arg(long)]
        sibling_aware_queue: bool,
        /// Experimental censored CPU-horizon models, with family-separated validation.
        /// Active mode can route among calibrated same-backend arms.
        #[arg(long)]
        horizon_ml: bool,
        /// Experimental paired exploration CPU budget as a percentage of current-session CPU (0 to 10).
        #[arg(long, value_parser = exploration_pct)]
        explore_cpu_pct: Option<f64>,
        /// Report structural certified closure from existing tree and verified logs.
        #[arg(long)]
        closure_telemetry: bool,
        /// Retain every newly certified proof; stop after draining at the archive cap instead of pruning.
        /// In-flight proofs may exceed the cap. Increase the cap or set it to zero to resume.
        #[arg(long, conflicts_with = "no_archive_lrat")]
        retain_all_lrat: bool,
        /// Keep split coverage archives and all existing proofs. Ordinary leaves still
        /// require LRAT verification and a raw SHA-256. A positive cap drains without pruning.
        #[arg(long, conflicts_with_all = ["no_archive_lrat","retain_all_lrat"])]
        archive_coverage_only: bool,
        /// Experimental binary recubing under sustained frontier growth (auto depth only).
        #[arg(long)]
        adaptive_binary_recube: bool,
        /// Disable prediction-based timeout halving and skipping of ordinary attempts.
        /// Specialist handoffs, exploration budgets and proof caps remain in effect.
        #[arg(long)]
        no_timeout_shortening: bool,
        /// Experimental maximum extended solver budget in seconds under sustained frontier growth.
        #[arg(long, value_parser = seconds)]
        adaptive_timeout_max: Option<f64>,
        /// Experimental upper bound for resource-aware per-job proof cap (GiB).
        /// The existing raw proof cap remains the floor; omitted means fixed cap.
        #[arg(long, value_parser = gib)]
        adaptive_raw_lrat_max_gb: Option<f64>,
        /// Requeue unresolved hard-timeout and error leaves once on resume.
        #[arg(long)]
        retry_hard_timeouts: bool,
        /// Verify LRAT with lrat-check + SHA-256 then discard .lrat.zst instead of archiving
        #[arg(long, default_value_t = false)]
        no_archive_lrat: bool,
        /// Rolling cap on retained .lrat.zst archive footprint in GB (0 = unlimited)
        #[arg(long, default_value_t = 16.0, value_parser = gib)]
        max_lrat_archive_gb: f64,
        /// Baseline solver backend: auto (kissat-unsat-smallproof on F2, cadical-unsat on F3), cadical, cadical-unsat, kissat-unsat, nodus, nodus-unsat, or nodus-noxor
        #[arg(long, default_value = "auto", value_parser = ["auto", "cadical", "cadical-unsat", "kissat-unsat", "nodus", "nodus-unsat", "nodus-noxor"])]
        solver: String,
        /// Linux CPU affinity pinning mode for worker slots: physical (default), ccd0, or off
        #[arg(long, value_enum, default_value_t = CliPinMode::Physical)]
        pin_mode: CliPinMode,
        /// Convenience alias forcing physical-core pinning (`--pin-mode physical`)
        #[arg(long, default_value_t = false)]
        pin_cores: bool,
        /// Recube cuber backend: auto (native CSR factor-lookahead on F2, march_cu on F3/fallback), factor-lookahead, factor-lookahead-2ply (opt-in two-ply lookahead), or march-cu
        #[arg(long, value_enum, default_value_t = CliCuberMode::Auto)]
        cuber: CliCuberMode,
        /// Adaptive ML meta-controller mode: off, shadow, or active
        #[arg(long, value_enum, default_value_t = CliControllerMode::Off)]
        controller: CliControllerMode,
        /// Number of paired Explore worker slots (0 or 1; default: 1 when controller != off, 0 when off)
        #[arg(long, value_parser = explorer_count)]
        controller_explore_workers: Option<usize>,
        /// Minimum samples per target before engaging Tier-2 contextual GBDT/Ridge routing
        #[arg(long, default_value_t = 150, value_parser = positive_count)]
        controller_tier2_min_leaves: usize,
        /// Trigger Tier-2 model refit every N new exploit leaves
        #[arg(long, default_value_t = 100, value_parser = positive_count)]
        controller_refit_every_leaves: usize,
        /// Trigger Tier-2 model refit at least every SEC seconds
        #[arg(long, default_value_t = 180.0, value_parser = seconds)]
        controller_refit_interval: f64,
        /// Optional path to historical campaign directory or verified_<tid>.jsonl to warm-start Tier-2 models at launch
        #[arg(long)]
        controller_warm_start: Option<PathBuf>,
        /// Optional comma-separated list of allowed arm IDs (e.g., kissat_unsat,kissat_unsat_noelim,kissat_unsat_smallproof,cadical_unsat)
        #[arg(long)]
        controller_arms: Option<String>,
        /// Print every per-leaf [DECIDE] routing decision to stdout in real time
        #[arg(long, default_value_t = false)]
        controller_log_decisions: bool,
    },
    /// Diagnostic-only batch LRAT archive replay (NOT a publication closure gate; use verify-closure)
    VerifyLratBatch {
        /// Campaign run directory containing state.json, verified_<target>.jsonl, and recube_trees_<target>.jsonl
        #[arg(long)]
        run_dir: PathBuf,
        /// Target ID to verify (e.g. ss3_f2_r11, kg3_f2_r13_m1)
        #[arg(long)]
        target: String,
        /// Root directory containing <target>/<branch_tag>.lrat.zst archives
        #[arg(long)]
        lrat_dir: PathBuf,
        /// Optional target_specs_cache directory (defaults to <run-dir>/target_specs_cache)
        #[arg(long)]
        specs_cache_dir: Option<PathBuf>,
        /// Optional base DIMACS cache directory (defaults to <tmp-dir>/base_cnf_cache)
        #[arg(long)]
        base_cache_dir: Option<PathBuf>,
        /// Temporary scratch directory for decompressed CNFs and LRAT files
        #[arg(long, default_value = "/tmp/rust_orch_scratch/replay_tmp")]
        tmp_dir: PathBuf,
        /// Output JSON audit report path
        #[arg(long)]
        out: PathBuf,
        /// Number of parallel checker worker threads
        #[arg(long, default_value_t = 16, value_parser = positive_count)]
        workers: usize,
        /// Linux CPU affinity pinning mode: physical (default), ccd0, or off
        #[arg(long, value_enum, default_value_t = CliPinMode::Physical)]
        pin_mode: CliPinMode,
        /// Per-leaf checker timeout in seconds
        #[arg(long, default_value_t = 300.0, value_parser = seconds)]
        timeout_sec: f64,
        /// Optional cap on number of records to inspect (for quick smoke checks)
        #[arg(long)]
        limit: Option<usize>,
    },
    /// Strict Rust proof-obligation & LRAT tree-closure audit (spawns pinned external zstd & lrat-check-frontier).
    VerifyClosure {
        /// Campaign run directory containing state.json, verified_<target>.jsonl, and recube_trees_<target>.jsonl
        #[arg(long)]
        run_dir: PathBuf,
        /// Target ID to verify (e.g. ss3_f2_r11, kg3_f2_r14_m1, st3_pp_f3_r7_m0)
        #[arg(long)]
        target: String,
        /// Root directory containing <target>/<branch_tag>.lrat.zst archives
        #[arg(long)]
        lrat_dir: PathBuf,
        /// Optional target_specs_cache directory (defaults to <run-dir>/target_specs_cache)
        #[arg(long)]
        specs_cache_dir: Option<PathBuf>,
        /// Optional base DIMACS cache directory (defaults to <tmp-dir>/base_cnf_cache)
        #[arg(long)]
        base_cache_dir: Option<PathBuf>,
        /// Temporary scratch directory for fresh CNF regeneration and LRAT decompression
        #[arg(long, default_value = "work/verify_closure_tmp")]
        tmp_dir: PathBuf,
        /// Output JSON strict closure audit report path (must not already exist)
        #[arg(long)]
        out: PathBuf,
        /// Number of parallel checker worker threads
        #[arg(long, default_value_t = 16, value_parser = positive_count)]
        workers: usize,
        /// Linux CPU affinity pinning mode: physical (default), ccd0, or off
        #[arg(long, value_enum, default_value_t = CliPinMode::Off)]
        pin_mode: CliPinMode,
        /// Per-leaf checker timeout in seconds
        #[arg(long, default_value_t = 300.0, value_parser = seconds)]
        timeout_sec: f64,
        /// Minimality assertion (0 or 1); must match explicit _m0/_m1 suffix (never overrides it); required for suffixless legacy targets
        #[arg(long)]
        assume_minimal: Option<u8>,
        /// Required explicit root stabilizer policy binding (0 or 1); state.json may not self-declare stabilizer_c0
        #[arg(long)]
        stabilizer_c0: Option<u8>,
        /// Required lowercase 64-hex SHA-256 pinning the external LRAT checker binary
        #[arg(long)]
        expected_checker_sha256: Option<String>,
        /// Required lowercase 64-hex SHA-256 pinning the external zstd binary
        #[arg(long)]
        expected_zstd_sha256: Option<String>,
        /// Require an established lower bound (default enforced; conflicts with --allow-conditional)
        #[arg(long, default_value_t = false, conflicts_with = "allow_conditional")]
        require_established: bool,
        /// Allow a diagnostic-only conditional m1 tree closure to exit 0 (never claims an established lower bound)
        #[arg(long, default_value_t = false, conflicts_with = "require_established")]
        allow_conditional: bool,
        /// Repeatable predecessor link `TARGET::RUN_DIR::LRAT_DIR::stab=0|1[::am=0|1]` (strictly ordered m0 base -> +1 m1 steps -> target_rank-1)
        #[arg(long = "predecessor")]
        predecessors: Vec<String>,
    },
    /// Emit an offline matrix of production leaf CNFs with per-row resource measurements.
    EmitFixtures {
        #[arg(long)]
        cases: PathBuf,
        #[arg(long)]
        specs_cache_dir: PathBuf,
        #[arg(long)]
        base_cache_dir: PathBuf,
        /// New output directory for numbered CNFs and metrics.json.
        #[arg(long)]
        out: PathBuf,
    },
    /// Write a leaf CNF via the canonical pure-Rust `write_job` pipeline (aligned with strict verify-closure)
    WriteLeafCnf {
        #[arg(long)]
        target_id: String,
        #[arg(long)]
        branch_id: usize,
        /// Optional minimality mode assertion (must agree with explicit _m0/_m1 suffix; defaults to target's canonical mode)
        #[arg(long, action=clap::ArgAction::Set, num_args=0..=1, default_missing_value="true")]
        assume_minimal: Option<bool>,
        #[arg(long, default_value = "work/tmp_write_leaf/specs_cache")]
        specs_cache_dir: PathBuf,
        #[arg(long, default_value = "work/tmp_write_leaf/base_cache")]
        base_cache_dir: PathBuf,
        #[arg(long, default_value = "", value_parser=parse_cube_units, allow_hyphen_values=true)]
        cube_lits: CubeUnits,
        /// Optional symbolic contraction / stabilizer encoding tag (e.g. f2-contraction-tight-v4+stab-h-v2)
        #[arg(long)]
        encoding: Option<String>,
        #[arg(long)]
        out: PathBuf,
    },
}

#[derive(Clone)]
struct CubeUnits(Vec<i32>);

fn parse_cube_units(input: &str) -> Result<CubeUnits, String> {
    if input.trim().is_empty() {
        return Ok(CubeUnits(Vec::new()));
    }
    input
        .split(',')
        .map(|s| {
            s.trim()
                .parse::<i32>()
                .ok()
                .filter(|&x| x != 0 && x != i32::MIN)
                .ok_or_else(|| format!("Invalid DIMACS literal {s:?}"))
        })
        .collect::<Result<Vec<_>, _>>()
        .map(CubeUnits)
}

fn resolve_path(root: &std::path::Path, p: PathBuf) -> PathBuf {
    if p.is_absolute() {
        p
    } else {
        root.join(p)
    }
}

pub fn resolve_max_rec_level(explicit: Option<usize>, depth_policy: RecubeDepthPolicy) -> usize {
    if let Some(v) = explicit {
        return v;
    }
    match depth_policy {
        RecubeDepthPolicy::Auto | RecubeDepthPolicy::Fixed(1) | RecubeDepthPolicy::Fixed(2) => 24,
        RecubeDepthPolicy::Fixed(_) => 12,
    }
}

fn main() {
    let cli = Cli::parse();
    let repo_root = cli
        .repo_root
        .canonicalize()
        .unwrap_or_else(|_| cli.repo_root.clone());

    let res = match cli.command {
        Commands::CheckerPath => {
            outln!(
                "{}",
                solver::ToolPaths::from_repo_root(&repo_root)
                    .lrat_check
                    .display()
            );
            Ok(0)
        }
        Commands::EvalOffline {
            campaign_dir,
            specs_cache_dir,
            base_cache_dir,
            out,
            include_live_kissat,
        } => offline::run_eval_offline(
            &repo_root,
            &resolve_path(&repo_root, campaign_dir),
            &resolve_path(&repo_root, specs_cache_dir),
            &resolve_path(&repo_root, base_cache_dir),
            &resolve_path(&repo_root, out),
            include_live_kissat.as_deref(),
        )
        .map(|()| 0),
        Commands::BenchArms {
            campaign_dir,
            specs_cache_dir,
            base_cache_dir,
            tmp_dir,
            out,
            workers,
            timeout_sec,
            seed,
        } => bench::run_bench_arms(
            &repo_root,
            &resolve_path(&repo_root, campaign_dir),
            &resolve_path(&repo_root, specs_cache_dir),
            &resolve_path(&repo_root, base_cache_dir),
            &resolve_path(&repo_root, tmp_dir),
            &resolve_path(&repo_root, out),
            workers,
            timeout_sec,
            seed,
        )
        .map(|()| 0),
        Commands::BenchSuite {
            manifest,
            specs_cache_dir,
            base_cache_dir,
            tmp_dir,
            out,
            run_tag,
            suite,
            solver,
            extra_flag,
            kg3_encoding,
            ss3_encoding,
            kt4_encoding,
            f3_encoding,
            workers,
            pin_mode,
            timeout_a,
            timeout_b,
            status_interval,
        } => bench::run_bench_suite(bench::BenchSuiteConfig {
            repo_root: repo_root.clone(),
            manifest_path: resolve_path(&repo_root, manifest),
            specs_cache_dir: resolve_path(&repo_root, specs_cache_dir),
            base_cache_dir: resolve_path(&repo_root, base_cache_dir),
            tmp_dir: resolve_path(&repo_root, tmp_dir),
            out_path: resolve_path(&repo_root, out),
            run_tag,
            suite,
            solver,
            extra_flags: extra_flag,
            kg3_encoding,
            ss3_encoding,
            kt4_encoding,
            f3_encoding,
            workers,
            pin_mode: pin_mode.into(),
            timeout_a,
            timeout_b,
            status_interval,
        })
        .map(|()| 0),
        Commands::Run {
            run_dir,
            lrat_dir,
            witness_dir,
            tmp_dir,
            specs_cache_dir,
            base_cache_dir,
            targets,
            workers,
            max_cpu_slots,
            max_verify_concurrent,
            wall_budget,
            disk_min_gb,
            ss3_timeout,
            hard_timeout,
            drat_trim_timeout,
            max_raw_lrat_gb,
            max_rec_level,
            recube_depth,
            status_interval,
            state_interval,
            kg3_tight,
            contraction_tight,
            stabilizer_c0,
            fresh_controller,
            actual_recube_cost,
            sibling_aware_queue,
            horizon_ml,
            explore_cpu_pct,
            closure_telemetry,
            retain_all_lrat,
            archive_coverage_only,
            adaptive_binary_recube,
            no_timeout_shortening,
            adaptive_timeout_max,
            adaptive_raw_lrat_max_gb,
            retry_hard_timeouts,
            no_archive_lrat,
            max_lrat_archive_gb,
            solver,
            pin_mode,
            pin_cores,
            cuber,
            controller,
            controller_explore_workers,
            controller_tier2_min_leaves,
            controller_refit_every_leaves,
            controller_refit_interval,
            controller_warm_start,
            controller_arms,
            controller_log_decisions,
        } => match (
            RecubeDepthPolicy::parse(&recube_depth),
            match contraction_tight.as_str() {
                "off" => Ok(cnf::ContractionMode::Off),
                "symbolic" => Ok(cnf::ContractionMode::Symbolic),
                "auto" => Ok(cnf::ContractionMode::Auto),
                "symbolic-v2" => Ok(cnf::ContractionMode::SymbolicV2),
                "symbolic-v3" => Ok(cnf::ContractionMode::SymbolicV3),
                "symbolic-v4" => Ok(cnf::ContractionMode::SymbolicV4),
                other => Err(format!("Unsupported --contraction-tight '{other}'")),
            },
        ) {
            (Err(e), _) | (_, Err(e)) => Err(e),
            (Ok(depth_policy), Ok(contraction_mode)) => {
                let ctrl_mode: ControllerMode = controller.into();
                let eff_cpu_slots = max_cpu_slots.unwrap_or(workers).max(1);
                let eff_verify_conc = max_verify_concurrent
                    .unwrap_or_else(|| (eff_cpu_slots / 2).clamp(2, 6))
                    .clamp(1, eff_cpu_slots);
                let eff_explore =
                    controller_explore_workers.unwrap_or(if ctrl_mode == ControllerMode::Off {
                        0
                    } else {
                        1
                    });
                let eff_max_rec_level = resolve_max_rec_level(max_rec_level, depth_policy);
                let parsed_arms: Option<Vec<String>> = controller_arms.map(|csv| {
                    csv.split(',')
                        .map(|s| s.trim().to_string())
                        .filter(|s| !s.is_empty())
                        .collect()
                });
                let run_dir_p = resolve_path(&repo_root, run_dir);
                let tmp_dir_p = resolve_path(&repo_root, tmp_dir);
                let specs_p = specs_cache_dir
                    .map(|p| resolve_path(&repo_root, p))
                    .unwrap_or_else(|| run_dir_p.join("target_specs_cache"));
                let base_p = base_cache_dir
                    .map(|p| resolve_path(&repo_root, p))
                    .unwrap_or_else(|| tmp_dir_p.join("base_cnf_cache"));
                let warm_p = controller_warm_start.map(|p| resolve_path(&repo_root, p));
                let target_list: Vec<String> = targets
                    .split(',')
                    .map(|s| s.trim().to_string())
                    .filter(|s| !s.is_empty())
                    .collect();

                let cfg = orchestrator::RunConfig {
                    repo_root: repo_root.clone(),
                    run_dir: run_dir_p,
                    lrat_dir: resolve_path(&repo_root, lrat_dir),
                    witness_dir: resolve_path(&repo_root, witness_dir),
                    tmp_dir: tmp_dir_p,
                    specs_cache_dir: specs_p,
                    base_cache_dir: base_p,
                    targets: target_list,
                    workers,
                    max_cpu_slots: eff_cpu_slots,
                    max_verify_concurrent: eff_verify_conc,
                    wall_budget_sec: wall_budget,
                    disk_min_gb,
                    ss3_timeout,
                    hard_timeout,
                    drat_trim_timeout,
                    max_raw_lrat_gb,
                    max_rec_level: eff_max_rec_level,
                    recube_depth_policy: depth_policy,
                    status_interval,
                    state_interval,
                    kg3_tight,
                    contraction_mode,
                    stabilizer_c0,
                    fresh_controller,
                    actual_recube_cost,
                    sibling_aware_queue,
                    horizon_ml,
                    explore_cpu_pct,
                    closure_telemetry,
                    retain_all_lrat,
                    archive_coverage_only,
                    adaptive_binary_recube,
                    no_timeout_shortening,
                    adaptive_timeout_max,
                    adaptive_raw_lrat_max_gb,
                    retry_hard_timeouts,
                    archive_lrat: !no_archive_lrat,
                    max_lrat_archive_gb,
                    solver,
                    pin_mode: if pin_cores {
                        PinMode::Physical
                    } else {
                        pin_mode.into()
                    },
                    cuber_mode: cuber.into(),
                    controller_mode: ctrl_mode,
                    controller_tier2_min_leaves,
                    controller_refit_every_leaves,
                    controller_refit_interval,
                    controller_explore_workers: eff_explore,
                    controller_warm_start: warm_p,
                    controller_arms: parsed_arms,
                    controller_log_decisions,
                };
                orchestrator::run_orchestrator_with_exit(cfg)
            }
        },
        Commands::VerifyLratBatch {
            run_dir,
            target,
            lrat_dir,
            specs_cache_dir,
            base_cache_dir,
            tmp_dir,
            out,
            workers,
            pin_mode,
            timeout_sec,
            limit,
        } => {
            let run_dir_p = resolve_path(&repo_root, run_dir);
            let tmp_dir_p = resolve_path(&repo_root, tmp_dir);
            let specs_p = specs_cache_dir
                .map(|p| resolve_path(&repo_root, p))
                .unwrap_or_else(|| run_dir_p.join("target_specs_cache"));
            let base_p = base_cache_dir
                .map(|p| resolve_path(&repo_root, p))
                .unwrap_or_else(|| tmp_dir_p.join("base_cnf_cache"));
            replay::run_verify_lrat_batch(replay::ReplayConfig {
                repo_root: repo_root.clone(),
                run_dir: run_dir_p,
                target_id: target,
                lrat_dir: resolve_path(&repo_root, lrat_dir),
                specs_cache_dir: specs_p,
                base_cache_dir: base_p,
                tmp_dir: tmp_dir_p,
                out_path: resolve_path(&repo_root, out),
                workers,
                pin_mode: pin_mode.into(),
                timeout_sec,
                limit,
            })
            .map(|stopped| if stopped { 75 } else { 0 })
        }
        Commands::VerifyClosure {
            run_dir,
            target,
            lrat_dir,
            specs_cache_dir,
            base_cache_dir,
            tmp_dir,
            out,
            workers,
            pin_mode,
            timeout_sec,
            assume_minimal,
            stabilizer_c0,
            expected_checker_sha256,
            expected_zstd_sha256,
            require_established: _require_established,
            allow_conditional,
            predecessors,
        } => {
            let run_dir_p = resolve_path(&repo_root, run_dir);
            let tmp_dir_p = resolve_path(&repo_root, tmp_dir);
            let specs_p = specs_cache_dir
                .map(|p| resolve_path(&repo_root, p))
                .unwrap_or_else(|| run_dir_p.join("target_specs_cache"));
            let base_p = base_cache_dir
                .map(|p| resolve_path(&repo_root, p))
                .unwrap_or_else(|| tmp_dir_p.join("base_cnf_cache"));
            let parse_opt_bit = |name: &str, v: Option<u8>| -> Result<Option<bool>, String> {
                match v {
                    None => Ok(None),
                    Some(0) => Ok(Some(false)),
                    Some(1) => Ok(Some(true)),
                    Some(x) => Err(format!("Invalid {name} {x} (expected 0 or 1)")),
                }
            };
            let parse_preds = || -> Result<Vec<strict_closure::PredecessorSpec>, String> {
                let mut out_preds = Vec::with_capacity(predecessors.len());
                for raw in &predecessors {
                    let parts: Vec<&str> = raw.split("::").collect();
                    if parts.len() < 4
                        || parts.len() > 5
                        || parts.iter().any(|p| p.trim().is_empty())
                    {
                        return Err(format!(
                            "Invalid --predecessor '{raw}' (expected TARGET::RUN_DIR::LRAT_DIR::stab=0|1[::am=0|1])"
                        ));
                    }
                    let mut exp_stab: Option<bool> = None;
                    let mut exp_am: Option<bool> = None;
                    for kv in &parts[3..] {
                        let kv = kv.trim();
                        if let Some(val) = kv.strip_prefix("stab=") {
                            if exp_stab.is_some() {
                                return Err(format!("Duplicate stab= in --predecessor '{raw}'"));
                            }
                            exp_stab = Some(match val {
                                "0" | "false" => false,
                                "1" | "true" => true,
                                _ => {
                                    return Err(format!(
                                        "Invalid stab value '{val}' in --predecessor '{raw}' (expected 0 or 1)"
                                    ));
                                }
                            });
                        } else if let Some(val) = kv.strip_prefix("am=") {
                            if exp_am.is_some() {
                                return Err(format!("Duplicate am= in --predecessor '{raw}'"));
                            }
                            exp_am = Some(match val {
                                "0" | "false" => false,
                                "1" | "true" => true,
                                _ => {
                                    return Err(format!(
                                        "Invalid am value '{val}' in --predecessor '{raw}' (expected 0 or 1)"
                                    ));
                                }
                            });
                        } else {
                            return Err(format!(
                                "Unknown option '{kv}' in --predecessor '{raw}' (expected stab=0|1 and optional am=0|1)"
                            ));
                        }
                    }
                    if exp_stab.is_none() {
                        return Err(format!(
                            "Missing required stab=0|1 in --predecessor '{raw}'"
                        ));
                    }
                    out_preds.push(strict_closure::PredecessorSpec {
                        target_id: parts[0].trim().to_string(),
                        run_dir: resolve_path(&repo_root, PathBuf::from(parts[1].trim())),
                        lrat_dir: resolve_path(&repo_root, PathBuf::from(parts[2].trim())),
                        expected_assume_minimal: exp_am,
                        expected_stabilizer_c0: exp_stab,
                    });
                }
                Ok(out_preds)
            };
            parse_opt_bit("--assume-minimal", assume_minimal)
                .and_then(|exp_am| {
                    let exp_stab = parse_opt_bit("--stabilizer-c0", stabilizer_c0)?;
                    let preds = parse_preds()?;
                    strict_closure::run_strict_closure_audit(strict_closure::StrictClosureConfig {
                        repo_root: repo_root.clone(),
                        run_dir: run_dir_p,
                        target_id: target.clone(),
                        lrat_dir: resolve_path(&repo_root, lrat_dir),
                        specs_cache_dir: specs_p,
                        base_cache_dir: base_p,
                        tmp_dir: tmp_dir_p,
                        out_path: resolve_path(&repo_root, out),
                        workers,
                        pin_mode: pin_mode.into(),
                        timeout_sec,
                        expected_assume_minimal: exp_am,
                        expected_stabilizer_c0: exp_stab,
                        expected_checker_sha256,
                        expected_zstd_sha256,
                        allow_conditional,
                        predecessors: preds,
                    })
                })
                .and_then(|rep| {
                    if rep.passed {
                        Ok(0)
                    } else {
                        Err(format!(
                            "Strict closure audit FAILED for {} ({} failures)",
                            target,
                            rep.failures.len()
                        ))
                    }
                })
        }
        Commands::EmitFixtures {
            cases,
            specs_cache_dir,
            base_cache_dir,
            out,
        } => fixtures::emit(&repo_root, &cases, specs_cache_dir, base_cache_dir, &out).map(|()| 0),
        Commands::WriteLeafCnf {
            target_id,
            branch_id,
            assume_minimal,
            specs_cache_dir: _specs_cache_dir,
            base_cache_dir: _base_cache_dir,
            cube_lits,
            encoding,
            out,
        } => {
            // H7 + C1: align write-leaf-cnf 100% with strict verify-closure:
            // - Fresh in-memory context/base cache (never trusts stale disk caches)
            // - Authoritative explicit _m0/_m1 suffix enforcement (rejects conflicting --assume-minimal)
            // - Single canonical `write_job` code path
            tensor::build_target_context_fresh(&target_id)
                .and_then(|ctx| {
                    let (eff_am, _src) =
                        tensor::resolve_obligation_minimality(&ctx, assume_minimal)?;
                    let cache = cnf::BaseCnfCache::new_in_memory(repo_root.clone());
                    let bd = cache.get(&target_id, branch_id, eff_am)?;
                    let spec = types::LeafSpec {
                        target_id: target_id.clone(),
                        branch_id,
                        branch_tag: format!("{target_id}_b{branch_id:03}"),
                        a_orbit_idx: None,
                        b_orbit_idx: None,
                        assume_minimal: eff_am,
                        is_refutation: false,
                        refute_cubes: Vec::new(),
                        rec_level: 0,
                        cube_lits: cube_lits.0,
                    };
                    cache
                        .write_job(&bd, &spec, encoding.as_deref(), None, &out)
                        .map_err(|e| format!("write error: {e}"))
                })
                .map(|(nv, nc)| {
                    outln!("Wrote {} (vars={}, clauses={})", out.display(), nv, nc);
                    0
                })
        }
    };

    match res {
        Ok(0) => {}
        Ok(code) => std::process::exit(code),
        Err(e) => {
            errln!("ERROR: {}", e);
            std::process::exit(1);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cnf::{BaseBranchData, BaseCnfCache, Bcp0Engine};
    use crate::controller::{
        AdaptiveController, ControllerOptions, LeafOutcome, RecubeDepthPolicy,
    };
    use crate::features::N_TOTAL_FEATURES;
    use crate::ml::{FastGbdt, GbdtLoss, GbdtParams, RidgeRegressor};
    use crate::orchestrator::{CpuTokenPool, RunConfig};
    use crate::solver::{
        monitor_child_rusage, run_drat_trim, run_solver_monitored, spawn_in_new_session,
        verify_and_compress_lrat, SolveStatus, ToolPaths,
    };
    use crate::types::{
        atomic_write_json, BaseBranchMeta, CampaignState, LeafSpec, SolverKind, TargetState,
        VarLayout,
    };
    use std::collections::HashMap;
    use std::fs;
    use std::path::Path;
    use std::process::{Command, Stdio};
    use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
    use std::sync::Arc;
    use std::time::{Duration, Instant};

    fn repo_root() -> PathBuf {
        PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .unwrap()
            .parent()
            .unwrap()
            .to_path_buf()
    }

    pub(crate) fn make_dummy_branch() -> BaseBranchData {
        let body = b"1 2 0\n-1 3 0\n-2 4 0\n-3 -4 0\n".to_vec();
        let bcp0 = Bcp0Engine::from_dimacs_body(4, &body);
        BaseBranchData {
            meta: BaseBranchMeta {
                target_id: "test_f2".to_string(),
                branch_id: 0,
                assume_minimal: true,
                q: 2,
                core_rank: 4,
                peel_cost: 0,
                implied_full_lb_if_unsat: 5,
                n_vars: 4,
                n_base_clauses: 4,
                n_total_branches: 1,
                layout: VarLayout {
                    dims_abc: [2, 2, 2],
                    a_vars: vec![[1, 0, 1], [2, 1, 1]],
                    b_vars: vec![[3, 0, 1]],
                    c_vars: vec![[4, 1, 1]],
                    p_range: [0, 0],
                    fallback_cand_vars: vec![1, 2, 3],
                },
            },
            body_bytes: body,
            body_sha256: String::new(),
            var_info: vec![Default::default(); 5],
            primary_factor_vars: vec![1, 2, 3, 4],
            bcp0,
        }
    }

    #[test]
    fn sibling_counts_use_only_completed_jobs_at_dispatch() {
        let data = make_dummy_branch();
        let mut history = crate::features::CausalHistoryTracker::default();
        let ctx = crate::features::ParentContext {
            parent_tag: "p".into(),
            parent_n_cubes: 2,
            ..Default::default()
        };
        let extract = |h: &crate::features::CausalHistoryTracker| {
            h.extract_features(&data, &data.bcp0, 0, "p_R1_c001", 1, &[1], &ctx, false)
                .0
        };
        let first = extract(&history);
        history.record_completion("other", 0, 1, 1., false);
        assert_eq!(extract(&history)[10], 0.);
        history.record_completion("p", 0, 1, 9., true);
        let after = extract(&history);
        assert_eq!(first[10], 0.);
        assert_eq!(after[10], 1.);
        assert_eq!(after[11], 10_f64.ln());
        assert_eq!(after[13], 1.);
    }

    pub(crate) fn default_test_ctrl_opts(mode: ControllerMode) -> ControllerOptions {
        ControllerOptions {
            mode,
            tier2_min_leaves: 150,
            refit_every_leaves: 100,
            refit_interval_sec: 180.0,
            explore_workers: 1,
            default_ss3_timeout: 420.0,
            default_hard_timeout: 360.0,
            recube_depth_policy: RecubeDepthPolicy::Auto,
            max_rec_level: 12,
            allowed_arms: None,
            log_decisions: false,
            events_log_path: None,
            refits_log_path: None,
        }
    }

    #[test]
    fn test_shared_cpu_token_pool_bounds_and_priority() {
        let pool = CpuTokenPool::new(4, 2);
        let max_total_seen = Arc::new(AtomicUsize::new(0));
        let max_verify_seen = Arc::new(AtomicUsize::new(0));

        std::thread::scope(|s| {
            for i in 0..8 {
                let p = Arc::clone(&pool);
                let mt = Arc::clone(&max_total_seen);
                let mv = Arc::clone(&max_verify_seen);
                s.spawn(move || {
                    for _ in 0..6 {
                        let _g = if i % 3 == 0 {
                            p.acquire_verify()
                        } else {
                            p.acquire_solve()
                        };
                        let (sa, va) = p.snapshot();
                        let tot = sa + va;
                        assert!(tot <= 4, "Oversubscribed total tokens: {}", tot);
                        assert!(va <= 2, "Oversubscribed verify tokens: {}", va);
                        mt.fetch_max(tot, Ordering::Relaxed);
                        mv.fetch_max(va, Ordering::Relaxed);
                        std::thread::sleep(Duration::from_millis(4));
                    }
                });
            }
        });

        assert!(max_total_seen.load(Ordering::Relaxed) <= 4);
        assert!(max_verify_seen.load(Ordering::Relaxed) <= 2);
        assert_eq!(pool.snapshot(), (0, 0));
    }

    #[test]
    fn test_rusage_child_cpu_capture() {
        // Burn ~40ms of real CPU in python3 and verify wait4 rusage captures >0.01s CPU
        let mut cmd = Command::new("python3");
        cmd.arg("-c")
            .arg("s = 0\nfor i in range(400000): s += i*i\nprint(s)")
            .stdout(Stdio::null())
            .stderr(Stdio::null());
        let mut ch = spawn_in_new_session(&mut cmd).unwrap();
        let dummy = AtomicBool::new(false);
        let dl = Instant::now() + Duration::from_secs(10);
        let (stop_opt, code_opt, ru_cpu) =
            monitor_child_rusage(&mut ch, 10.0, dl, &dummy, &dummy, None, 0);
        assert!(stop_opt.is_none());
        assert_eq!(code_opt, Some(0));
        assert!(
            ru_cpu > 0.005 && ru_cpu < 5.0,
            "Expected realistic rusage CPU seconds, got {}",
            ru_cpu
        );
    }

    #[test]
    fn test_warm_start_triggers_tier2_refit() {
        let root = repo_root();
        let tmp = PathBuf::from("/tmp/rust_orch_scratch/test_warm_start");
        let _ = fs::remove_dir_all(&tmp);
        fs::create_dir_all(&tmp).unwrap();
        let specs_cache =
            root.join("runs/2026-12-07-overnight-frontier-campaign/target_specs_cache");
        let base_cache = tmp.join("base_cache");
        let refits_log = tmp.join("controller_refits.jsonl");
        let cache = BaseCnfCache::new(root.clone(), specs_cache, base_cache);

        let mut opts = default_test_ctrl_opts(ControllerMode::Active);
        opts.tier2_min_leaves = 100;
        opts.refits_log_path = Some(refits_log.clone());
        let mut ctrl = AdaptiveController::new(opts);

        let ver_path =
            root.join("runs/2026-12-07-overnight-frontier-campaign/verified_kg3_f2_r12.jsonl");
        let mut qs = HashMap::new();
        qs.insert("kg3_f2_r12".to_string(), 2u32);
        let n_loaded = ctrl
            .warm_start_from_path(&ver_path, &["kg3_f2_r12".to_string()], &qs, &cache)
            .unwrap();
        assert!(n_loaded >= 100, "loaded={}", n_loaded);
        let tel = ctrl.telemetry_json();
        assert_eq!(tel["targets"]["kg3_f2_r12"]["tier"], 2);
        assert!(
            tel["targets"]["kg3_f2_r12"]["refit_count"]
                .as_u64()
                .unwrap()
                >= 1
        );
        assert!(refits_log.exists());
        let _ = fs::remove_dir_all(&tmp);
    }

    #[test]
    fn test_bcp0_propagation_and_conflict() {
        let body = b"1 2 0\n-1 3 0\n-2 4 0\n-3 -4 0\n";
        let eng = Bcp0Engine::from_dimacs_body(4, body);
        assert!(!eng.base_conflict);
        assert_eq!(eng.base_unassigned_vars, 4);
        let st1 = eng.probe(&[1]);
        assert_eq!(st1.conflict, 0.0);
        assert_eq!(st1.propagated_count, 4.0);
        assert_eq!(st1.vars_left, 0.0);
        let st2 = eng.probe(&[1, 2]);
        assert_eq!(st2.conflict, 1.0);
    }

    #[test]
    fn test_dimacs_assembly_exact_format() {
        let bd = make_dummy_branch();
        let tmp = PathBuf::from("/tmp/rust_orch_scratch/test_dimacs_unit.cnf");
        let _ = fs::create_dir_all(tmp.parent().unwrap());
        let (nv, nc) = bd.write_leaf_cnf(&tmp, &[1, -2], &[vec![-1, 2]]).unwrap();
        assert_eq!(nv, 4);
        assert_eq!(nc, 7);
        let content = fs::read_to_string(&tmp).unwrap();
        let _ = fs::remove_file(&tmp);
        assert_eq!(
            content,
            "p cnf 4 7\n1 2 0\n-1 3 0\n-2 4 0\n-3 -4 0\n1 0\n-2 0\n-1 2 0\n"
        );
    }

    #[test]
    fn test_ml_models_and_controller_guardrails() {
        let rows: Vec<Vec<f64>> = (0..120)
            .map(|i| {
                let x = i as f64 / 120.0;
                vec![x, x * x, if i % 2 == 0 { 1.0 } else { 0.0 }]
            })
            .collect();
        let refs: Vec<&[f64]> = rows.iter().map(|r| r.as_slice()).collect();
        let y: Vec<f64> = rows.iter().map(|r| 2.0 * r[0] + 0.5 * r[2] + 1.0).collect();
        let ridge = RidgeRegressor::fit(&refs, &y, 0.1);
        assert!((ridge.predict_one(&[0.5, 0.25, 1.0]) - 2.5).abs() < 0.15);

        let gbdt = FastGbdt::fit(
            &refs,
            &y,
            GbdtParams {
                n_estimators: 30,
                learning_rate: 0.1,
                max_depth: 3,
                min_samples_leaf: 5,
                l2_leaf: 1.0,
                n_bins: 16,
                loss: GbdtLoss::Mse,
            },
        );
        assert!((gbdt.predict_one(&[0.5, 0.25, 1.0]) - 2.5).abs() < 0.25);

        let mut ctrl = AdaptiveController::new(default_test_ctrl_opts(ControllerMode::Active));
        let bd = make_dummy_branch();
        let spec = LeafSpec {
            target_id: "test_f2".to_string(),
            branch_id: 0,
            branch_tag: "test_f2_b000_R5_c001".to_string(),
            a_orbit_idx: None,
            b_orbit_idx: None,
            assume_minimal: true,
            is_refutation: false,
            refute_cubes: Vec::new(),
            rec_level: 5,
            cube_lits: vec![1],
        };
        let (dec, feat) = ctrl.decide("test_f2", 2, &spec, &bd, &bd.bcp0, 200, "auto");
        assert_eq!(dec.recube_depth, 2);
        assert!(!dec.early_recube);

        let bad_dec = types::ArmDecision {
            arm_id: "kissat_unsat_noelim".to_string(),
            solver: SolverKind::Kissat,
            extra_solver_flags: vec!["--unsat".to_string(), "--eliminate=0".to_string()],
            timeout_sec: 30.0,
            recube_depth: 2,
            is_explore: true,
            early_recube: false,
            expected_cpu_sec: 5.0,
            p_timeout: 0.0,
            specialist_cap_sec: None,
            handoff_arm: None,
        };
        for _ in 0..3 {
            ctrl.record_outcome(
                "test_f2",
                2,
                &spec,
                &feat,
                &bad_dec,
                &LeafOutcome {
                    status: "EXPLORE_VERIFY_FAIL".to_string(),
                    solve_cpu_sec: 1.0,
                    drat_trim_sec: 0.0,
                    lrat_check_sec: 0.0,
                    zstd_sec: 0.0,
                    conflicts: 10,
                    recubed: false,
                    fallback_triggered: true,
                    specialist_cpu_sec: 0.0,
                    n_children_spawned: 0,
                },
                Some(5.0),
                Some("kissat_unsat"),
            );
        }
        assert_eq!(ctrl.guardrail_demotions, 1);
        assert_eq!(
            ctrl.telemetry_json()["targets"]["test_f2"]["arms"]["kissat_unsat_noelim"]["demoted"],
            true
        );

        let anchor_dec = types::ArmDecision {
            arm_id: "kissat_unsat_smallproof".to_string(),
            ..bad_dec
        };
        for _ in 0..5 {
            ctrl.record_outcome(
                "test_f2",
                2,
                &spec,
                &feat,
                &anchor_dec,
                &LeafOutcome {
                    status: "UNSAT".to_string(),
                    solve_cpu_sec: 1.0,
                    drat_trim_sec: 0.0,
                    lrat_check_sec: 0.0,
                    zstd_sec: 0.0,
                    conflicts: 10,
                    recubed: false,
                    fallback_triggered: true,
                    specialist_cpu_sec: 0.0,
                    n_children_spawned: 0,
                },
                None,
                None,
            );
        }
        assert_eq!(
            ctrl.telemetry_json()["targets"]["test_f2"]["arms"]["kissat_unsat_smallproof"]
                ["demoted"],
            false
        );

        let snap = ctrl.state_json();
        let mut ctrl2 = AdaptiveController::new(default_test_ctrl_opts(ControllerMode::Active));
        ctrl2.load_state_json(&snap);
        assert_eq!(ctrl2.guardrail_demotions, 1);
        assert_eq!(
            ctrl2.telemetry_json()["targets"]["test_f2"]["arms"]["kissat_unsat_noelim"]["demoted"],
            true
        );
    }

    #[test]
    fn test_state_json_roundtrip_compatibility() {
        let root = repo_root();
        let st_path = root.join("runs/2026-12-07-overnight-frontier-campaign/state.json");
        let txt = fs::read_to_string(&st_path).unwrap();
        let parsed: CampaignState = serde_json::from_str(&txt).unwrap();
        assert!(parsed.targets.contains_key("kg3_f2_r12"));
        assert!(parsed.targets.contains_key("st3_f3_r7"));
        let reser = serde_json::to_string(&parsed).unwrap();
        assert!(reser.contains("\"final\":"));
    }

    #[test]
    fn test_e2e_unsat_kissat_and_cadical_verified() {
        let root = repo_root();
        let tools = ToolPaths::from_repo_root(&root);
        let tmp = PathBuf::from("/tmp/rust_orch_scratch/test_e2e_unsat");
        let _ = fs::create_dir_all(&tmp);
        let cnf = tmp.join("tiny_unsat.cnf");
        fs::write(&cnf, "p cnf 2 4\n1 2 0\n1 -2 0\n-1 2 0\n-1 -2 0\n").unwrap();
        let dummy = AtomicBool::new(false);
        let dl = Instant::now() + Duration::from_secs(30);

        let drat = tmp.join("k.drat");
        let klrat = tmp.join("k.lrat");
        let kr = run_solver_monitored(
            &tools,
            SolverKind::Kissat,
            &["--unsat".to_string()],
            &cnf,
            &drat,
            2,
            10.0,
            dl,
            &dummy,
            &dummy,
            10_000_000,
        );
        assert_eq!(kr.status, SolveStatus::Unsat);
        let (dt_st, _, _) = run_drat_trim(
            &tools, &cnf, &drat, &klrat, 30.0, dl, &dummy, &dummy, 10_000_000,
        );
        assert_eq!(dt_st, "OK");
        let kv =
            verify_and_compress_lrat(&tools, &cnf, &klrat, None, false, 30.0, dl, &dummy, &dummy);
        assert!(kv.ok);
        assert_eq!(kv.raw_lrat_sha256.len(), 64);

        let dest = tmp.join("proof.lrat.zst");
        let archive = |paths: &ToolPaths| {
            verify_and_compress_lrat(
                paths,
                &cnf,
                &klrat,
                Some(&dest),
                true,
                30.0,
                dl,
                &dummy,
                &dummy,
            )
        };
        let mut broken = tools.clone();
        broken.zstd = tmp.join("no-such-compressor");
        assert_eq!(archive(&broken).status, "PROOF_STORAGE_FAILED");
        assert!(archive(&tools).ok);
        assert!(archive(&tools).ok, "same proof can be safely republished");
        fs::write(&dest, "previous archive").unwrap();
        assert!(!archive(&tools).ok);
        assert_eq!(fs::read_to_string(&dest).unwrap(), "previous archive");

        let clrat = tmp.join("c.lrat");
        let cr = run_solver_monitored(
            &tools,
            SolverKind::Cadical,
            &["--unsat".to_string()],
            &cnf,
            &clrat,
            2,
            10.0,
            dl,
            &dummy,
            &dummy,
            10_000_000,
        );
        assert_eq!(cr.status, SolveStatus::Unsat);
        let cv =
            verify_and_compress_lrat(&tools, &cnf, &clrat, None, false, 30.0, dl, &dummy, &dummy);
        assert!(cv.ok);
        assert_eq!(cv.raw_lrat_sha256.len(), 64);

        let _ = fs::remove_dir_all(&tmp);
    }

    #[test]
    fn test_e2e_tiny_sat_witness_and_orchestrator_cleanup() {
        let root = repo_root();
        let base_tmp = PathBuf::from("/tmp/rust_orch_scratch/test_e2e_sat");
        let _ = fs::remove_dir_all(&base_tmp);
        let run_dir = base_tmp.join("run");
        let lrat_dir = base_tmp.join("lrat");
        let witness_dir = base_tmp.join("witnesses");
        let tmp_dir = base_tmp.join("tmp");
        let base_cache = base_tmp.join("base_cache");
        let specs_cache = base_tmp.join("specs_cache");
        fs::create_dir_all(&run_dir).unwrap();
        fs::create_dir_all(&base_cache).unwrap();
        fs::create_dir_all(&specs_cache).unwrap();

        let tiny_cache = BaseCnfCache::new(root.clone(), specs_cache.clone(), base_cache.clone());
        tiny_cache.get("tiny_sat_ss2_f2_r6", 0, false).unwrap();

        let mut targets = HashMap::new();
        let split_cubes = vec![vec![1, 2], vec![1, -2], vec![-1, 2], vec![-1, -2]];
        let child_tags: Vec<String> = (0..4)
            .map(|i| format!("tiny_sat_ss2_f2_r6_b000_c{:03}", i))
            .collect();
        let split_edge = types::RecubeTreeEdge {
            parent_tag: "tiny_sat_ss2_f2_r6_b000".to_string(),
            branch_id: 0,
            rec_level: 0,
            next_level: Some(1),
            reason: Some("TEST_SPLIT".to_string()),
            used_fallback_cubes: Some(false),
            ref_tag: "tiny_sat_ss2_f2_r6_b000_ref".to_string(),
            child_tags: child_tags.clone(),
            n_cubes: 4,
            cubes: split_cubes.clone(),
            cuber: Some("test".to_string()),
            ts: None,
        };
        types::append_jsonl(
            &run_dir.join("recube_trees_tiny_sat_ss2_f2_r6.jsonl"),
            &split_edge,
        )
        .unwrap();
        let mut pending: Vec<LeafSpec> = child_tags
            .into_iter()
            .zip(split_cubes.iter().cloned())
            .map(|(tag, cube)| LeafSpec {
                target_id: "tiny_sat_ss2_f2_r6".to_string(),
                branch_id: 0,
                branch_tag: tag,
                a_orbit_idx: None,
                b_orbit_idx: None,
                assume_minimal: false,
                is_refutation: false,
                refute_cubes: Vec::new(),
                rec_level: 1,
                cube_lits: cube,
            })
            .collect();
        pending.push(LeafSpec {
            target_id: "tiny_sat_ss2_f2_r6".to_string(),
            branch_id: 0,
            branch_tag: "tiny_sat_ss2_f2_r6_b000_ref".to_string(),
            a_orbit_idx: None,
            b_orbit_idx: None,
            assume_minimal: false,
            is_refutation: true,
            refute_cubes: split_cubes,
            rec_level: 1,
            cube_lits: Vec::new(),
        });
        let tiny_ctx = tensor::build_target_context_fresh("tiny_sat_ss2_f2_r6").unwrap();
        targets.insert(
            "tiny_sat_ss2_f2_r6".to_string(),
            TargetState {
                target_id: "tiny_sat_ss2_f2_r6".to_string(),
                status: "ACTIVE".to_string(),
                q: tiny_ctx.q,
                core_rank: tiny_ctx.core_rank,
                peel_cost: tiny_ctx.peel_cost,
                implied_full_lb_if_unsat: tiny_ctx.implied_full_lb_if_unsat,
                core_dims: tiny_ctx.tc.dims.to_vec(),
                mode_perm: tiny_ctx.mode_perm.to_vec(),
                n_base_branches: tiny_ctx.branch_specs.len(),
                aut_meta: serde_json::json!({}),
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
            },
        );
        let init_state = CampaignState {
            version: 1,
            created_utc: types::utc_now_iso(),
            updated_utc: types::utc_now_iso(),
            target_order: vec!["tiny_sat_ss2_f2_r6".to_string()],
            runs_count: 0,
            cumulative_wall_sec: 0.0,
            cumulative_cpu_sec: 0.0,
            cumulative_conflicts: 0,
            final_flag: false,
            targets,
            adaptive_controller: None,
        };
        atomic_write_json(&run_dir.join("state.json"), &init_state, false).unwrap();

        let cfg = RunConfig {
            repo_root: root.clone(),
            run_dir: run_dir.clone(),
            lrat_dir,
            witness_dir: witness_dir.clone(),
            tmp_dir: tmp_dir.clone(),
            specs_cache_dir: specs_cache,
            base_cache_dir: base_cache,
            targets: vec!["tiny_sat_ss2_f2_r6".to_string()],
            workers: 4,
            max_cpu_slots: 4,
            max_verify_concurrent: 2,
            wall_budget_sec: 60.0,
            disk_min_gb: 1.0,
            ss3_timeout: 30.0,
            hard_timeout: 30.0,
            drat_trim_timeout: 60.0,
            max_raw_lrat_gb: 1.0,
            max_rec_level: 4,
            recube_depth_policy: RecubeDepthPolicy::Fixed(2),
            status_interval: 5.0,
            state_interval: 10.0,
            kg3_tight: false,
            contraction_mode: cnf::ContractionMode::Off,
            stabilizer_c0: false,
            fresh_controller: false,
            actual_recube_cost: false,
            sibling_aware_queue: false,
            horizon_ml: false,
            explore_cpu_pct: None,
            closure_telemetry: false,
            retain_all_lrat: false,
            archive_coverage_only: false,
            adaptive_binary_recube: false,
            no_timeout_shortening: false,
            adaptive_timeout_max: None,
            adaptive_raw_lrat_max_gb: None,
            retry_hard_timeouts: false,
            archive_lrat: false,
            max_lrat_archive_gb: 0.0,
            solver: "auto".to_string(),
            pin_mode: PinMode::Off,
            cuber_mode: CuberMode::Auto,
            controller_mode: ControllerMode::Active,
            controller_tier2_min_leaves: 150,
            controller_refit_every_leaves: 100,
            controller_refit_interval: 60.0,
            controller_explore_workers: 1,
            controller_warm_start: None,
            controller_arms: None,
            controller_log_decisions: false,
        };

        fs::create_dir_all(&tmp_dir).unwrap();
        let sentinel = tmp_dir.join("unrelated");
        fs::write(&sentinel, "preserve").unwrap();
        orchestrator::run_orchestrator(cfg).unwrap();
        assert_eq!(fs::read_to_string(&sentinel).unwrap(), "preserve");

        let final_state: CampaignState =
            serde_json::from_str(&fs::read_to_string(run_dir.join("state.json")).unwrap()).unwrap();
        let tm = &final_state.targets["tiny_sat_ss2_f2_r6"];
        assert_eq!(tm.status, "SAT");
        assert!(tm.pending_specs.is_empty());
        assert!(witness_dir.join("witness_tiny_sat_ss2_f2_r6.json").exists());
        let status_path = run_dir.join("status.json");
        assert!(status_path.exists(), "status.json must be written");
        let status_json: serde_json::Value =
            serde_json::from_str(&fs::read_to_string(&status_path).unwrap()).unwrap();
        assert!(status_json["ts"].is_string());
        assert_eq!(status_json["state"], "COMPLETED");
        assert!(status_json.get("host").is_none());
        assert!(
            !run_dir.join("status_history.jsonl").exists(),
            "legacy status_history.jsonl should not be written"
        );
        let leftover: Vec<_> = fs::read_dir(&tmp_dir)
            .unwrap()
            .flatten()
            .filter(|e| e.path() != sentinel)
            .collect();
        assert!(leftover.is_empty());

        let _ = fs::remove_dir_all(&base_tmp);
    }

    #[test]
    fn test_explore_only_disabled_when_small_pending() {
        let mut ctrl = AdaptiveController::new(default_test_ctrl_opts(ControllerMode::Active));
        let spec = LeafSpec {
            target_id: "kg3_f2_r12".to_string(),
            branch_id: 0,
            branch_tag: "kg3_f2_r12_b000_R5_c000".to_string(),
            a_orbit_idx: None,
            b_orbit_idx: None,
            assume_minimal: true,
            is_refutation: false,
            refute_cubes: Vec::new(),
            rec_level: 5,
            cube_lits: vec![1, -2],
        };
        let dec = types::ArmDecision {
            arm_id: "kissat_unsat".to_string(),
            solver: SolverKind::Kissat,
            extra_solver_flags: vec!["--unsat".to_string()],
            timeout_sec: 360.0,
            recube_depth: 2,
            is_explore: false,
            early_recube: false,
            expected_cpu_sec: 5.0,
            p_timeout: 0.0,
            specialist_cap_sec: None,
            handoff_arm: None,
        };
        let feat = [0.0f64; N_TOTAL_FEATURES];
        ctrl.record_outcome(
            "kg3_f2_r12",
            2,
            &spec,
            &feat,
            &dec,
            &LeafOutcome {
                status: "UNSAT".to_string(),
                solve_cpu_sec: 8.0,
                drat_trim_sec: 2.0,
                lrat_check_sec: 0.2,
                zstd_sec: 0.0,
                conflicts: 5000,
                recubed: false,
                fallback_triggered: false,
                specialist_cpu_sec: 0.0,
                n_children_spawned: 0,
            },
            None,
            None,
        );
        assert!(ctrl.sample_explore_job("kg3_f2_r12", 50, 16).is_none());
        assert!(ctrl.sample_explore_job("kg3_f2_r12", 200, 2).is_none());
        let job = ctrl.sample_explore_job("kg3_f2_r12", 200, 16);
        assert!(job.is_some());
        let (_, edec, base_cpu, base_arm, _) = job.unwrap();
        assert!(edec.is_explore);
        assert_ne!(edec.arm_id, "kissat_unsat");
        assert_eq!(base_arm, "kissat_unsat");
        assert!((edec.timeout_sec - 2.5 * base_cpu).abs() < 1e-6);
        ctrl.charge_cancelled_exploration("kg3_f2_r12", 4.);
        assert_eq!(ctrl.total_explore_cpu_sec, 4.);
        assert_eq!(ctrl.total_explore_jobs, 0);
        ctrl.explore_cpu_pct = Some(2.);
        let mut hard = LeafOutcome {
            status: "UNSAT".into(),
            solve_cpu_sec: 125.,
            drat_trim_sec: 5.,
            lrat_check_sec: 2.,
            zstd_sec: 1.,
            specialist_cpu_sec: 0.,
            conflicts: 2,
            recubed: false,
            fallback_triggered: false,
            n_children_spawned: 0,
        };
        ctrl.record_outcome(&spec.target_id, 2, &spec, &feat, &dec, &hard, None, None);
        let (_, trial, base, arm, _) = ctrl.sample_explore_job(&spec.target_id, 200, 16).unwrap();
        assert_eq!(base, 133.);
        assert_eq!(trial.solver, SolverKind::Kissat);
        hard.status = "EXPLORE_VERIFY_FAIL".into();
        ctrl.record_outcome(
            &spec.target_id,
            2,
            &spec,
            &feat,
            &trial,
            &hard,
            Some(base),
            Some(&arm),
        );
        assert_eq!(ctrl.total_explore_cpu_sec, 137.);
        assert!(Path::new("Cargo.toml").exists());
    }

    #[test]
    fn test_tier2_r2_calibration_gate_and_min_refit_leaves() {
        let mut opts = default_test_ctrl_opts(ControllerMode::Active);
        opts.tier2_min_leaves = 80;
        opts.refit_every_leaves = 100;
        opts.refit_interval_sec = 0.0; // force time interval elapsed
        let mut ctrl = AdaptiveController::new(opts);
        let bd = make_dummy_branch();

        let anchor_dec = types::ArmDecision {
            arm_id: "kissat_unsat".to_string(),
            solver: SolverKind::Kissat,
            extra_solver_flags: vec!["--unsat".to_string()],
            timeout_sec: 360.0,
            recube_depth: 2,
            is_explore: false,
            early_recube: false,
            expected_cpu_sec: 5.0,
            p_timeout: 0.0,
            specialist_cap_sec: None,
            handoff_arm: None,
        };

        // Feed 90 leaves with constant features and alternating/unpredictable labels -> val_r2 <= 0
        for i in 0..90usize {
            let spec = LeafSpec {
                target_id: "gate_f2".to_string(),
                branch_id: 0,
                branch_tag: format!("gate_f2_b000_R2_c{:03}", i),
                a_orbit_idx: None,
                b_orbit_idx: None,
                assume_minimal: true,
                is_refutation: false,
                refute_cubes: Vec::new(),
                rec_level: 2,
                cube_lits: vec![1],
            };
            let feat = [0.0f64; N_TOTAL_FEATURES];
            let cpu = if i < 72 {
                // Early distribution centered near 2s
                1.0 + (i % 5) as f64
            } else {
                // Shifted/noisy tail distribution centered near 40s -> negative out-of-sample R2
                20.0 + ((i * 17) % 50) as f64
            };
            ctrl.record_outcome(
                "gate_f2",
                2,
                &spec,
                &feat,
                &anchor_dec,
                &LeafOutcome {
                    status: "UNSAT".to_string(),
                    solve_cpu_sec: cpu,
                    drat_trim_sec: 0.0,
                    lrat_check_sec: 0.0,
                    zstd_sec: 0.0,
                    conflicts: 100,
                    recubed: i % 10 == 0,
                    fallback_triggered: false,
                    specialist_cpu_sec: 0.0,
                    n_children_spawned: if i % 10 == 0 { 4 } else { 0 },
                },
                None,
                None,
            );
        }

        // Give kissat_unsat_noelim strong paired Explore wins so Tier-1 Thompson prefers it
        let noelim_exp = types::ArmDecision {
            arm_id: "kissat_unsat_noelim".to_string(),
            solver: SolverKind::Kissat,
            extra_solver_flags: vec!["--unsat".to_string(), "--eliminate=0".to_string()],
            timeout_sec: 30.0,
            recube_depth: 2,
            is_explore: true,
            early_recube: false,
            expected_cpu_sec: 5.0,
            p_timeout: 0.0,
            specialist_cap_sec: None,
            handoff_arm: None,
        };
        let dummy_spec = LeafSpec {
            target_id: "gate_f2".to_string(),
            branch_id: 0,
            branch_tag: "gate_f2_b000_R2_c999".to_string(),
            a_orbit_idx: None,
            b_orbit_idx: None,
            assume_minimal: true,
            is_refutation: false,
            refute_cubes: Vec::new(),
            rec_level: 2,
            cube_lits: vec![1],
        };
        let feat0 = [0.0f64; N_TOTAL_FEATURES];
        for _ in 0..8 {
            ctrl.record_outcome(
                "gate_f2",
                2,
                &dummy_spec,
                &feat0,
                &noelim_exp,
                &LeafOutcome {
                    status: "UNSAT".to_string(),
                    solve_cpu_sec: 2.0,
                    drat_trim_sec: 0.0,
                    lrat_check_sec: 0.0,
                    zstd_sec: 0.0,
                    conflicts: 50,
                    recubed: false,
                    fallback_triggered: false,
                    specialist_cpu_sec: 0.0,
                    n_children_spawned: 0,
                },
                Some(10.0),
                Some("kissat_unsat"),
            );
        }

        // Initial refit triggers because base_cost_model is None
        let refit_res = ctrl.maybe_refit(false);
        assert!(refit_res.is_some());
        let tel = ctrl.telemetry_json();
        let t = &tel["targets"]["gate_f2"];
        assert!(
            t["last_val_reg_r2"].as_f64().unwrap() < controller::TIER2_R2_GATE,
            "expected r2 < 0.05, got {}",
            t["last_val_reg_r2"]
        );
        assert_eq!(t["r2_gated"], true);
        assert_eq!(t["tier_status"], "2(r2_gated)");
        assert_eq!(t["tail_gated"], true);

        // Verify decide() falls back to Tier-1 (never cadical_unsat) and keeps full hard timeout
        for _ in 0..10 {
            let (dec, _) = ctrl.decide("gate_f2", 2, &dummy_spec, &bd, &bd.bcp0, 200, "auto");
            assert_ne!(dec.arm_id, "cadical_unsat");
            assert!((dec.timeout_sec - 360.0).abs() < 1e-6);
            assert!(!dec.early_recube);
        }

        // Verify time-triggered refit does NOT fire after only 4 new leaves (requires >= 25)
        for i in 0..4usize {
            let mut sp = dummy_spec.clone();
            sp.branch_tag = format!("gate_f2_b000_R2_new_{}", i);
            ctrl.record_outcome(
                "gate_f2",
                2,
                &sp,
                &feat0,
                &anchor_dec,
                &LeafOutcome {
                    status: "UNSAT".to_string(),
                    solve_cpu_sec: 5.0,
                    drat_trim_sec: 0.0,
                    lrat_check_sec: 0.0,
                    zstd_sec: 0.0,
                    conflicts: 50,
                    recubed: false,
                    fallback_triggered: false,
                    specialist_cpu_sec: 0.0,
                    n_children_spawned: 0,
                },
                None,
                None,
            );
        }
        assert!(
            ctrl.maybe_refit(false).is_none(),
            "Refit must not trigger after only 4 new leaves"
        );
    }

    #[test]
    fn test_f2_cadical_specialist_guard_and_label_cleaning() {
        let mut opts = default_test_ctrl_opts(ControllerMode::Active);
        opts.tier2_min_leaves = 80;
        let mut ctrl = AdaptiveController::new(opts);
        let bd = make_dummy_branch();

        let anchor_dec = types::ArmDecision {
            arm_id: "kissat_unsat".to_string(),
            solver: SolverKind::Kissat,
            extra_solver_flags: vec!["--unsat".to_string()],
            timeout_sec: 360.0,
            recube_depth: 2,
            is_explore: false,
            early_recube: false,
            expected_cpu_sec: 5.0,
            p_timeout: 0.0,
            specialist_cap_sec: None,
            handoff_arm: None,
        };

        // Feed 140 leaves with a clean monotonic relationship between cube length (spec.cube_lits)
        // and CPU cost: short cube (1 lit) -> 40s (hard), longer cube (4 lits) -> 0.8s (fast).
        for i in 0..140usize {
            let is_fast = i % 2 == 0;
            let lits = if is_fast { vec![1, 2, 3, 4] } else { vec![1] };
            let spec = LeafSpec {
                target_id: "spec_f2".to_string(),
                branch_id: 0,
                branch_tag: format!("spec_f2_b000_R2_c{:03}", i),
                a_orbit_idx: None,
                b_orbit_idx: None,
                assume_minimal: true,
                is_refutation: false,
                refute_cubes: Vec::new(),
                rec_level: 2,
                cube_lits: lits,
            };
            let (_, feat) = ctrl.decide("spec_f2", 2, &spec, &bd, &bd.bcp0, 200, "auto");
            let cpu = if is_fast { 0.8 } else { 40.0 };
            ctrl.record_outcome(
                "spec_f2",
                2,
                &spec,
                &feat,
                &anchor_dec,
                &LeafOutcome {
                    status: "UNSAT".to_string(),
                    solve_cpu_sec: cpu,
                    drat_trim_sec: 0.0,
                    lrat_check_sec: 0.0,
                    zstd_sec: 0.0,
                    conflicts: 100,
                    recubed: false,
                    fallback_triggered: false,
                    specialist_cpu_sec: 0.0,
                    n_children_spawned: 0,
                },
                None,
                None,
            );
        }

        // Inject a 71.67s F2 cadical_unsat blow-up on a fast leaf; label cleaning must exclude it!
        let fast_spec = LeafSpec {
            target_id: "spec_f2".to_string(),
            branch_id: 0,
            branch_tag: "spec_f2_b000_R2_fast_probe".to_string(),
            a_orbit_idx: None,
            b_orbit_idx: None,
            assume_minimal: true,
            is_refutation: false,
            refute_cubes: Vec::new(),
            rec_level: 2,
            cube_lits: vec![1, 2, 3, 4],
        };
        let hard_spec = LeafSpec {
            branch_tag: "spec_f2_b000_R2_hard_probe".to_string(),
            cube_lits: vec![1],
            ..fast_spec.clone()
        };
        let (_, fast_feat) = ctrl.decide("spec_f2", 2, &fast_spec, &bd, &bd.bcp0, 200, "auto");
        let cad_exploit_dec = types::ArmDecision {
            arm_id: "cadical_unsat".to_string(),
            solver: SolverKind::Cadical,
            extra_solver_flags: vec!["--unsat".to_string()],
            timeout_sec: 360.0,
            recube_depth: 2,
            is_explore: false,
            early_recube: false,
            expected_cpu_sec: 1.0,
            p_timeout: 0.0,
            specialist_cap_sec: None,
            handoff_arm: None,
        };
        ctrl.record_outcome(
            "spec_f2",
            2,
            &fast_spec,
            &fast_feat,
            &cad_exploit_dec,
            &LeafOutcome {
                status: "UNSAT".to_string(),
                solve_cpu_sec: 71.67,
                drat_trim_sec: 0.0,
                lrat_check_sec: 0.0,
                zstd_sec: 0.0,
                conflicts: 50000,
                recubed: false,
                fallback_triggered: false,
                specialist_cpu_sec: 0.0,
                n_children_spawned: 0,
            },
            None,
            None,
        );

        // Give cadical_unsat a positive paired Explore reward on fast leaves so it wins whenever allowed
        let cad_exp_dec = types::ArmDecision {
            is_explore: true,
            ..cad_exploit_dec
        };
        for _ in 0..6 {
            ctrl.record_outcome(
                "spec_f2",
                2,
                &fast_spec,
                &fast_feat,
                &cad_exp_dec,
                &LeafOutcome {
                    status: "UNSAT".to_string(),
                    solve_cpu_sec: 0.4,
                    drat_trim_sec: 0.0,
                    lrat_check_sec: 0.0,
                    zstd_sec: 0.0,
                    conflicts: 20,
                    recubed: false,
                    fallback_triggered: false,
                    specialist_cpu_sec: 0.0,
                    n_children_spawned: 0,
                },
                Some(1.0),
                Some("kissat_unsat"),
            );
        }

        assert!(ctrl.maybe_refit(true).is_some());
        let r2 = ctrl.telemetry_json()["targets"]["spec_f2"]["last_val_reg_r2"]
            .as_f64()
            .unwrap();
        assert!(
            r2 >= controller::F2_CADICAL_R2_MIN,
            "Clean regressor should achieve R2 >= 0.15 even after 71.67s cadical blow-up, got {}",
            r2
        );

        // 1) Calibrated (r2 >= 0.15) + fast leaf (pred_cpu <= 25.0s) -> cadical_unsat ALLOWED
        //    with tight specialist cap in [15, 25]s and Kissat handoff arm!
        let (dec_fast, _) = ctrl.decide("spec_f2", 2, &fast_spec, &bd, &bd.bcp0, 200, "auto");
        assert!(
            dec_fast.expected_cpu_sec <= controller::F2_CADICAL_MAX_PRED_CPU,
            "expected fast pred_cpu <= 25.0s, got {}",
            dec_fast.expected_cpu_sec
        );
        assert_eq!(dec_fast.arm_id, "cadical_unsat");
        let cap = dec_fast
            .specialist_cap_sec
            .expect("F2 cadical_unsat specialist must set specialist_cap_sec");
        assert!(
            (15.0..=25.0).contains(&cap),
            "expected specialist cap in [15, 25]s, got {}",
            cap
        );
        let ho = dec_fast
            .handoff_arm
            .as_ref()
            .expect("F2 cadical_unsat specialist must set Kissat handoff_arm");
        assert_eq!(ho.solver, SolverKind::Kissat);

        // Verify record_specialist_handoff logs honestly without incrementing fallback_runs
        ctrl.record_specialist_handoff(
            "spec_f2",
            2,
            &fast_spec,
            "cadical_unsat",
            &ho.arm_id,
            dec_fast.expected_cpu_sec,
            cap,
            cap,
            8.0,
            "UNSAT",
        );
        let cad_tel = &ctrl.telemetry_json()["targets"]["spec_f2"]["arms"]["cadical_unsat"];
        assert_eq!(cad_tel["fallback_runs"], 0);
        assert_eq!(cad_tel["demoted"], false);

        // 2) Calibrated (r2 >= 0.15) + medium/hard leaf (pred_cpu > 25.0s) -> cadical_unsat BLOCKED
        let (dec_hard, _) = ctrl.decide("spec_f2", 2, &hard_spec, &bd, &bd.bcp0, 200, "auto");
        assert!(
            dec_hard.expected_cpu_sec > controller::F2_CADICAL_MAX_PRED_CPU,
            "expected hard pred_cpu > 25.0s, got {}",
            dec_hard.expected_cpu_sec
        );
        assert_ne!(dec_hard.arm_id, "cadical_unsat");

        // 3) Weak calibration (0.05 <= r2 < 0.15) -> cadical_unsat BLOCKED even on fast leaves!
        ctrl.set_test_calibration_metrics("spec_f2", 0.10, 0.70);
        let (dec_fast_low_r2, _) =
            ctrl.decide("spec_f2", 2, &fast_spec, &bd, &bd.bcp0, 200, "auto");
        assert_ne!(
            dec_fast_low_r2.arm_id, "cadical_unsat",
            "cadical_unsat must be blocked on F2 when reg_r2 < 0.15"
        );
    }

    #[test]
    fn test_resume_state_backward_compat_and_rehydration() {
        let root = repo_root();
        let tmp = PathBuf::from("/tmp/rust_orch_scratch/test_resume_rehydrate");
        let _ = fs::remove_dir_all(&tmp);
        fs::create_dir_all(&tmp).unwrap();

        // Simulate legacy state.json (missing newer optional controller fields)
        let legacy_state_json = serde_json::json!({
            "version": 1,
            "created_utc": "2026-12-07T20:00:00Z",
            "updated_utc": "2026-12-07T21:00:00Z",
            "target_order": ["kg3_f2_r12"],
            "runs_count": 1,
            "cumulative_wall_sec": 1200.0,
            "cumulative_cpu_sec": 8000.0,
            "cumulative_conflicts": 100000,
            "final": false,
            "targets": {},
            "adaptive_controller": {
                "version": 1,
                "total_explore_cpu_sec": 42.5,
                "total_explore_jobs": 5,
                "guardrail_demotions": 1,
                "targets": {
                    "kg3_f2_r12": {
                        "q": 2,
                        "exploit_leaves_done": 180,
                        "avg_child_cpu": 6.5,
                        "arm_stats": {
                            "kissat_unsat_noelim": {
                                "arm_id": "kissat_unsat_noelim",
                                "total_runs": 20,
                                "exploit_runs": 15,
                                "explore_runs": 5,
                                "paired_wins": 4,
                                "paired_total": 5,
                                "disc_n": 10.0,
                                "disc_sum_r": 2.0
                            }
                        }
                    }
                }
            }
        });

        let parsed: CampaignState = serde_json::from_value(legacy_state_json).unwrap();
        let mut opts = default_test_ctrl_opts(ControllerMode::Active);
        opts.tier2_min_leaves = 100;
        let mut ctrl = AdaptiveController::new(opts);
        ctrl.load_state_json(parsed.adaptive_controller.as_ref().unwrap());
        assert_eq!(ctrl.total_explore_jobs, 5);
        assert_eq!(ctrl.guardrail_demotions, 1);
        assert_eq!(
            ctrl.telemetry_json()["targets"]["kg3_f2_r12"]["exploit_leaves_done"],
            180
        );

        // Copy first 160 lines of existing verified_kg3_f2_r12.jsonl into temp run_dir
        let src_ver =
            root.join("runs/2026-12-07-overnight-frontier-campaign/verified_kg3_f2_r12.jsonl");
        let lines: Vec<String> = fs::read_to_string(&src_ver)
            .unwrap()
            .lines()
            .take(160)
            .map(|s| s.to_string())
            .collect();
        fs::write(
            tmp.join("verified_kg3_f2_r12.jsonl"),
            lines.join("\n") + "\n",
        )
        .unwrap();

        let specs_cache =
            root.join("runs/2026-12-07-overnight-frontier-campaign/target_specs_cache");
        let base_cache = tmp.join("base_cache");
        let cache = BaseCnfCache::new(root.clone(), specs_cache, base_cache);
        let mut qs = HashMap::new();
        qs.insert("kg3_f2_r12".to_string(), 2u32);

        let n_re = ctrl
            .rehydrate_from_run_dir(&tmp, &["kg3_f2_r12".to_string()], &qs, &cache)
            .unwrap();
        assert!(n_re >= 100, "rehydrated={}", n_re);

        let tel = ctrl.telemetry_json();
        let t = &tel["targets"]["kg3_f2_r12"];
        assert_eq!(t["tier"], 2);
        assert!(t["refit_count"].as_u64().unwrap() >= 1);
        // No split log in this fixture. A cold window would report 1.5.
        assert_eq!(t["effective_branching_factor"], 0.0);
        // Must NOT double-count exploit_leaves_done (was 180, rehydrated <= 160 -> stays 180)
        assert_eq!(t["exploit_leaves_done"], 180);

        let _ = fs::remove_dir_all(&tmp);
    }

    #[test]
    fn test_max_rec_level_default_for_depth2_and_auto() {
        assert_eq!(resolve_max_rec_level(None, RecubeDepthPolicy::Auto), 24);
        assert_eq!(resolve_max_rec_level(None, RecubeDepthPolicy::Fixed(2)), 24);
        assert_eq!(resolve_max_rec_level(None, RecubeDepthPolicy::Fixed(3)), 12);
        assert_eq!(resolve_max_rec_level(None, RecubeDepthPolicy::Fixed(4)), 12);
        assert_eq!(resolve_max_rec_level(Some(16), RecubeDepthPolicy::Auto), 16);
        assert_eq!(
            resolve_max_rec_level(Some(30), RecubeDepthPolicy::Fixed(2)),
            30
        );
    }

    #[test]
    fn test_cooldown_demotion_probation_revival_and_resume_clear() {
        let mut opts = default_test_ctrl_opts(ControllerMode::Active);
        opts.allowed_arms = Some(vec![
            "kissat_unsat_smallproof".to_string(),
            "kissat_unsat".to_string(),
        ]);
        let mut ctrl = AdaptiveController::new(opts);

        let anchor_dec = types::ArmDecision {
            arm_id: "kissat_unsat_smallproof".to_string(),
            solver: SolverKind::Kissat,
            extra_solver_flags: vec![
                "--unsat".to_string(),
                "--vivifyeffort=250".to_string(),
                "--reduceint=500".to_string(),
            ],
            timeout_sec: 360.0,
            recube_depth: 2,
            is_explore: false,
            early_recube: false,
            expected_cpu_sec: 10.0,
            p_timeout: 0.0,
            specialist_cap_sec: None,
            handoff_arm: None,
        };
        let sp_exp = types::ArmDecision {
            arm_id: "kissat_unsat".to_string(),
            solver: SolverKind::Kissat,
            extra_solver_flags: vec!["--unsat".to_string()],
            timeout_sec: 30.0,
            recube_depth: 2,
            is_explore: true,
            early_recube: false,
            expected_cpu_sec: 10.0,
            p_timeout: 0.0,
            specialist_cap_sec: None,
            handoff_arm: None,
        };
        let feat = [0.0f64; N_TOTAL_FEATURES];
        let spec_lvl5 = LeafSpec {
            target_id: "cool_f2".to_string(),
            branch_id: 0,
            branch_tag: "cool_f2_b000_R5_c000".to_string(),
            a_orbit_idx: None,
            b_orbit_idx: None,
            assume_minimal: true,
            is_refutation: false,
            refute_cubes: Vec::new(),
            rec_level: 5,
            cube_lits: vec![1],
        };

        // 1) 20 mild negative probes (-0.06) MUST NOT trigger demotion (needs >=30 & <-0.10)
        for _ in 0..20 {
            ctrl.record_outcome(
                "cool_f2",
                2,
                &spec_lvl5,
                &feat,
                &sp_exp,
                &LeafOutcome {
                    status: "UNSAT".to_string(),
                    solve_cpu_sec: 10.65,
                    drat_trim_sec: 0.0,
                    lrat_check_sec: 0.0,
                    zstd_sec: 0.0,
                    conflicts: 100,
                    recubed: false,
                    fallback_triggered: false,
                    specialist_cpu_sec: 0.0,
                    n_children_spawned: 0,
                },
                Some(10.0),
                Some("kissat_unsat_smallproof"),
            );
        }
        assert_eq!(
            ctrl.telemetry_json()["targets"]["cool_f2"]["arms"]["kissat_unsat"]["demoted"],
            false
        );

        // 2) 30 statistically negative probes (~ -0.35) DO trigger temporary cooldown
        for _ in 0..30 {
            ctrl.record_outcome(
                "cool_f2",
                2,
                &spec_lvl5,
                &feat,
                &sp_exp,
                &LeafOutcome {
                    status: "UNSAT".to_string(),
                    solve_cpu_sec: 14.2,
                    drat_trim_sec: 0.0,
                    lrat_check_sec: 0.0,
                    zstd_sec: 0.0,
                    conflicts: 100,
                    recubed: false,
                    fallback_triggered: false,
                    specialist_cpu_sec: 0.0,
                    n_children_spawned: 0,
                },
                Some(10.0),
                Some("kissat_unsat_smallproof"),
            );
        }
        let sp_tel = &ctrl.telemetry_json()["targets"]["cool_f2"]["arms"]["kissat_unsat"];
        assert_eq!(sp_tel["demoted"], true);
        assert_eq!(sp_tel["demote_is_fallback"], false);

        // Before cooldown expires (only 1 exploit leaf), sample_explore_job returns None
        ctrl.record_outcome(
            "cool_f2",
            2,
            &spec_lvl5,
            &feat,
            &anchor_dec,
            &LeafOutcome {
                status: "UNSAT".to_string(),
                solve_cpu_sec: 10.0,
                drat_trim_sec: 0.0,
                lrat_check_sec: 0.0,
                zstd_sec: 0.0,
                conflicts: 100,
                recubed: false,
                fallback_triggered: false,
                specialist_cpu_sec: 0.0,
                n_children_spawned: 0,
            },
            None,
            None,
        );
        assert!(ctrl.sample_explore_job("cool_f2", 200, 8).is_none());

        // 3) Advance 200 exploit leaves -> cooldown expires -> Explore runs probation probes -> REVIVED!
        for i in 0..200 {
            let mut sp = spec_lvl5.clone();
            sp.branch_tag = format!("cool_f2_b000_R5_c{:03}", i + 1);
            ctrl.record_outcome(
                "cool_f2",
                2,
                &sp,
                &feat,
                &anchor_dec,
                &LeafOutcome {
                    status: "UNSAT".to_string(),
                    solve_cpu_sec: 10.0,
                    drat_trim_sec: 0.0,
                    lrat_check_sec: 0.0,
                    zstd_sec: 0.0,
                    conflicts: 100,
                    recubed: false,
                    fallback_triggered: false,
                    specialist_cpu_sec: 0.0,
                    n_children_spawned: 0,
                },
                None,
                None,
            );
        }
        for _ in 0..2 {
            let job = ctrl
                .sample_explore_job("cool_f2", 200, 8)
                .expect("Cooled-down arm should be picked for Explore probation after 200 leaves");
            assert_eq!(job.1.arm_id, "kissat_unsat");
            ctrl.record_outcome(
                "cool_f2",
                2,
                &job.0,
                &job.4,
                &job.1,
                &LeafOutcome {
                    status: "UNSAT".to_string(),
                    solve_cpu_sec: 6.0,
                    drat_trim_sec: 0.0,
                    lrat_check_sec: 0.0,
                    zstd_sec: 0.0,
                    conflicts: 80,
                    recubed: false,
                    fallback_triggered: false,
                    specialist_cpu_sec: 0.0,
                    n_children_spawned: 0,
                },
                Some(job.2),
                Some(&job.3),
            );
        }
        assert_eq!(
            ctrl.telemetry_json()["targets"]["cool_f2"]["arms"]["kissat_unsat"]["demoted"],
            false,
            "Arm should automatically revive after positive probation probes"
        );

        // 4) On resume via load_state_json, legacy non-fallback demotion is cleared while fallback demotion stays
        let legacy_snap = serde_json::json!({
            "version": 1,
            "targets": {
                "kg3_f2_r12": {
                    "q": 2,
                    "exploit_leaves_done": 1605,
                    "avg_child_cpu": 50.0,
                    "arm_stats": {
                        "kissat_unsat_smallproof": {
                            "arm_id": "kissat_unsat_smallproof",
                            "demoted": true,
                            "demote_reason": "neg_paired_log_r=-0.0517(n=20)",
                            "fallback_runs": 0,
                            "total_runs": 886,
                            "paired_wins": 223,
                            "paired_total": 309
                        },
                        "kissat_unsat_noelim": {
                            "arm_id": "kissat_unsat_noelim",
                            "demoted": true,
                            "demote_reason": "fallback_rate=100.0%(3/3)",
                            "fallback_runs": 3,
                            "total_runs": 3
                        }
                    }
                }
            }
        });
        let mut ctrl_resumed =
            AdaptiveController::new(default_test_ctrl_opts(ControllerMode::Active));
        ctrl_resumed.load_state_json(&legacy_snap);
        let r_arms = &ctrl_resumed.telemetry_json()["targets"]["kg3_f2_r12"]["arms"];
        assert_eq!(
            r_arms["kissat_unsat_smallproof"]["demoted"], false,
            "Legacy non-fallback demotion must be cleared on resume"
        );
        assert_eq!(
            r_arms["kissat_unsat_noelim"]["demoted"], true,
            "Soundness fallback demotion must remain banned on resume"
        );
    }

    #[test]
    fn test_primary_factor_vars_match_python_encoder() {
        let root = repo_root();
        let specs_cache =
            root.join("runs/2026-12-07-overnight-frontier-campaign/target_specs_cache");
        let tmp_base = std::env::temp_dir().join(format!(
            "frontier_orch_factor_vars_test_{}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&tmp_base);
        let cache = BaseCnfCache::new(root.clone(), specs_cache.clone(), tmp_base.clone());

        for target_id in ["kt4_d1_f2_r11", "kg3_f2_r12", "ss3_f2_r10"] {
            let bd = cache
                .get(target_id, 0, true)
                .unwrap_or_else(|e| panic!("Failed loading {} b0: {}", target_id, e));

            // Cross-check directly against code/sat_tensor_rank.py's encode_f2_rank (A_vars, B_vars, C_vars)
            let py_code = r#"
import json, sys
from pathlib import Path
repo = Path(sys.argv[1])
tid = sys.argv[2]
cache_dir = Path(sys.argv[3])
sys.path.insert(0, str(repo / "code"))
sys.path.insert(0, str(repo / "tools"))
from overnight_frontier_orchestrator import load_or_build_target_context
from sat_tensor_rank import encode_f2_rank

ctx = load_or_build_target_context(tid, cache_dir)
sp = ctx.branch_specs[0]
lex_start = 1 if (sp.get("fixed_A0") is not None or sp.get("fixed_B0") is not None) else 0
enc = encode_f2_rank(
    ctx.Tc, ctx.core_rank, assume_minimal=True,
    fixed_A0=sp.get("fixed_A0"), fixed_B0=sp.get("fixed_B0"),
    forbidden_A_vecs=sp.get("forbidden_A_vecs") or [],
    forbidden_B_vecs=sp.get("forbidden_B_vecs") or [],
    lex_start_col=lex_start, mode_perm=ctx.mode_perm,
)
fvars = sorted({int(v) for mat in (enc.A_vars, enc.B_vars, enc.C_vars) for row in mat for v in row})
dA, dB, dC = enc.dims_abc
print(json.dumps({"factor_vars": fvars, "expected_len": (dA + dB + dC) * enc.rank, "n_vars": int(enc.cnf.n_vars)}))
"#;
            let out = std::process::Command::new("python3")
                .arg("-c")
                .arg(py_code)
                .arg(&root)
                .arg(target_id)
                .arg(&specs_cache)
                .output()
                .expect("Failed invoking python3 for sat_tensor_rank verification");
            assert!(
                out.status.success(),
                "Python verification failed for {}: {}",
                target_id,
                String::from_utf8_lossy(&out.stderr)
            );
            let val: serde_json::Value =
                serde_json::from_slice(&out.stdout).expect("Invalid JSON from Python check");
            let py_fvars: Vec<usize> = val["factor_vars"]
                .as_array()
                .unwrap()
                .iter()
                .map(|x| x.as_u64().unwrap() as usize)
                .collect();
            let expected_len = val["expected_len"].as_u64().unwrap() as usize;
            let py_nvars = val["n_vars"].as_u64().unwrap() as usize;

            assert_eq!(bd.meta.n_vars, py_nvars, "n_vars mismatch on {}", target_id);
            assert_eq!(
                bd.primary_factor_vars.len(),
                expected_len,
                "primary_factor_vars count mismatch on {}",
                target_id
            );
            assert_eq!(
                bd.primary_factor_vars, py_fvars,
                "Exact primary_factor_vars mismatch vs code/sat_tensor_rank.py on {}",
                target_id
            );
            // Verify contiguous 1..=expected_len and strictly no P/Aux vars leaked in
            for &v in &bd.primary_factor_vars {
                let k = bd.var_info[v].kind;
                assert!(
                    (1..=3).contains(&k),
                    "Non-factor var {} in {}",
                    v,
                    target_id
                );
            }
        }
        let _ = fs::remove_dir_all(&tmp_base);
    }

    #[test]
    fn test_factor_lookahead_cuber_algorithm_and_fallbacks() {
        // 1) Synthetic CNF where primary factor vars {1, 2, 3} drive strong binary propagation
        //    while aux vars {4, 5, 6} are downstream Tseitin vars.
        let body = b"-1 4 0\n-1 5 0\n1 -4 0\n1 -6 0\n-2 5 0\n-2 6 0\n2 -5 0\n-3 4 0\n3 6 0\n";
        let eng = Bcp0Engine::from_dimacs_body(6, body);
        let fvars = vec![1usize, 2, 3];
        let cubes = eng
            .factor_lookahead_cubes(&[], &fvars, 2)
            .expect("Expected valid depth-2 factor lookahead cubes");
        assert!(cubes.len() >= 2 && cubes.len() <= 4);
        for c in &cubes {
            assert!(!c.is_empty());
            for &lit in c {
                assert!(
                    fvars.contains(&(lit.unsigned_abs() as usize)),
                    "Cube literal {} must be a primary factor var",
                    lit
                );
            }
        }

        // 2) Fallback when insufficient unassigned factor vars remain (< depth.max(2))
        assert!(eng.factor_lookahead_cubes(&[1, 2], &fvars, 2).is_none());

        // 3) Fallback when no non-trivial propagation occurs (pure independent long clauses)
        let trivial_body = b"1 2 3 4 0\n-1 -2 -3 -4 0\n";
        let trivial_eng = Bcp0Engine::from_dimacs_body(4, trivial_body);
        assert!(trivial_eng
            .factor_lookahead_cubes(&[], &[1, 2, 3], 2)
            .is_none());

        // 4) Real kt4_d1_f2_r11 branch: verify Auto uses factor_lookahead on q=2, MarchCu on q=3,
        //    and all cubes cover only primary factor vars AND refutation tautology is UNSAT.
        let root = repo_root();
        let specs_cache =
            root.join("runs/2026-12-07-overnight-frontier-campaign/target_specs_cache");
        let tmp_dir =
            std::env::temp_dir().join(format!("frontier_orch_fcuber_test_{}", std::process::id()));
        let _ = fs::remove_dir_all(&tmp_dir);
        fs::create_dir_all(&tmp_dir).unwrap();
        let cache = BaseCnfCache::new(root.clone(), specs_cache, tmp_dir.join("base"));
        let bd = cache.get("kt4_d1_f2_r11", 0, true).unwrap();
        let tools = ToolPaths::from_repo_root(&root);
        let cnf_p = tmp_dir.join("leaf.cnf");
        let cubes_p = tmp_dir.join("leaf.cubes");
        bd.write_leaf_cnf(&cnf_p, &[], &[]).unwrap();

        let (cubes_auto, label_auto, used_fb, _) = orchestrator::select_recube_cubes(
            &tools,
            &bd,
            &bd.bcp0,
            None,
            CuberMode::Auto,
            2,
            &[],
            2,
            &cnf_p,
            &cubes_p,
        );
        assert_eq!(label_auto, "factor_lookahead");
        assert!(!used_fb);
        assert!(cubes_auto.len() >= 2 && cubes_auto.len() <= 4);
        let fset: std::collections::HashSet<usize> =
            bd.primary_factor_vars.iter().copied().collect();
        for c in &cubes_auto {
            for &lit in c {
                assert!(
                    fset.contains(&(lit.unsigned_abs() as usize)),
                    "kt4 cube lit {} is not a primary factor var",
                    lit
                );
            }
        }

        // Verify refutation tautology CNF (base + negated cubes) is UNSAT + lrat-check VERIFIED
        let ref_cnf = tmp_dir.join("ref.cnf");
        let ref_lrat = tmp_dir.join("ref.lrat");
        let ref_extra: Vec<Vec<i32>> = cubes_auto
            .iter()
            .map(|c| c.iter().map(|&l| -l).collect())
            .collect();
        let (nv_ref, _) = bd.write_leaf_cnf(&ref_cnf, &[], &ref_extra).unwrap();
        let dummy = AtomicBool::new(false);
        let dl = Instant::now() + Duration::from_secs(30);
        let raw = run_solver_monitored(
            &tools,
            SolverKind::Cadical,
            &["--unsat".to_string()],
            &ref_cnf,
            &ref_lrat,
            nv_ref,
            20.0,
            dl,
            &dummy,
            &dummy,
            0,
        );
        assert_eq!(
            raw.status,
            SolveStatus::Unsat,
            "Refutation tautology must be UNSAT"
        );
        let ver = verify_and_compress_lrat(
            &tools, &ref_cnf, &ref_lrat, None, false, 20.0, dl, &dummy, &dummy,
        );
        assert!(ver.ok, "Refutation LRAT must pass lrat-check");

        // Auto on q=3 without contraction encoding must use march_cu
        let (cubes_q3, label_q3, _, _) = orchestrator::select_recube_cubes(
            &tools,
            &bd,
            &bd.bcp0,
            None,
            CuberMode::Auto,
            3,
            &[],
            2,
            &cnf_p,
            &cubes_p,
        );
        assert_eq!(label_q3, "march_cu");
        assert!(cubes_q3.len() >= 2);

        // Explicit MarchCu mode on q=2 must use march_cu
        let (_, label_mc, _, _) = orchestrator::select_recube_cubes(
            &tools,
            &bd,
            &bd.bcp0,
            None,
            CuberMode::MarchCu,
            2,
            &[],
            2,
            &cnf_p,
            &cubes_p,
        );
        assert_eq!(label_mc, "march_cu");

        let _ = fs::remove_dir_all(&tmp_dir);
    }

    /// Every assignment of the cube variables satisfies exactly one cube (a partition).
    fn assert_cube_partition(cubes: &[Vec<i32>]) {
        let mut vars: Vec<i32> = cubes.iter().flatten().map(|l| l.abs()).collect();
        vars.sort_unstable();
        vars.dedup();
        assert!(vars.len() <= 16);
        for mask in 0u32..(1u32 << vars.len()) {
            let val = |v: i32| mask >> vars.iter().position(|&x| x == v).unwrap() & 1 == 1;
            let hits = cubes
                .iter()
                .filter(|c| c.iter().all(|&l| val(l.abs()) == (l > 0)))
                .count();
            assert_eq!(
                hits, 1,
                "cubes {:?} are not a partition (mask {:b})",
                cubes, mask
            );
        }
    }

    #[test]
    fn test_factor_lookahead_2ply_cuber_pruning_fallbacks_and_lrat() {
        // 1) Same synthetic CNF as the v1 test: a valid d=2 partition over factor vars only.
        let body = b"-1 4 0\n-1 5 0\n1 -4 0\n1 -6 0\n-2 5 0\n-2 6 0\n2 -5 0\n-3 4 0\n3 6 0\n";
        let eng = Bcp0Engine::from_dimacs_body(6, body);
        let fvars = vec![1usize, 2, 3];
        let cubes = eng
            .factor_lookahead_2ply_cubes(&[], &fvars, 2)
            .expect("expected a 2-ply split");
        assert!(cubes.len() >= 2 && cubes.len() <= 4, "{:?}", cubes);
        assert!(cubes.iter().all(|c| !c.is_empty() && c.len() <= 2));
        assert!(cubes
            .iter()
            .flatten()
            .all(|l| fvars.contains(&(l.unsigned_abs() as usize))));
        assert_cube_partition(&cubes);
        let binary = eng.factor_lookahead_2ply_cubes(&[], &fvars, 1).unwrap();
        assert_eq!(binary.len(), 2);
        assert!(binary.iter().all(|c| c.len() == 1));
        let again = eng.factor_lookahead_2ply_cubes(&[], &fvars, 2).unwrap();
        assert_eq!(cubes, again, "deterministic");

        // 2) Failed-literal pruning: (1 AND 2) is refuted by BCP (second ply), 3 = true fails at
        //    the first ply. Refuted cubes are kept (closed), so the split still partitions.
        let body_fl = b"-1 -2 5 0\n-1 -2 -5 0\n-1 6 0\n-1 7 0\n1 8 0\n-2 9 0\n2 6 0\n-3 10 0\n-3 -10 0\n4 7 0\n";
        let eng_fl = Bcp0Engine::from_dimacs_body(10, body_fl);
        let fv = vec![1usize, 2, 3, 4];
        let cubes_fl = eng_fl.factor_lookahead_2ply_cubes(&[], &fv, 2).unwrap();
        assert_cube_partition(&cubes_fl);
        let closed: Vec<&Vec<i32>> = cubes_fl
            .iter()
            .filter(|c| eng_fl.probe(c).conflict > 0.5)
            .collect();
        assert!(
            !closed.is_empty(),
            "a failed literal must yield a closed cube: {:?}",
            cubes_fl
        );
        //    Both signs of 4 fail under parent: the parent itself is refuted (same as v1).
        let body_both = b"-4 11 0\n-4 -11 0\n4 12 0\n4 -12 0\n-1 2 0\n";
        let eng_both = Bcp0Engine::from_dimacs_body(12, body_both);
        let c_both = eng_both
            .factor_lookahead_2ply_cubes(&[], &[1, 2, 4], 2)
            .unwrap();
        assert_eq!(c_both, vec![vec![-4], vec![4]]);

        // 3) march_cu fallbacks (None): too few free factor vars, trivial propagation, parent conflict.
        assert!(eng
            .factor_lookahead_2ply_cubes(&[1, 2], &fvars, 2)
            .is_none());
        let trivial = Bcp0Engine::from_dimacs_body(4, b"1 2 3 4 0\n-1 -2 -3 -4 0\n");
        assert!(trivial
            .factor_lookahead_2ply_cubes(&[], &[1, 2, 3], 2)
            .is_none());
        assert!(eng_fl
            .factor_lookahead_2ply_cubes(&[1, 2], &fv, 2)
            .is_none());
        assert!(eng.factor_lookahead_2ply_cubes(&[], &[], 2).is_none());

        // 4) Real kt4_d1_f2_r11 branch: opt-in mode labels its splits, Auto stays on v1, the
        //    split partitions the parent, and the refutation tautology passes lrat-check.
        let root = repo_root();
        let specs_cache =
            root.join("runs/2026-12-07-overnight-frontier-campaign/target_specs_cache");
        let tmp_dir =
            std::env::temp_dir().join(format!("frontier_orch_fl2_test_{}", std::process::id()));
        let _ = fs::remove_dir_all(&tmp_dir);
        fs::create_dir_all(&tmp_dir).unwrap();
        let cache = BaseCnfCache::new(root.clone(), specs_cache, tmp_dir.join("base"));
        let bd = cache.get("kt4_d1_f2_r11", 0, true).unwrap();
        let tools = ToolPaths::from_repo_root(&root);
        let cnf_p = tmp_dir.join("leaf.cnf");
        let cubes_p = tmp_dir.join("leaf.cubes");
        bd.write_leaf_cnf(&cnf_p, &[], &[]).unwrap();

        let (c_auto, l_auto, _, _) = orchestrator::select_recube_cubes(
            &tools,
            &bd,
            &bd.bcp0,
            None,
            CuberMode::Auto,
            2,
            &[],
            2,
            &cnf_p,
            &cubes_p,
        );
        assert_eq!(l_auto, "factor_lookahead", "Auto must keep v1");
        let (c2, l2, fb2, sec2) = orchestrator::select_recube_cubes(
            &tools,
            &bd,
            &bd.bcp0,
            None,
            CuberMode::FactorLookahead2Ply,
            2,
            &[],
            2,
            &cnf_p,
            &cubes_p,
        );
        assert_eq!(l2, "factor_lookahead_2ply");
        assert!(!fb2);
        assert!(c2.len() >= 2 && c2.len() <= 4, "{:?}", c2);
        let fset: std::collections::HashSet<usize> =
            bd.primary_factor_vars.iter().copied().collect();
        assert!(c2
            .iter()
            .flatten()
            .all(|l| fset.contains(&(l.unsigned_abs() as usize))));
        assert_cube_partition(&c2);

        assert!(!c_auto.is_empty());
        // Timing down a path of open (not BCP-refuted) cubes, like a real recube chain.
        let mut parent: Vec<i32> = Vec::new();
        let mut timings = vec![format!("L0={:.2}ms", sec2 * 1000.0)];
        for lvl in 1..=6 {
            let split = bd
                .bcp0
                .factor_lookahead_2ply_cubes(&parent, &bd.primary_factor_vars, 2);
            let Some(cs) = split else { break };
            let Some(open) = cs.iter().find(|c| {
                let mut lits = parent.clone();
                lits.extend_from_slice(c);
                bd.bcp0.probe(&lits).conflict < 0.5
            }) else {
                break;
            };
            parent.extend_from_slice(open);
            let t = Instant::now();
            let next = bd
                .bcp0
                .factor_lookahead_2ply_cubes(&parent, &bd.primary_factor_vars, 2);
            timings.push(format!(
                "L{}={:.2}ms",
                lvl,
                t.elapsed().as_secs_f64() * 1000.0
            ));
            if let Some(n) = &next {
                assert_cube_partition(n);
            }
        }
        outln!(
            "[FL2] kt4 b0: factor_vars={} root_cubes={:?} depth_timings=[{}]",
            bd.primary_factor_vars.len(),
            c2,
            timings.join(" ")
        );

        let ref_cnf = tmp_dir.join("ref.cnf");
        let ref_lrat = tmp_dir.join("ref.lrat");
        let ref_extra: Vec<Vec<i32>> = c2.iter().map(|c| c.iter().map(|&l| -l).collect()).collect();
        let (nv_ref, _) = bd.write_leaf_cnf(&ref_cnf, &[], &ref_extra).unwrap();
        let dummy = AtomicBool::new(false);
        let dl = Instant::now() + Duration::from_secs(30);
        let raw = run_solver_monitored(
            &tools,
            SolverKind::Cadical,
            &["--unsat".to_string()],
            &ref_cnf,
            &ref_lrat,
            nv_ref,
            20.0,
            dl,
            &dummy,
            &dummy,
            0,
        );
        assert_eq!(
            raw.status,
            SolveStatus::Unsat,
            "2-ply refutation tautology must be UNSAT"
        );
        let ver = verify_and_compress_lrat(
            &tools, &ref_cnf, &ref_lrat, None, false, 20.0, dl, &dummy, &dummy,
        );
        assert!(ver.ok, "2-ply refutation LRAT must pass lrat-check");

        let _ = fs::remove_dir_all(&tmp_dir);
    }

    #[test]
    fn test_shutdown_cut_verification_requeues_instead_of_failing() {
        use orchestrator::shutdown_stop_label;
        // Explicit stop statuses always re-queue.
        assert_eq!(
            shutdown_stop_label("BUDGET_STOP", false).as_deref(),
            Some("BUDGET_STOP")
        );
        assert_eq!(
            shutdown_stop_label("CANCELLED_SAT", false).as_deref(),
            Some("CANCELLED_SAT")
        );
        // Success is never a stop.
        assert_eq!(shutdown_stop_label("OK", true), None);
        // Run 019 end: drat-trim cut by the budget (timeout/failed inside the grace window)
        // must re-queue the leaf, not mark it VERIFY_FAILED / hard timeout.
        for st in [
            "DRAT_TRIM_TIMEOUT",
            "DRAT_TRIM_FAILED",
            "LRAT_CHECK_FAILED",
            "LRAT_CHECK_TIMEOUT",
        ] {
            assert_eq!(
                shutdown_stop_label(st, true).as_deref(),
                Some("BUDGET_STOP"),
                "{st}"
            );
            // Before shutdown the same failure is a genuine one (fallback path).
            assert_eq!(shutdown_stop_label(st, false), None, "{st}");
        }
    }

    #[test]
    fn test_recube_tree_edge_cuber_backward_compat_and_smallproof_anchor() {
        // Default F_2 anchor must be kissat_unsat_smallproof
        let f2_anchor = controller::anchor_arm_for_field(2);
        assert_eq!(f2_anchor.arm_id, "kissat_unsat_smallproof");
        assert!(f2_anchor.is_anchor);

        // Legacy JSONL without "cuber" field must deserialize cleanly
        let legacy_line = r#"{"parent_tag":"kt4_b000","branch_id":0,"rec_level":0,"ref_tag":"kt4_b000_R1_ref","child_tags":["kt4_b000_R1_c000","kt4_b000_R1_c001"],"n_cubes":2,"cubes":[[-1],[1]]}"#;
        let parsed_legacy: types::RecubeTreeEdge = serde_json::from_str(legacy_line).unwrap();
        assert_eq!(parsed_legacy.cuber, None);

        // New JSONL with "cuber" field round-trips cleanly
        let mut edge = parsed_legacy;
        edge.cuber = Some("factor_lookahead".to_string());
        let ser = serde_json::to_string(&edge).unwrap();
        assert!(ser.contains(r#""cuber":"factor_lookahead""#));
        let reparsed: types::RecubeTreeEdge = serde_json::from_str(&ser).unwrap();
        assert_eq!(reparsed.cuber.as_deref(), Some("factor_lookahead"));
    }
}

#[test]
fn cli_rejects_bad_budgets_before_opening_campaign() {
    for (flag, value) in [
        ("--wall-budget", "NaN"),
        ("--status-interval", "0"),
        ("--hard-timeout", "inf"),
        ("--adaptive-timeout-max", "1e60"),
        ("--adaptive-raw-lrat-max-gb", "NaN"),
        ("--max-lrat-archive-gb", "1e-32"),
        ("--max-verify-concurrent", "0"),
        ("--max-cpu-slots", "0"),
        ("--workers", "0"),
        ("--recube-depth", "bad"),
        ("--explore-cpu-pct", "10.1"),
        ("--controller-explore-workers", "2"),
        ("--solver", "typo"),
        ("--contraction-tight", "typo"),
    ] {
        let parsed = Cli::try_parse_from(["frontier-orch", "run", flag, value]);
        if flag == "--recube-depth" {
            assert!(RecubeDepthPolicy::parse(value).is_err());
        } else {
            assert!(parsed.is_err(), "{flag} {value}");
        }
    }
    for flags in [
        vec!["--retain-all-lrat", "--no-archive-lrat"],
        vec!["--fresh-controller", "--controller-warm-start", "old"],
    ] {
        assert!(Cli::try_parse_from(["frontier-orch", "run"].into_iter().chain(flags)).is_err());
    }
    let valid = Cli::try_parse_from([
        "frontier-orch",
        "run",
        "--max-lrat-archive-gb",
        "0",
        "--controller-explore-workers",
        "1",
        "--recube-depth",
        "1",
        "--explore-cpu-pct",
        "0",
        "--solver",
        "nodus",
        "--pin-mode",
        "physical",
    ])
    .unwrap();
    assert!(matches!(
        valid.command,
        Commands::Run {
            controller_explore_workers: Some(1),
            ..
        }
    ));
    let valid_replay = Cli::try_parse_from([
        "frontier-orch",
        "verify-lrat-batch",
        "--run-dir",
        "runs/demo",
        "--target",
        "ss3_f2_r11",
        "--lrat-dir",
        "/tmp/lrat",
        "--out",
        "/tmp/out.json",
        "--workers",
        "4",
        "--pin-mode",
        "ccd0",
    ])
    .unwrap();
    assert!(matches!(
        valid_replay.command,
        Commands::VerifyLratBatch { workers: 4, .. }
    ));
}

#[test]
fn nodus_native_lrat_verifies_with_strict_checker() {
    use crate::solver::{run_solver_monitored, verify_and_compress_lrat, SolveStatus, ToolPaths};
    use crate::types::SolverKind;
    use std::fs;
    use std::sync::atomic::AtomicBool;
    use std::time::{Duration, Instant};

    let repo_root = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf();
    let tools = ToolPaths::from_repo_root(&repo_root);
    if !tools.lrat_check.exists() || !tools.nodus.exists() {
        return;
    }
    let dir = crate::storage::Scratch::new(&std::env::temp_dir()).unwrap();
    let cnf = dir.0.join("php32.cnf");
    // Pigeonhole principle PHP(3,2): 6 vars, 9 clauses, UNSAT.
    fs::write(
        &cnf,
        "p cnf 6 9\n\
         1 2 0\n\
         3 4 0\n\
         5 6 0\n\
         -1 -3 0\n\
         -1 -5 0\n\
         -3 -5 0\n\
         -2 -4 0\n\
         -2 -6 0\n\
         -4 -6 0\n",
    )
    .unwrap();
    let proof = dir.0.join("php32.lrat");
    let no = AtomicBool::new(false);
    let dl = Instant::now() + Duration::from_secs(30);
    let raw = run_solver_monitored(
        &tools,
        SolverKind::Nodus,
        &["--xor".to_string()],
        &cnf,
        &proof,
        6,
        15.0,
        dl,
        &no,
        &no,
        0,
    );
    assert_eq!(
        raw.status,
        SolveStatus::Unsat,
        "nodus must prove PHP(3,2) UNSAT"
    );
    let ver = verify_and_compress_lrat(&tools, &cnf, &proof, None, false, 30.0, dl, &no, &no);
    assert!(
        ver.ok,
        "lrat-check-frontier must verify nodus native LRAT: {}",
        ver.detail
    );
}

#[test]
fn offline_cli_validates_signed_units_and_nonminimal_mode() {
    let parse = |extra: &[&str]| {
        Cli::try_parse_from(
            [
                "frontier-orch",
                "write-leaf-cnf",
                "--target-id",
                "test_f2",
                "--branch-id",
                "0",
                "--out",
                "unused",
            ]
            .into_iter()
            .chain(extra.iter().copied()),
        )
    };
    for invalid in ["0", "-2147483648", "1,0", "oops", "1,,3"] {
        assert!(parse(&["--cube-lits", invalid]).is_err());
    }
    for (flags, expected) in [
        (vec![], None),
        (vec!["--assume-minimal"], Some(true)),
        (vec!["--assume-minimal", "false"], Some(false)),
    ] {
        let mut args = flags;
        args.extend(["--cube-lits", "-2, 3"]);
        let Commands::WriteLeafCnf {
            cube_lits,
            assume_minimal,
            ..
        } = parse(&args).unwrap().command
        else {
            panic!()
        };
        assert_eq!(cube_lits.0, [-2, 3]);
        assert_eq!(assume_minimal, expected);
    }
}

#[test]
fn h7_write_leaf_cnf_matches_strict_write_job_and_enforces_c1() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf();
    let scratch = storage::Scratch::new(&std::env::temp_dir()).unwrap();

    // C1: explicit _m0 target with assume_minimal=Some(true) MUST be rejected!
    let ctx_m0 = tensor::build_target_context_fresh("rect1x1x1_f2_r2_m0").unwrap();
    assert!(tensor::resolve_obligation_minimality(&ctx_m0, Some(true)).is_err());
    assert_eq!(
        tensor::resolve_obligation_minimality(&ctx_m0, None).unwrap().0,
        false
    );

    // H7: in-memory BaseCnfCache::write_job produces identical bytes to write-leaf-cnf path
    let cache = cnf::BaseCnfCache::new_in_memory(root);
    let bd = cache.get("ss3_f2_r12_m0", 0, false).unwrap();
    let spec = types::LeafSpec {
        target_id: "ss3_f2_r12_m0".into(),
        branch_id: 0,
        branch_tag: "ss3_f2_r12_m0_b000".into(),
        a_orbit_idx: None,
        b_orbit_idx: None,
        assume_minimal: false,
        is_refutation: false,
        refute_cubes: Vec::new(),
        rec_level: 0,
        cube_lits: vec![],
    };
    let p_strict = scratch.0.join("strict.cnf");
    let p_cli = scratch.0.join("cli.cnf");
    cache
        .write_job_exclusive(&bd, &spec, Some("f2-contraction-tight-v4+stab-h-v2"), None, &p_strict)
        .unwrap();
    cache
        .write_job(&bd, &spec, Some("f2-contraction-tight-v4+stab-h-v2"), None, &p_cli)
        .unwrap();
    assert_eq!(
        std::fs::read(&p_strict).unwrap(),
        std::fs::read(&p_cli).unwrap(),
        "write-leaf-cnf and strict write_job MUST produce byte-identical CNFs"
    );
}
