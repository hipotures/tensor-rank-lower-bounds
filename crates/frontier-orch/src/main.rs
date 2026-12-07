mod bench;
mod cnf;
mod controller;
mod features;
mod ml;
mod offline;
mod orchestrator;
mod solver;
mod types;

use clap::{Parser, Subcommand, ValueEnum};
use controller::RecubeDepthPolicy;
use std::path::PathBuf;
use types::ControllerMode;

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
    /// Phase 1: Offline strictly chronological predictability & BCP-0 audit
    EvalOffline {
        #[arg(long, default_value = "runs/2026-12-07-overnight-frontier-campaign")]
        campaign_dir: PathBuf,
        #[arg(long, default_value = "/tmp/rust_orch_scratch/specs_cache")]
        specs_cache_dir: PathBuf,
        #[arg(long, default_value = "/tmp/rust_orch_scratch/base_cache")]
        base_cache_dir: PathBuf,
        #[arg(long, default_value = "runs/rust-adaptive-dev/phase1_offline_audit.json")]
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
        #[arg(long, default_value = "runs/rust-adaptive-dev/phase2_arm_benchmarks.json")]
        out: PathBuf,
        #[arg(long, default_value_t = 16)]
        workers: usize,
        #[arg(long, default_value_t = 45.0)]
        timeout_sec: f64,
        #[arg(long, default_value_t = 42)]
        seed: u64,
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
        /// Ephemeral tmpfs scratch directory for transient .cnf/.drat/.lrat files
        #[arg(long, default_value = "/tmp/rust_orch_scratch/run_tmp")]
        tmp_dir: PathBuf,
        /// Optional target_specs_cache directory (defaults to <run-dir>/target_specs_cache)
        #[arg(long)]
        specs_cache_dir: Option<PathBuf>,
        /// Optional base DIMACS cache directory (defaults to <tmp-dir>/base_cnf_cache)
        #[arg(long)]
        base_cache_dir: Option<PathBuf>,
        /// Comma-separated target priority queue
        #[arg(long, default_value = "ss3_f2_r10,kg3_f2_r12,st3_f3_r7,kt4_d1_f2_r11,wt3_f3_r7")]
        targets: String,
        /// Nominal worker count (default value for --max-cpu-slots when unset)
        #[arg(long, default_value_t = 16)]
        workers: usize,
        /// Hard cap on total concurrent CPU-bound subprocesses across solve_pool + verify_pool (default: --workers)
        #[arg(long)]
        max_cpu_slots: Option<usize>,
        /// Maximum concurrent verification workers (drat-trim/lrat-check) with priority token acquisition (default: min(6, max(2, max_cpu_slots / 2)))
        #[arg(long)]
        max_verify_concurrent: Option<usize>,
        /// Wall-clock budget in seconds
        #[arg(long, default_value_t = 28800.0)]
        wall_budget: f64,
        /// Minimum free disk space (GB) before DISK_LOW pause
        #[arg(long, default_value_t = 10.0)]
        disk_min_gb: f64,
        /// Per-leaf soft timeout (s) for ss3_f2_r10
        #[arg(long, default_value_t = 420.0)]
        ss3_timeout: f64,
        /// Per-leaf soft timeout (s) for general targets
        #[arg(long, default_value_t = 360.0)]
        hard_timeout: f64,
        /// Dedicated timeout (s) for drat-trim -L conversion
        #[arg(long, default_value_t = 480.0)]
        drat_trim_timeout: f64,
        /// Per-worker raw proof size cap (GB) before re-cubing
        #[arg(long, default_value_t = 2.5)]
        max_raw_lrat_gb: f64,
        /// Maximum adaptive re-cube recursion depth
        #[arg(long, default_value_t = 12)]
        max_rec_level: usize,
        /// Adaptive re-cube lookahead depth: auto (adaptive {2,3,4} in active mode, 2 otherwise) or fixed 2|3|4
        #[arg(long, default_value = "auto")]
        recube_depth: String,
        /// Seconds between status.json updates and stdout [CTRL] summary lines
        #[arg(long, default_value_t = 30.0)]
        status_interval: f64,
        /// Seconds between atomic state.json checkpoints
        #[arg(long, default_value_t = 60.0)]
        state_interval: f64,
        /// Verify LRAT with lrat-check + SHA-256 then discard .lrat.zst instead of archiving
        #[arg(long, default_value_t = false)]
        no_archive_lrat: bool,
        /// Rolling cap on retained .lrat.zst archive footprint in GB (0 = unlimited)
        #[arg(long, default_value_t = 16.0)]
        max_lrat_archive_gb: f64,
        /// Baseline solver backend: auto (kissat-unsat on F2, cadical-unsat on F3), cadical, cadical-unsat, or kissat-unsat
        #[arg(long, default_value = "auto")]
        solver: String,
        /// Adaptive ML meta-controller mode: off, shadow, or active
        #[arg(long, value_enum, default_value_t = CliControllerMode::Off)]
        controller: CliControllerMode,
        /// Number of paired Explore worker slots (0 or 1; default: 1 when controller != off, 0 when off)
        #[arg(long)]
        controller_explore_workers: Option<usize>,
        /// Minimum samples per target before engaging Tier-2 contextual GBDT/Ridge routing
        #[arg(long, default_value_t = 150)]
        controller_tier2_min_leaves: usize,
        /// Trigger Tier-2 model refit every N new exploit leaves
        #[arg(long, default_value_t = 100)]
        controller_refit_every_leaves: usize,
        /// Trigger Tier-2 model refit at least every SEC seconds
        #[arg(long, default_value_t = 180.0)]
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
    /// Verify byte-for-byte DIMACS equality against Python encoder
    WriteLeafCnf {
        #[arg(long)]
        target_id: String,
        #[arg(long)]
        branch_id: usize,
        #[arg(long, default_value_t = true)]
        assume_minimal: bool,
        #[arg(long, default_value = "/tmp/rust_orch_scratch/specs_cache")]
        specs_cache_dir: PathBuf,
        #[arg(long, default_value = "/tmp/rust_orch_scratch/base_cache")]
        base_cache_dir: PathBuf,
        #[arg(long, default_value = "")]
        cube_lits: String,
        #[arg(long)]
        out: PathBuf,
    },
}

fn resolve_path(root: &std::path::Path, p: PathBuf) -> PathBuf {
    if p.is_absolute() {
        p
    } else {
        root.join(p)
    }
}

fn main() {
    let cli = Cli::parse();
    let repo_root = cli
        .repo_root
        .canonicalize()
        .unwrap_or_else(|_| cli.repo_root.clone());

    let res = match cli.command {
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
        ),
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
        ),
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
            no_archive_lrat,
            max_lrat_archive_gb,
            solver,
            controller,
            controller_explore_workers,
            controller_tier2_min_leaves,
            controller_refit_every_leaves,
            controller_refit_interval,
            controller_warm_start,
            controller_arms,
            controller_log_decisions,
        } => match RecubeDepthPolicy::parse(&recube_depth) {
            Err(e) => Err(e),
            Ok(depth_policy) => {
                let ctrl_mode: ControllerMode = controller.into();
                let eff_cpu_slots = max_cpu_slots.unwrap_or(workers).max(1);
                let eff_verify_conc = max_verify_concurrent
                    .unwrap_or_else(|| (eff_cpu_slots / 2).clamp(2, 6))
                    .clamp(1, eff_cpu_slots);
                let eff_explore = controller_explore_workers.unwrap_or(if ctrl_mode == ControllerMode::Off {
                    0
                } else {
                    1
                });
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
                    max_rec_level,
                    recube_depth_policy: depth_policy,
                    status_interval,
                    state_interval,
                    archive_lrat: !no_archive_lrat,
                    max_lrat_archive_gb,
                    solver,
                    controller_mode: ctrl_mode,
                    controller_tier2_min_leaves,
                    controller_refit_every_leaves,
                    controller_refit_interval,
                    controller_explore_workers: eff_explore,
                    controller_warm_start: warm_p,
                    controller_arms: parsed_arms,
                    controller_log_decisions,
                };
                orchestrator::run_orchestrator(cfg)
            }
        },
        Commands::WriteLeafCnf {
            target_id,
            branch_id,
            assume_minimal,
            specs_cache_dir,
            base_cache_dir,
            cube_lits,
            out,
        } => {
            let cache = cnf::BaseCnfCache::new(repo_root.clone(), specs_cache_dir, base_cache_dir);
            let lits: Vec<i32> = cube_lits
                .split(',')
                .filter(|s| !s.trim().is_empty())
                .map(|s| s.trim().parse::<i32>().unwrap())
                .collect();
            cache
                .get(&target_id, branch_id, assume_minimal)
                .and_then(|bd| {
                    bd.write_leaf_cnf(&out, &lits, &[])
                        .map_err(|e| format!("write error: {}", e))
                })
                .map(|(nv, nc)| {
                    println!("Wrote {} (vars={}, clauses={})", out.display(), nv, nc);
                })
        }
    };

    if let Err(e) = res {
        eprintln!("ERROR: {}", e);
        std::process::exit(1);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cnf::{BaseBranchData, BaseCnfCache, Bcp0Engine};
    use crate::controller::{AdaptiveController, ControllerOptions, LeafOutcome, RecubeDepthPolicy};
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

    fn make_dummy_branch() -> BaseBranchData {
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
            var_info: vec![Default::default(); 5],
            bcp0,
        }
    }

    fn default_test_ctrl_opts(mode: ControllerMode) -> ControllerOptions {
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
        let specs_cache = root.join("runs/2026-12-07-overnight-frontier-campaign/target_specs_cache");
        let base_cache = tmp.join("base_cache");
        let refits_log = tmp.join("controller_refits.jsonl");
        let cache = BaseCnfCache::new(root.clone(), specs_cache, base_cache);

        let mut opts = default_test_ctrl_opts(ControllerMode::Active);
        opts.tier2_min_leaves = 100;
        opts.refits_log_path = Some(refits_log.clone());
        let mut ctrl = AdaptiveController::new(opts);

        let ver_path = root.join("runs/2026-12-07-overnight-frontier-campaign/verified_kg3_f2_r12.jsonl");
        let mut qs = HashMap::new();
        qs.insert("kg3_f2_r12".to_string(), 2u32);
        let n_loaded = ctrl
            .warm_start_from_path(&ver_path, &["kg3_f2_r12".to_string()], &qs, &cache)
            .unwrap();
        assert!(n_loaded >= 100, "loaded={}", n_loaded);
        let tel = ctrl.telemetry_json();
        assert_eq!(tel["targets"]["kg3_f2_r12"]["tier"], 2);
        assert!(tel["targets"]["kg3_f2_r12"]["refit_count"].as_u64().unwrap() >= 1);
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
        let (dec, feat) = ctrl.decide("test_f2", 2, &spec, &bd, 200, "auto");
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
            arm_id: "kissat_unsat".to_string(),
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
                    n_children_spawned: 0,
                },
                None,
                None,
            );
        }
        assert_eq!(
            ctrl.telemetry_json()["targets"]["test_f2"]["arms"]["kissat_unsat"]["demoted"],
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
        let (dt_st, _, _) =
            run_drat_trim(&tools, &cnf, &drat, &klrat, 30.0, dl, &dummy, &dummy, 10_000_000);
        assert_eq!(dt_st, "OK");
        let kv =
            verify_and_compress_lrat(&tools, &cnf, &klrat, None, false, 30.0, dl, &dummy, &dummy);
        assert!(kv.ok);
        assert_eq!(kv.raw_lrat_sha256.len(), 64);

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

        let out = Command::new("python3")
            .arg(root.join("tools/export_target_base_cnf.py"))
            .arg("export-tiny-sat")
            .arg("--out-dir")
            .arg(&base_cache)
            .output()
            .unwrap();
        assert!(out.status.success());

        let mut targets = HashMap::new();
        let pending: Vec<LeafSpec> = (0..4)
            .map(|i| LeafSpec {
                target_id: "tiny_sat_ss2_f2_r6".to_string(),
                branch_id: 0,
                branch_tag: format!("tiny_sat_ss2_f2_r6_b000_c{:03}", i),
                a_orbit_idx: None,
                b_orbit_idx: None,
                assume_minimal: false,
                is_refutation: false,
                refute_cubes: Vec::new(),
                rec_level: 0,
                cube_lits: Vec::new(),
            })
            .collect();
        targets.insert(
            "tiny_sat_ss2_f2_r6".to_string(),
            TargetState {
                target_id: "tiny_sat_ss2_f2_r6".to_string(),
                status: "ACTIVE".to_string(),
                q: 2,
                core_rank: 6,
                peel_cost: 0,
                implied_full_lb_if_unsat: 7,
                core_dims: vec![3, 3, 3],
                mode_perm: vec![0, 1, 2],
                n_base_branches: 1,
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
            archive_lrat: false,
            max_lrat_archive_gb: 0.0,
            solver: "auto".to_string(),
            controller_mode: ControllerMode::Active,
            controller_tier2_min_leaves: 150,
            controller_refit_every_leaves: 100,
            controller_refit_interval: 60.0,
            controller_explore_workers: 1,
            controller_warm_start: None,
            controller_arms: None,
            controller_log_decisions: false,
        };

        orchestrator::run_orchestrator(cfg).unwrap();

        let final_state: CampaignState =
            serde_json::from_str(&fs::read_to_string(run_dir.join("state.json")).unwrap()).unwrap();
        let tm = &final_state.targets["tiny_sat_ss2_f2_r6"];
        assert_eq!(tm.status, "SAT");
        assert!(tm.pending_specs.is_empty());
        assert!(witness_dir.join("witness_tiny_sat_ss2_f2_r6.json").exists());
        let leftover: Vec<_> = fs::read_dir(&tmp_dir)
            .unwrap()
            .flatten()
            .filter(|e| e.path().is_file())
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
        assert!(Path::new("Cargo.toml").exists());
    }
}
