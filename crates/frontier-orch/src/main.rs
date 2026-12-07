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
    /// Phase 3: Full decoupled two-stage SAT/LRAT frontier orchestrator
    Run {
        #[arg(long, default_value = "runs/rust-adaptive-dev/live_run")]
        run_dir: PathBuf,
        #[arg(long, default_value = "/tmp/rust_orch_scratch/lrat_archives")]
        lrat_dir: PathBuf,
        #[arg(long, default_value = "/tmp/rust_orch_scratch/witnesses")]
        witness_dir: PathBuf,
        #[arg(long, default_value = "/tmp/rust_orch_scratch/run_tmp")]
        tmp_dir: PathBuf,
        #[arg(long)]
        specs_cache_dir: Option<PathBuf>,
        #[arg(long)]
        base_cache_dir: Option<PathBuf>,
        #[arg(long, default_value = "ss3_f2_r10,kg3_f2_r12,st3_f3_r7,kt4_d1_f2_r11,wt3_f3_r7")]
        targets: String,
        #[arg(long, default_value_t = 16)]
        workers: usize,
        #[arg(long, default_value_t = 8)]
        verify_workers: usize,
        #[arg(long, default_value_t = 28800.0)]
        wall_budget: f64,
        #[arg(long, default_value_t = 10.0)]
        disk_min_gb: f64,
        #[arg(long, default_value_t = 420.0)]
        ss3_timeout: f64,
        #[arg(long, default_value_t = 360.0)]
        hard_timeout: f64,
        #[arg(long, default_value_t = 480.0)]
        drat_trim_timeout: f64,
        #[arg(long, default_value_t = 2.5)]
        max_raw_lrat_gb: f64,
        #[arg(long, default_value_t = 12)]
        max_rec_level: usize,
        #[arg(long, default_value_t = 4)]
        recube_depth: usize,
        #[arg(long, default_value_t = 30.0)]
        status_interval: f64,
        #[arg(long, default_value_t = 60.0)]
        state_interval: f64,
        #[arg(long, default_value_t = false)]
        no_archive_lrat: bool,
        #[arg(long, default_value_t = 12.0)]
        max_lrat_archive_gb: f64,
        #[arg(long, default_value = "auto")]
        solver: String,
        #[arg(long, value_enum, default_value_t = CliControllerMode::Off)]
        controller: CliControllerMode,
        #[arg(long, default_value_t = 300.0)]
        controller_refit_interval: f64,
        #[arg(long, default_value_t = 1)]
        controller_explore_workers: usize,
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
            verify_workers,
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
            controller_refit_interval,
            controller_explore_workers,
        } => {
            let run_dir_p = resolve_path(&repo_root, run_dir);
            let tmp_dir_p = resolve_path(&repo_root, tmp_dir);
            let specs_p = specs_cache_dir
                .map(|p| resolve_path(&repo_root, p))
                .unwrap_or_else(|| run_dir_p.join("target_specs_cache"));
            let base_p = base_cache_dir
                .map(|p| resolve_path(&repo_root, p))
                .unwrap_or_else(|| tmp_dir_p.join("base_cnf_cache"));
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
                verify_workers,
                wall_budget_sec: wall_budget,
                disk_min_gb,
                ss3_timeout,
                hard_timeout,
                drat_trim_timeout,
                max_raw_lrat_gb,
                max_rec_level,
                recube_depth,
                status_interval,
                state_interval,
                archive_lrat: !no_archive_lrat,
                max_lrat_archive_gb,
                solver,
                controller_mode: controller.into(),
                controller_refit_interval,
                controller_explore_workers,
            };
            orchestrator::run_orchestrator(cfg)
        }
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
    use crate::cnf::{BaseBranchData, Bcp0Engine};
    use crate::controller::{AdaptiveController, LeafOutcome};
    use crate::features::N_TOTAL_FEATURES;
    use crate::ml::{FastGbdt, GbdtLoss, GbdtParams, RidgeRegressor};
    use crate::orchestrator::RunConfig;
    use crate::solver::{run_drat_trim, run_solver_monitored, verify_and_compress_lrat, SolveStatus, ToolPaths};
    use crate::types::{
        atomic_write_json, BaseBranchMeta, CampaignState, LeafSpec, SolverKind, TargetState,
        VarLayout,
    };
    use std::collections::HashMap;
    use std::fs;
    use std::path::Path;
    use std::process::Command;
    use std::sync::atomic::AtomicBool;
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

    #[test]
    fn test_bcp0_propagation_and_conflict() {
        // Formula: (1 v 2) & (-1 v 3) & (-2 v 4) & (-3 v -4)
        let body = b"1 2 0\n-1 3 0\n-2 4 0\n-3 -4 0\n";
        let eng = Bcp0Engine::from_dimacs_body(4, body);
        assert!(!eng.base_conflict);
        assert_eq!(eng.base_unassigned_vars, 4);

        // Setting 1=True forces 3=True -> forces 4=False -> forces 2=False (4 propagated, no conflict)
        let st1 = eng.probe(&[1]);
        assert_eq!(st1.conflict, 0.0);
        assert_eq!(st1.propagated_count, 4.0);
        assert_eq!(st1.vars_left, 0.0);

        // Setting 1=True AND 2=True forces 3=True AND 4=True -> conflicts on (-3 v -4)!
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
        // 1. Ridge & GBDT fit sanity
        let rows: Vec<Vec<f64>> = (0..120)
            .map(|i| {
                let x = i as f64 / 120.0;
                vec![x, x * x, if i % 2 == 0 { 1.0 } else { 0.0 }]
            })
            .collect();
        let refs: Vec<&[f64]> = rows.iter().map(|r| r.as_slice()).collect();
        let y: Vec<f64> = rows.iter().map(|r| 2.0 * r[0] + 0.5 * r[2] + 1.0).collect();
        let ridge = RidgeRegressor::fit(&refs, &y, 0.1);
        let pred_r = ridge.predict_one(&[0.5, 0.25, 1.0]);
        assert!((pred_r - 2.5).abs() < 0.15, "ridge pred={}", pred_r);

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
        let pred_g = gbdt.predict_one(&[0.5, 0.25, 1.0]);
        assert!((pred_g - 2.5).abs() < 0.25, "gbdt pred={}", pred_g);

        // 2. Controller guardrail demotion on fallback_rate > 3% and negative paired reward
        let mut ctrl = AdaptiveController::new(
            ControllerMode::Active,
            300.0,
            1,
            420.0,
            360.0,
            4,
            12,
            None,
        );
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
        // Verify Phase 2 adaptive depth kicks in at rec_level=5, pending=200
        assert_eq!(dec.recube_depth, 2);
        assert!(!dec.early_recube);

        // Trigger fallback guardrail on non-anchor arm `kissat_unsat_noelim`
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
        let tel = ctrl.telemetry_json();
        assert_eq!(
            tel["targets"]["test_f2"]["arms"]["kissat_unsat_noelim"]["demoted"],
            true
        );
        // Anchor must NEVER be demoted even if fallbacks occur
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

        // State round-trip persistence
        let snap = ctrl.state_json();
        let mut ctrl2 = AdaptiveController::new(
            ControllerMode::Active,
            300.0,
            1,
            420.0,
            360.0,
            4,
            12,
            None,
        );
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

        // 1. Kissat + drat-trim -L + lrat-check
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
        let (dt_st, _, _) = run_drat_trim(&tools, &cnf, &drat, &klrat, 30.0, dl, &dummy, &dummy, 10_000_000);
        assert_eq!(dt_st, "OK");
        let kv = verify_and_compress_lrat(&tools, &cnf, &klrat, None, false, 30.0, dl, &dummy, &dummy);
        assert!(kv.ok);
        assert_eq!(kv.raw_lrat_sha256.len(), 64);

        // 2. CaDiCaL (--modelalllits=true --lrat --binary=false) + lrat-check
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
        let cv = verify_and_compress_lrat(&tools, &cnf, &clrat, None, false, 30.0, dl, &dummy, &dummy);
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

        // Export tiny guaranteed-SAT tensor fixture (`ss` n=2 over F_2 at rank 4)
        let out = Command::new("python3")
            .arg(root.join("tools/export_target_base_cnf.py"))
            .arg("export-tiny-sat")
            .arg("--out-dir")
            .arg(&base_cache)
            .output()
            .unwrap();
        assert!(out.status.success(), "export-tiny-sat failed: {}", String::from_utf8_lossy(&out.stderr));

        // Seed state.json with 4 sibling tasks on tiny_sat_ss2_f2_r6 to also verify sibling cancellation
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
            verify_workers: 2,
            wall_budget_sec: 60.0,
            disk_min_gb: 1.0,
            ss3_timeout: 30.0,
            hard_timeout: 30.0,
            drat_trim_timeout: 60.0,
            max_raw_lrat_gb: 1.0,
            max_rec_level: 4,
            recube_depth: 2,
            status_interval: 5.0,
            state_interval: 10.0,
            archive_lrat: false,
            max_lrat_archive_gb: 0.0,
            solver: "auto".to_string(),
            controller_mode: ControllerMode::Active,
            controller_refit_interval: 60.0,
            controller_explore_workers: 1,
        };

        orchestrator::run_orchestrator(cfg).unwrap();

        let final_state: CampaignState =
            serde_json::from_str(&fs::read_to_string(run_dir.join("state.json")).unwrap()).unwrap();
        let tm = &final_state.targets["tiny_sat_ss2_f2_r6"];
        assert_eq!(tm.status, "SAT");
        assert!(tm.pending_specs.is_empty());
        assert!(witness_dir.join("witness_tiny_sat_ss2_f2_r6.json").exists());
        // Verify /tmp scratch cleaned up
        let leftover: Vec<_> = fs::read_dir(&tmp_dir)
            .unwrap()
            .flatten()
            .filter(|e| e.path().is_file())
            .collect();
        assert!(leftover.is_empty(), "Leftover files in tmp_dir: {:?}", leftover);

        let _ = fs::remove_dir_all(&base_tmp);
    }

    #[test]
    fn test_explore_only_disabled_when_small_pending() {
        let mut ctrl = AdaptiveController::new(
            ControllerMode::Active,
            300.0,
            1,
            420.0,
            360.0,
            4,
            12,
            None,
        );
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
        // Disabled when pending < 64 or workers < 4
        assert!(ctrl.sample_explore_job("kg3_f2_r12", 50, 16).is_none());
        assert!(ctrl.sample_explore_job("kg3_f2_r12", 200, 2).is_none());
        // Enabled when pending >= 64 and workers >= 4, with cutoff min(2.5*t_base, 120)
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
