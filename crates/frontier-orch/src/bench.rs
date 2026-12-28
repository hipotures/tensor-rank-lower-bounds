use crate::cnf::{
    BaseCnfCache, Kg3Templates, AUTO_ENCODING, F3_SYMBOLIC_ENCODING, F3_SYMBOLIC_V2_ENCODING,
    KG3_ENCODING, KG3_TARGET, SYMBOLIC_ENCODING, SYMBOLIC_V2_ENCODING, SYMBOLIC_V3_ENCODING,
    SYMBOLIC_V4_ENCODING,
};
use crate::pin::{discover_cpus, pin_current_thread, set_worker_pin_cpu, PinMode};
use crate::solver::{
    generate_tautology_cubes, run_drat_trim, run_march_cu, run_solver_monitored,
    verify_and_compress_lrat_opts, verify_sat_model_rust, SolveStatus, ToolPaths,
};
use crate::types::{
    atomic_write_json, utc_now_iso, ArmConfig, CampaignState, LeafSpec, RecubeTreeEdge, SolverKind,
};
use crate::visualis::{BenchProgress, BenchPublisher, BenchSummary, RunMeta};
use crossbeam_channel::bounded;
use rand::rngs::StdRng;
use rand::seq::SliceRandom;
use rand::SeedableRng;
use serde::Deserialize;
use serde_json::{json, Value};
use std::collections::{BTreeSet, HashMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::AtomicBool;
use std::sync::Arc;
use std::time::{Duration, Instant};

pub fn default_candidate_arms() -> Vec<ArmConfig> {
    vec![
        ArmConfig {
            arm_id: "kissat_unsat".to_string(),
            solver: SolverKind::Kissat,
            extra_flags: vec!["--unsat".to_string()],
            q_filter: None,
            is_anchor: true,
        },
        ArmConfig {
            arm_id: "kissat_unsat_nofactor".to_string(),
            solver: SolverKind::Kissat,
            extra_flags: vec!["--unsat".to_string(), "--factor=0".to_string()],
            q_filter: None,
            is_anchor: false,
        },
        ArmConfig {
            arm_id: "kissat_unsat_tight".to_string(),
            solver: SolverKind::Kissat,
            extra_flags: vec![
                "--unsat".to_string(),
                "--shrink=0".to_string(),
                "--vivifyeffort=200".to_string(),
            ],
            q_filter: None,
            is_anchor: false,
        },
        ArmConfig {
            arm_id: "kissat_unsat_smallproof".to_string(),
            solver: SolverKind::Kissat,
            extra_flags: vec![
                "--unsat".to_string(),
                "--vivifyeffort=250".to_string(),
                "--reduceint=500".to_string(),
            ],
            q_filter: None,
            is_anchor: false,
        },
        ArmConfig {
            arm_id: "kissat_unsat_noelim".to_string(),
            solver: SolverKind::Kissat,
            extra_flags: vec!["--unsat".to_string(), "--eliminate=0".to_string()],
            q_filter: None,
            is_anchor: false,
        },
        ArmConfig {
            arm_id: "kissat_unsat_nocong".to_string(),
            solver: SolverKind::Kissat,
            extra_flags: vec!["--unsat".to_string(), "--congruence=0".to_string()],
            q_filter: None,
            is_anchor: false,
        },
        ArmConfig {
            arm_id: "kissat_default".to_string(),
            solver: SolverKind::Kissat,
            extra_flags: vec![],
            q_filter: None,
            is_anchor: false,
        },
        ArmConfig {
            arm_id: "cadical_unsat".to_string(),
            solver: SolverKind::Cadical,
            extra_flags: vec!["--unsat".to_string()],
            q_filter: None,
            is_anchor: true,
        },
        ArmConfig {
            arm_id: "cadical_default".to_string(),
            solver: SolverKind::Cadical,
            extra_flags: vec![],
            q_filter: None,
            is_anchor: false,
        },
        ArmConfig {
            arm_id: "cadical_unsat_factor".to_string(),
            solver: SolverKind::Cadical,
            extra_flags: vec!["--unsat".to_string(), "--factor=true".to_string()],
            q_filter: None,
            is_anchor: false,
        },
        ArmConfig {
            arm_id: "cadical_unsat_vivify".to_string(),
            solver: SolverKind::Cadical,
            extra_flags: vec![
                "--unsat".to_string(),
                "--vivifyeffort=200".to_string(),
                "--shrink=0".to_string(),
            ],
            q_filter: None,
            is_anchor: false,
        },
    ]
}

#[derive(Debug, Clone)]
struct ArmRunRow {
    target_id: String,
    leaf_idx: usize,
    branch_tag: String,
    arm_id: String,
    status: String,
    solve_cpu: f64,
    drat_trim_sec: f64,
    lrat_check_sec: f64,
    total_cpu: f64,
    _conflicts: u64,
    proof_bytes: u64,
    raw_lrat_bytes: u64,
    lrat_verified: bool,
    fallback_or_error: bool,
}

fn eval_single_arm_leaf(
    tools: &ToolPaths,
    cache: &BaseCnfCache,
    tmp_dir: &Path,
    spec: &LeafSpec,
    arm: &ArmConfig,
    leaf_idx: usize,
    timeout_sec: f64,
) -> ArmRunRow {
    let bd = match cache.get(&spec.target_id, spec.branch_id, spec.assume_minimal) {
        Ok(b) => b,
        Err(_) => {
            return ArmRunRow {
                target_id: spec.target_id.clone(),
                leaf_idx,
                branch_tag: spec.branch_tag.clone(),
                arm_id: arm.arm_id.clone(),
                status: "CACHE_ERR".to_string(),
                solve_cpu: 0.0,
                drat_trim_sec: 0.0,
                lrat_check_sec: 0.0,
                total_cpu: 0.0,
                _conflicts: 0,
                proof_bytes: 0,
                raw_lrat_bytes: 0,
                lrat_verified: false,
                fallback_or_error: true,
            }
        }
    };

    let stem = format!(
        "p2_{}_{}_{}_{}",
        spec.target_id,
        leaf_idx,
        arm.arm_id,
        std::process::id()
    );
    let cnf_path = tmp_dir.join(format!("{}.cnf", stem));
    let proof_ext = match arm.solver {
        SolverKind::Kissat => "drat",
        SolverKind::Cadical | SolverKind::Nodus => "lrat",
    };
    let proof_path = tmp_dir.join(format!("{}.{}", stem, proof_ext));
    let lrat_path = tmp_dir.join(format!("{}.lrat", stem));

    let extra: Vec<Vec<i32>> = if spec.is_refutation {
        spec.refute_cubes
            .iter()
            .map(|c| c.iter().map(|&l| -l).collect())
            .collect()
    } else {
        Vec::new()
    };
    let (n_vars, _) = match bd.write_leaf_cnf(&cnf_path, &spec.cube_lits, &extra) {
        Ok(x) => x,
        Err(_) => {
            return ArmRunRow {
                target_id: spec.target_id.clone(),
                leaf_idx,
                branch_tag: spec.branch_tag.clone(),
                arm_id: arm.arm_id.clone(),
                status: "WRITE_ERR".to_string(),
                solve_cpu: 0.0,
                drat_trim_sec: 0.0,
                lrat_check_sec: 0.0,
                total_cpu: 0.0,
                _conflicts: 0,
                proof_bytes: 0,
                raw_lrat_bytes: 0,
                lrat_verified: false,
                fallback_or_error: true,
            }
        }
    };

    let dummy = AtomicBool::new(false);
    let deadline = Instant::now() + Duration::from_secs_f64(timeout_sec * 3.0 + 180.0);
    let max_bytes = 2_000_000_000u64;

    let raw = run_solver_monitored(
        tools,
        arm.solver,
        &arm.extra_flags,
        &cnf_path,
        &proof_path,
        n_vars,
        timeout_sec,
        deadline,
        &dummy,
        &dummy,
        max_bytes,
    );

    let mut drat_trim_sec = 0.0;
    let mut lrat_check_sec = 0.0;
    let mut raw_lrat_bytes = 0u64;
    let mut lrat_verified = false;
    let mut fallback_or_error = false;

    let status_str = match raw.status {
        SolveStatus::Unsat => {
            let mut ok_for_lrat = true;
            if arm.solver == SolverKind::Kissat {
                let (dt_st, dt_s, _) = run_drat_trim(
                    tools,
                    &cnf_path,
                    &proof_path,
                    &lrat_path,
                    (timeout_sec * 2.5).max(120.0),
                    deadline,
                    &dummy,
                    &dummy,
                    max_bytes,
                );
                drat_trim_sec = dt_s;
                if dt_st != "OK" {
                    ok_for_lrat = false;
                    fallback_or_error = true;
                }
            }
            if ok_for_lrat {
                let ver = verify_and_compress_lrat_opts(
                    tools, &cnf_path, &lrat_path, None, false, 120.0, deadline, &dummy, &dummy,
                    false,
                );
                lrat_check_sec = ver.lrat_check_sec;
                raw_lrat_bytes = ver.raw_lrat_bytes;
                lrat_verified = ver.ok;
                if ver.ok {
                    "UNSAT".to_string()
                } else {
                    fallback_or_error = true;
                    "LRAT_FAIL".to_string()
                }
            } else {
                "DRAT_TRIM_FAIL".to_string()
            }
        }
        SolveStatus::Sat => "SAT".to_string(),
        SolveStatus::Timeout => "TIMEOUT".to_string(),
        SolveStatus::ProofSizeCap => "PROOF_CAP".to_string(),
        SolveStatus::BudgetStop => "BUDGET_STOP".to_string(),
        SolveStatus::CancelledSat => "CANCELLED".to_string(),
        SolveStatus::Error(rc) => {
            fallback_or_error = true;
            format!("ERROR_{}", rc)
        }
    };

    let _ = fs::remove_file(&cnf_path);
    let _ = fs::remove_file(&proof_path);
    let _ = fs::remove_file(&lrat_path);

    let total_cpu = raw.solver_sec + drat_trim_sec + lrat_check_sec;
    ArmRunRow {
        target_id: spec.target_id.clone(),
        leaf_idx,
        branch_tag: spec.branch_tag.clone(),
        arm_id: arm.arm_id.clone(),
        status: status_str,
        solve_cpu: raw.solver_sec,
        drat_trim_sec,
        lrat_check_sec,
        total_cpu,
        _conflicts: raw.conflicts,
        proof_bytes: raw.proof_bytes,
        raw_lrat_bytes,
        lrat_verified,
        fallback_or_error,
    }
}

fn sample_stratified_leaves(
    campaign_dir: &Path,
    specs_cache_dir: &Path,
    rng: &mut StdRng,
) -> Result<HashMap<String, Vec<LeafSpec>>, String> {
    let state_txt = fs::read_to_string(campaign_dir.join("state.json"))
        .map_err(|e| format!("Failed reading state.json: {}", e))?;
    let state: CampaignState = serde_json::from_str(&state_txt)
        .map_err(|e| format!("Failed parsing state.json: {}", e))?;

    let mut out: HashMap<String, Vec<LeafSpec>> = HashMap::new();

    // 1. kg3_f2_r12 (28 leaves: 14 lvl-5 + 10 lvl-6 from pending + 4 hard lvl-5 from recube_trees)
    {
        let mut chosen: Vec<LeafSpec> = Vec::new();
        if let Some(tm) = state.targets.get("kg3_f2_r12") {
            let mut lvl5: Vec<LeafSpec> = tm
                .pending_specs
                .iter()
                .filter(|s| !s.is_refutation && s.rec_level == 5)
                .cloned()
                .collect();
            let mut lvl6: Vec<LeafSpec> = tm
                .pending_specs
                .iter()
                .filter(|s| !s.is_refutation && s.rec_level == 6)
                .cloned()
                .collect();
            lvl5.shuffle(rng);
            lvl6.shuffle(rng);
            chosen.extend(lvl5.into_iter().take(14));
            chosen.extend(lvl6.into_iter().take(10));
        }
        // Add 4 hard timeout lvl-5 leaves from recube_trees_kg3_f2_r12.jsonl
        if let Ok(txt) = fs::read_to_string(campaign_dir.join("recube_trees_kg3_f2_r12.jsonl")) {
            let edges: Vec<RecubeTreeEdge> = txt
                .lines()
                .filter_map(|l| serde_json::from_str::<RecubeTreeEdge>(l).ok())
                .collect();
            let mut tag_lits: HashMap<String, Vec<i32>> = HashMap::new();
            for bid in 0..5 {
                tag_lits.insert(format!("kg3_f2_r12_b{:03}", bid), Vec::new());
            }
            for _ in 0..10 {
                let mut ch = false;
                for e in &edges {
                    if let Some(pl) = tag_lits.get(&e.parent_tag).cloned() {
                        for (ct, cl) in e.child_tags.iter().zip(e.cubes.iter()) {
                            if !tag_lits.contains_key(ct) {
                                let mut comb = pl.clone();
                                comb.extend_from_slice(cl);
                                tag_lits.insert(ct.clone(), comb);
                                ch = true;
                            }
                        }
                    }
                }
                if !ch {
                    break;
                }
            }
            let mut hard_lvl5: Vec<&RecubeTreeEdge> = edges
                .iter()
                .filter(|e| {
                    e.reason.is_some() && e.rec_level == 5 && tag_lits.contains_key(&e.parent_tag)
                })
                .collect();
            hard_lvl5.shuffle(rng);
            for e in hard_lvl5.into_iter().take(4) {
                chosen.push(LeafSpec {
                    target_id: "kg3_f2_r12".to_string(),
                    branch_id: e.branch_id,
                    branch_tag: e.parent_tag.clone(),
                    a_orbit_idx: None,
                    b_orbit_idx: None,
                    assume_minimal: true,
                    is_refutation: false,
                    refute_cubes: Vec::new(),
                    rec_level: e.rec_level,
                    cube_lits: tag_lits[&e.parent_tag].clone(),
                });
            }
        }
        out.insert("kg3_f2_r12".to_string(), chosen);
    }

    // 2. st3_f3_r7 (24 leaves stratified across rec_levels 0..4)
    {
        let mut chosen: Vec<LeafSpec> = Vec::new();
        if let Some(tm) = state.targets.get("st3_f3_r7") {
            let quotas = [(0usize, 4usize), (1, 5), (2, 5), (3, 5), (4, 5)];
            for (lvl, q) in quotas {
                let mut pool: Vec<LeafSpec> = tm
                    .pending_specs
                    .iter()
                    .filter(|s| !s.is_refutation && s.rec_level == lvl)
                    .cloned()
                    .collect();
                pool.shuffle(rng);
                chosen.extend(pool.into_iter().take(q));
            }
        }
        out.insert("st3_f3_r7".to_string(), chosen);
    }

    // 3. kt4_d1_f2_r11 (24 base branches sampled across 0..31)
    {
        let kt4_meta = specs_cache_dir.join("kt4_d1_f2_r11.json");
        let n_branches = if kt4_meta.exists() {
            fs::read_to_string(&kt4_meta)
                .ok()
                .and_then(|s| serde_json::from_str::<Value>(&s).ok())
                .and_then(|v| {
                    v.get("branch_specs")
                        .and_then(|b| b.as_array())
                        .map(|a| a.len())
                })
                .unwrap_or(31)
        } else {
            31
        };
        let mut bids: Vec<usize> = (0..n_branches).collect();
        bids.shuffle(rng);
        bids.truncate(24);
        bids.sort_unstable();
        let chosen: Vec<LeafSpec> = bids
            .into_iter()
            .map(|bid| LeafSpec {
                target_id: "kt4_d1_f2_r11".to_string(),
                branch_id: bid,
                branch_tag: format!("kt4_d1_f2_r11_b{:03}", bid),
                a_orbit_idx: None,
                b_orbit_idx: None,
                assume_minimal: true,
                is_refutation: false,
                refute_cubes: Vec::new(),
                rec_level: 0,
                cube_lits: Vec::new(),
            })
            .collect();
        out.insert("kt4_d1_f2_r11".to_string(), chosen);
    }

    Ok(out)
}

#[allow(clippy::too_many_arguments)]
fn benchmark_recube_depths(
    tools: &ToolPaths,
    cache: &Arc<BaseCnfCache>,
    tmp_dir: &Path,
    hard_leaves: &[LeafSpec],
    workers: usize,
    child_timeout_sec: f64,
) -> Value {
    outln!(
        "\n=== [bench-arms] Benchmarking recube_depth in {{2, 3, 4}} on {} hard leaves ===",
        hard_leaves.len()
    );

    let mut per_leaf_results: Vec<Value> = Vec::new();
    let mut depth_totals: HashMap<usize, (f64, usize, usize, usize)> = HashMap::new(); // (cpu, n_leaves, total_children, child_timeouts)

    for (li, spec) in hard_leaves.iter().enumerate() {
        let Ok(bd) = cache.get(&spec.target_id, spec.branch_id, spec.assume_minimal) else {
            continue;
        };
        let anchor_arm = if bd.meta.q == 2 {
            ArmConfig {
                arm_id: "kissat_unsat".to_string(),
                solver: SolverKind::Kissat,
                extra_flags: vec!["--unsat".to_string()],
                q_filter: Some(2),
                is_anchor: true,
            }
        } else {
            ArmConfig {
                arm_id: "cadical_unsat".to_string(),
                solver: SolverKind::Cadical,
                extra_flags: vec!["--unsat".to_string()],
                q_filter: Some(3),
                is_anchor: true,
            }
        };

        let mut leaf_depths = serde_json::Map::new();
        for &depth in &[2usize, 3, 4] {
            let cnf_p = tmp_dir.join(format!("rd_l{}_d{}.cnf", li, depth));
            let cub_p = tmp_dir.join(format!("rd_l{}_d{}.cubes", li, depth));
            if bd.write_leaf_cnf(&cnf_p, &spec.cube_lits, &[]).is_err() {
                continue;
            }
            let (ok_mc, mut cubes, mc_sec) = run_march_cu(tools, &cnf_p, &cub_p, depth, 15.0);
            let _ = fs::remove_file(&cnf_p);
            let used_fallback = !ok_mc || cubes.len() < 2;
            if used_fallback {
                let used: HashSet<i32> = spec.cube_lits.iter().map(|x| x.abs()).collect();
                let cands: Vec<i32> = bd
                    .meta
                    .layout
                    .fallback_cand_vars
                    .iter()
                    .copied()
                    .filter(|v| !used.contains(v))
                    .take(depth.min(3))
                    .collect();
                cubes = generate_tautology_cubes(&cands);
            }

            // Build tasks: 1 refutation + len(cubes) children
            let mut tasks: Vec<LeafSpec> = Vec::with_capacity(cubes.len() + 1);
            tasks.push(LeafSpec {
                target_id: spec.target_id.clone(),
                branch_id: spec.branch_id,
                branch_tag: format!("{}_d{}_ref", spec.branch_tag, depth),
                a_orbit_idx: None,
                b_orbit_idx: None,
                assume_minimal: spec.assume_minimal,
                is_refutation: true,
                refute_cubes: cubes.clone(),
                rec_level: spec.rec_level + 1,
                cube_lits: spec.cube_lits.clone(),
            });
            for (ci, cl) in cubes.iter().enumerate() {
                let mut combined = spec.cube_lits.clone();
                combined.extend_from_slice(cl);
                tasks.push(LeafSpec {
                    target_id: spec.target_id.clone(),
                    branch_id: spec.branch_id,
                    branch_tag: format!("{}_d{}_c{:03}", spec.branch_tag, depth, ci),
                    a_orbit_idx: None,
                    b_orbit_idx: None,
                    assume_minimal: spec.assume_minimal,
                    is_refutation: false,
                    refute_cubes: Vec::new(),
                    rec_level: spec.rec_level + 1,
                    cube_lits: combined,
                });
            }

            // Solve all children + refutation in parallel across workers
            let (tx_job, rx_job) = bounded::<(usize, LeafSpec)>(tasks.len().max(1));
            let (tx_res, rx_res) = bounded::<ArmRunRow>(tasks.len().max(1));
            for (ti, ts) in tasks.into_iter().enumerate() {
                let _ = tx_job.send((ti, ts));
            }
            drop(tx_job);

            let n_threads = workers.min(cubes.len() + 1).max(1);
            std::thread::scope(|s| {
                for _ in 0..n_threads {
                    let rx = rx_job.clone();
                    let tx = tx_res.clone();
                    let arm_c = anchor_arm.clone();
                    let cache_c = Arc::clone(cache);
                    s.spawn(move || {
                        while let Ok((ti, sp)) = rx.recv() {
                            let r = eval_single_arm_leaf(
                                tools,
                                &cache_c,
                                tmp_dir,
                                &sp,
                                &arm_c,
                                li * 1000 + depth * 100 + ti,
                                child_timeout_sec,
                            );
                            let _ = tx.send(r);
                        }
                    });
                }
            });
            drop(tx_res);

            let mut ref_cpu = 0.0;
            let mut children_cpu = 0.0;
            let mut children_solved = 0usize;
            let mut children_to = 0usize;
            for r in rx_res.iter() {
                if r.branch_tag.ends_with("_ref") {
                    ref_cpu += r.total_cpu;
                } else {
                    children_cpu += r.total_cpu;
                    if r.status == "UNSAT" || r.status == "SAT" {
                        children_solved += 1;
                    } else {
                        children_to += 1;
                    }
                }
            }
            let total_cpu = mc_sec + ref_cpu + children_cpu;
            let e = depth_totals.entry(depth).or_insert((0.0, 0, 0, 0));
            e.0 += total_cpu;
            e.1 += 1;
            e.2 += cubes.len();
            e.3 += children_to;

            leaf_depths.insert(
                format!("depth_{}", depth),
                json!({
                    "n_cubes": cubes.len(),
                    "used_fallback": used_fallback,
                    "march_cu_sec": (mc_sec * 1000.0).round() / 1000.0,
                    "ref_cpu_sec": (ref_cpu * 1000.0).round() / 1000.0,
                    "children_cpu_sec": (children_cpu * 100.0).round() / 100.0,
                    "total_cpu_sec": (total_cpu * 100.0).round() / 100.0,
                    "children_solved": children_solved,
                    "children_timeout": children_to,
                }),
            );
        }

        outln!(
            "  leaf {}:{} | d2={:.1}s (to={}) | d3={:.1}s (to={}) | d4={:.1}s (to={})",
            spec.target_id,
            spec.branch_tag,
            leaf_depths["depth_2"]["total_cpu_sec"]
                .as_f64()
                .unwrap_or(0.0),
            leaf_depths["depth_2"]["children_timeout"],
            leaf_depths["depth_3"]["total_cpu_sec"]
                .as_f64()
                .unwrap_or(0.0),
            leaf_depths["depth_3"]["children_timeout"],
            leaf_depths["depth_4"]["total_cpu_sec"]
                .as_f64()
                .unwrap_or(0.0),
            leaf_depths["depth_4"]["children_timeout"],
        );
        per_leaf_results.push(json!({
            "target_id": spec.target_id,
            "branch_tag": spec.branch_tag,
            "rec_level": spec.rec_level,
            "depths": Value::Object(leaf_depths),
        }));
    }

    let mut summary = serde_json::Map::new();
    for &d in &[2usize, 3, 4] {
        if let Some(&(tot_cpu, n_l, tot_ch, tot_to)) = depth_totals.get(&d) {
            summary.insert(
                format!("depth_{}", d),
                json!({
                    "n_leaves": n_l,
                    "total_cpu_sec": (tot_cpu * 100.0).round() / 100.0,
                    "mean_cpu_per_leaf": ((tot_cpu / n_l.max(1) as f64) * 100.0).round() / 100.0,
                    "total_children": tot_ch,
                    "total_child_timeouts": tot_to,
                    "child_timeout_rate": ((tot_to as f64 / tot_ch.max(1) as f64) * 10000.0).round() / 10000.0,
                }),
            );
        }
    }

    json!({
        "child_timeout_sec": child_timeout_sec,
        "summary_by_depth": Value::Object(summary),
        "per_leaf": per_leaf_results,
    })
}

#[allow(clippy::too_many_arguments)]
pub fn run_bench_arms(
    repo_root: &Path,
    campaign_dir: &Path,
    specs_cache_dir: &Path,
    base_cache_dir: &Path,
    tmp_dir: &Path,
    out_path: &Path,
    workers: usize,
    timeout_sec: f64,
    seed: u64,
) -> Result<(), String> {
    let t0 = Instant::now();
    fs::create_dir_all(tmp_dir).map_err(|e| e.to_string())?;
    let tools = ToolPaths::from_repo_root(repo_root);
    let cache = Arc::new(BaseCnfCache::new(
        repo_root.to_path_buf(),
        specs_cache_dir.to_path_buf(),
        base_cache_dir.to_path_buf(),
    ));
    let arms = default_candidate_arms();
    let mut rng = StdRng::seed_from_u64(seed);
    let samples = sample_stratified_leaves(campaign_dir, specs_cache_dir, &mut rng)?;

    // Preload base branch CNFs for all sampled leaves before spawning threads
    for (tid, leaves) in &samples {
        let mut bids: Vec<usize> = leaves
            .iter()
            .map(|s| s.branch_id)
            .collect::<HashSet<_>>()
            .into_iter()
            .collect();
        bids.sort_unstable();
        outln!(
            "[bench-arms] Preloading {} base branches for {} ({} sampled leaves)...",
            bids.len(),
            tid,
            leaves.len()
        );
        cache.preload_target_branches(tid, &bids, true)?;
    }

    // Build flat paired job queue: (leaf_idx, spec, arm) across all 3 targets so all 16 cores stay 100% saturated
    let mut jobs: Vec<(usize, LeafSpec, ArmConfig)> = Vec::new();
    for tid in ["kg3_f2_r12", "st3_f3_r7", "kt4_d1_f2_r11"] {
        if let Some(leaves) = samples.get(tid) {
            for (li, sp) in leaves.iter().enumerate() {
                for arm in &arms {
                    jobs.push((li, sp.clone(), arm.clone()));
                }
            }
        }
    }
    let total_jobs = jobs.len();
    outln!(
        "[bench-arms] Dispatching {} paired end-to-end jobs across {} workers (timeout={}s)...",
        total_jobs,
        workers,
        timeout_sec
    );

    let (tx_job, rx_job) = bounded::<(usize, LeafSpec, ArmConfig)>(total_jobs.max(1));
    let (tx_res, rx_res) = bounded::<ArmRunRow>(total_jobs.max(1));
    for j in jobs {
        let _ = tx_job.send(j);
    }
    drop(tx_job);

    std::thread::scope(|s| {
        for _ in 0..workers.max(1) {
            let rx = rx_job.clone();
            let tx = tx_res.clone();
            let cache_c = Arc::clone(&cache);
            let tools_c = tools.clone();
            s.spawn(move || {
                while let Ok((li, sp, arm)) = rx.recv() {
                    let row = eval_single_arm_leaf(
                        &tools_c,
                        &cache_c,
                        tmp_dir,
                        &sp,
                        &arm,
                        li,
                        timeout_sec,
                    );
                    let _ = tx.send(row);
                }
            });
        }
    });
    drop(tx_res);

    let mut all_rows: Vec<ArmRunRow> = Vec::with_capacity(total_jobs);
    for r in rx_res.iter() {
        all_rows.push(r);
    }

    // Aggregate paired metrics per target & arm
    let mut targets_report = serde_json::Map::new();
    let mut hard_candidates: Vec<LeafSpec> = Vec::new();

    for tid in ["kg3_f2_r12", "st3_f3_r7", "kt4_d1_f2_r11"] {
        let anchor_id = if tid == "st3_f3_r7" {
            "cadical_unsat"
        } else {
            "kissat_unsat"
        };
        let t_rows: Vec<&ArmRunRow> = all_rows.iter().filter(|r| r.target_id == tid).collect();

        // Anchor cost per leaf_idx
        let mut anchor_cost: HashMap<usize, (f64, bool)> = HashMap::new();
        for r in &t_rows {
            if r.arm_id == anchor_id {
                let solved = r.status == "UNSAT" || r.status == "SAT";
                let c = if solved { r.total_cpu } else { timeout_sec };
                anchor_cost.insert(r.leaf_idx, (c, solved));
            }
        }

        // Select hard leaves for recube_depth benchmark (highest anchor cost on this target)
        if let Some(leaves) = samples.get(tid) {
            let mut scored: Vec<(usize, f64)> = leaves
                .iter()
                .enumerate()
                .map(|(li, _)| {
                    let (c, _) = anchor_cost.get(&li).copied().unwrap_or((0.0, false));
                    (li, c)
                })
                .collect();
            scored.sort_by(|a, b| b.1.total_cmp(&a.1));
            let take_n = if tid == "kg3_f2_r12" {
                4
            } else if tid == "st3_f3_r7" {
                3
            } else {
                3
            };
            for (li, c) in scored.into_iter().take(take_n) {
                if c >= 5.0 {
                    hard_candidates.push(leaves[li].clone());
                }
            }
        }

        outln!(
            "\n=== [bench-arms] Target {} (anchor={}) ===",
            tid,
            anchor_id
        );
        let mut arm_summaries: Vec<Value> = Vec::new();
        for arm in &arms {
            let rows: Vec<&ArmRunRow> = t_rows
                .iter()
                .copied()
                .filter(|r| r.arm_id == arm.arm_id)
                .collect();
            let n = rows.len();
            let solved = rows
                .iter()
                .filter(|r| r.status == "UNSAT" || r.status == "SAT")
                .count();
            let verified = rows.iter().filter(|r| r.lrat_verified).count();
            let timeouts = rows
                .iter()
                .filter(|r| r.status == "TIMEOUT" || r.status == "PROOF_CAP")
                .count();
            let errors = rows.iter().filter(|r| r.fallback_or_error).count();

            let sum_solve: f64 = rows.iter().map(|r| r.solve_cpu).sum();
            let sum_dt: f64 = rows.iter().map(|r| r.drat_trim_sec).sum();
            let sum_lc: f64 = rows.iter().map(|r| r.lrat_check_sec).sum();
            let sum_tot: f64 = rows.iter().map(|r| r.total_cpu).sum();
            let sum_lrat_bytes: u64 = rows.iter().map(|r| r.raw_lrat_bytes).sum();
            let sum_proof_bytes: u64 = rows.iter().map(|r| r.proof_bytes).sum();

            // Paired log speedup on leaves solved by BOTH anchor and this arm, plus all-leaves censored
            let mut log_ratios_both = Vec::new();
            let mut log_ratios_all = Vec::new();
            let mut wins = 0usize;
            for r in &rows {
                let Some(&(ac, a_solved)) = anchor_cost.get(&r.leaf_idx) else {
                    continue;
                };
                let c_solved = r.status == "UNSAT" || r.status == "SAT";
                let cc = if c_solved { r.total_cpu } else { timeout_sec };
                let lr = ((ac + 0.05) / (cc + 0.05)).ln();
                log_ratios_all.push(lr);
                if a_solved && c_solved {
                    log_ratios_both.push(lr);
                    if cc < ac {
                        wins += 1;
                    }
                }
            }
            let mean_lr_both = if !log_ratios_both.is_empty() {
                log_ratios_both.iter().sum::<f64>() / log_ratios_both.len() as f64
            } else {
                0.0
            };
            let mean_lr_all = if !log_ratios_all.is_empty() {
                log_ratios_all.iter().sum::<f64>() / log_ratios_all.len() as f64
            } else {
                0.0
            };
            let std_lr = if log_ratios_all.len() > 1 {
                let var = log_ratios_all
                    .iter()
                    .map(|x| (x - mean_lr_all).powi(2))
                    .sum::<f64>()
                    / (log_ratios_all.len() - 1) as f64;
                var.sqrt()
            } else {
                0.0
            };
            let se_lr = std_lr / (log_ratios_all.len().max(1) as f64).sqrt();

            outln!(
                "  {:<24} solved={:2}/{:2} (ver={:2}, to={:2}, err={}) | solve={:6.1}s dt={:5.1}s lc={:4.1}s TOT={:6.1}s | log(base/arm)={:+.4} +/- {:.4} (both={:+.4}, n={}, wins={}) | lrat={:.1}MB",
                arm.arm_id,
                solved,
                n,
                verified,
                timeouts,
                errors,
                sum_solve,
                sum_dt,
                sum_lc,
                sum_tot,
                mean_lr_all,
                se_lr,
                mean_lr_both,
                log_ratios_both.len(),
                wins,
                sum_lrat_bytes as f64 / (1024.0 * 1024.0),
            );

            arm_summaries.push(json!({
                "arm_id": arm.arm_id,
                "solver": format!("{:?}", arm.solver).to_lowercase(),
                "extra_flags": arm.extra_flags,
                "n_leaves": n,
                "solved": solved,
                "lrat_verified": verified,
                "timeouts": timeouts,
                "fallback_or_errors": errors,
                "solve_cpu_sec": (sum_solve * 100.0).round() / 100.0,
                "drat_trim_cpu_sec": (sum_dt * 100.0).round() / 100.0,
                "lrat_check_cpu_sec": (sum_lc * 100.0).round() / 100.0,
                "total_cpu_sec": (sum_tot * 100.0).round() / 100.0,
                "mean_log_speedup_all": (mean_lr_all * 10000.0).round() / 10000.0,
                "se_log_speedup_all": (se_lr * 10000.0).round() / 10000.0,
                "mean_log_speedup_both_solved": (mean_lr_both * 10000.0).round() / 10000.0,
                "n_both_solved": log_ratios_both.len(),
                "paired_wins_vs_anchor": wins,
                "total_proof_bytes": sum_proof_bytes,
                "total_raw_lrat_bytes": sum_lrat_bytes,
            }));
        }

        targets_report.insert(
            tid.to_string(),
            json!({
                "anchor_arm": anchor_id,
                "n_sampled_leaves": samples.get(tid).map(|v| v.len()).unwrap_or(0),
                "arms": arm_summaries,
            }),
        );
    }

    // Run recube_depth benchmark on hard leaves
    let recube_report =
        benchmark_recube_depths(&tools, &cache, tmp_dir, &hard_candidates, workers, 45.0);

    let report = json!({
        "generated_utc": utc_now_iso(),
        "workers": workers,
        "timeout_sec": timeout_sec,
        "seed": seed,
        "total_wall_sec": (t0.elapsed().as_secs_f64() * 100.0).round() / 100.0,
        "targets": Value::Object(targets_report),
        "recube_depth_benchmark": recube_report,
    });

    atomic_write_json(out_path, &report, false).map_err(|e| e.to_string())?;
    outln!(
        "\nSaved Phase 2 arm benchmarks to {} in {:.1}s",
        out_path.display(),
        t0.elapsed().as_secs_f64()
    );
    Ok(())
}

// ---------------------------------------------------------------------------
// Deterministic Benchmark Suite (`frontier-orch bench-suite`)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
pub struct BenchSuiteConfig {
    pub repo_root: PathBuf,
    pub manifest_path: PathBuf,
    pub specs_cache_dir: PathBuf,
    pub base_cache_dir: PathBuf,
    pub tmp_dir: PathBuf,
    pub out_path: PathBuf,
    pub run_tag: String,
    pub suite: String,
    pub solver: String,
    pub extra_flags: Vec<String>,
    pub kg3_encoding: String,
    pub ss3_encoding: String,
    pub kt4_encoding: String,
    pub f3_encoding: String,
    pub workers: usize,
    pub pin_mode: PinMode,
    pub timeout_a: f64,
    pub timeout_b: f64,
    pub status_interval: f64,
}

#[derive(Debug, Clone, Deserialize)]
struct SuiteManifest {
    #[serde(default)]
    manifest_version: Option<u32>,
    #[serde(default)]
    suite_a: Vec<SuiteLeaf>,
    #[serde(default)]
    suite_b: Vec<SuiteLeaf>,
}

#[derive(Debug, Clone, Deserialize)]
struct SuiteLeaf {
    suite: String,
    target_id: String,
    branch_id: usize,
    branch_tag: String,
    assume_minimal: bool,
    rec_level: usize,
    cube_lits: Vec<i32>,
    weight: f64,
    #[serde(default)]
    expected_status: Option<String>,
    #[allow(dead_code)]
    #[serde(default)]
    historical_cpu_sec: Option<f64>,
}

#[derive(Debug, Clone)]
struct BenchSuiteRow {
    phase: String,
    suite: String,
    target_id: String,
    branch_id: usize,
    branch_tag: String,
    rec_level: usize,
    weight: f64,
    encoding: String,
    expected_status: Option<String>,
    status: String,
    solve_cpu: f64,
    trim_cpu: f64,
    check_cpu: f64,
    sat_verify_cpu: f64,
    total_cpu: f64,
    wall_sec: f64,
    conflicts: u64,
    decisions: u64,
    proof_bytes: u64,
    raw_lrat_bytes: u64,
    lrat_verified: bool,
    lrat_failure: bool,
    soundness_failure: bool,
    detail: String,
}

impl BenchSuiteRow {
    fn is_solved(&self) -> bool {
        self.status == "UNSAT" || self.status == "SAT"
    }

    fn is_timeout(&self) -> bool {
        self.status == "TIMEOUT" || self.status == "PROOF_CAP"
    }

    fn to_json(&self) -> Value {
        json!({
            "phase": self.phase,
            "suite": self.suite,
            "target_id": self.target_id,
            "branch_id": self.branch_id,
            "branch_tag": self.branch_tag,
            "rec_level": self.rec_level,
            "weight": self.weight,
            "encoding": self.encoding,
            "expected_status": self.expected_status,
            "status": self.status,
            "solve_cpu_s": round4(self.solve_cpu),
            "trim_cpu_s": round4(self.trim_cpu),
            "check_cpu_s": round4(self.check_cpu),
            "sat_verify_cpu_s": round4(self.sat_verify_cpu),
            "total_cpu_s": round4(self.total_cpu),
            "wall_s": round4(self.wall_sec),
            "conflicts": self.conflicts,
            "decisions": self.decisions,
            "proof_bytes": self.proof_bytes,
            "raw_lrat_bytes": self.raw_lrat_bytes,
            "lrat_verified": self.lrat_verified,
            "lrat_failure": self.lrat_failure,
            "soundness_failure": self.soundness_failure,
            "detail": if self.detail.is_empty() { Value::Null } else { json!(self.detail) },
        })
    }
}

fn round4(x: f64) -> f64 {
    (x * 10_000.0).round() / 10_000.0
}

fn sanitize_visualis_id(s: &str) -> String {
    let out: String = s
        .chars()
        .map(|c| {
            if c.is_ascii_alphanumeric() || c == '-' || c == '_' {
                c
            } else {
                '_'
            }
        })
        .take(80)
        .collect();
    if out.is_empty() {
        "bench_suite".to_string()
    } else {
        out
    }
}

fn resolve_bench_solver(
    name: &str,
    extra_flags: &[String],
) -> Result<(SolverKind, Vec<String>), String> {
    let (kind, mut flags) = match name {
        "kissat-smallproof" => (
            SolverKind::Kissat,
            vec![
                "--unsat".to_string(),
                "--vivifyeffort=250".to_string(),
                "--reduceint=500".to_string(),
            ],
        ),
        "kissat-unsat" => (SolverKind::Kissat, vec!["--unsat".to_string()]),
        "kissat-noelim" => (
            SolverKind::Kissat,
            vec!["--unsat".to_string(), "--eliminate=0".to_string()],
        ),
        "cadical-unsat" => (SolverKind::Cadical, vec!["--unsat".to_string()]),
        "cadical-default" => (SolverKind::Cadical, vec![]),
        "nodus-xor" => (SolverKind::Nodus, vec!["--xor".to_string()]),
        "nodus-noxor" => (SolverKind::Nodus, vec!["--no-xor".to_string()]),
        "nodus-unsat" => (
            SolverKind::Nodus,
            vec!["--unsat".to_string(), "--xor".to_string()],
        ),
        "nodus-unsat-noxor" => (
            SolverKind::Nodus,
            vec!["--unsat".to_string(), "--no-xor".to_string()],
        ),
        other => {
            return Err(format!(
                "Unsupported --solver '{other}' (expected kissat-smallproof|kissat-unsat|kissat-noelim|cadical-unsat|cadical-default|nodus-xor|nodus-noxor|nodus-unsat|nodus-unsat-noxor)"
            ));
        }
    };
    flags.extend(extra_flags.iter().cloned());
    Ok((kind, flags))
}

fn encoding_for_target<'a>(
    target_id: &str,
    q: u32,
    kg3_encoding: &str,
    ss3_encoding: &str,
    kt4_encoding: &str,
    f3_encoding: &str,
) -> Result<Option<&'a str>, String> {
    if q == 3 {
        match f3_encoding {
            "base" => Ok(None),
            "f3-v1" => Ok(Some(F3_SYMBOLIC_ENCODING)),
            "f3-v2" => Ok(Some(F3_SYMBOLIC_V2_ENCODING)),
            other => Err(format!("Unsupported --f3-encoding '{other}'")),
        }
    } else if target_id.starts_with("kg3_") {
        match kg3_encoding {
            "base" => Ok(None),
            "kg3-tight-v1" if target_id == KG3_TARGET => Ok(Some(KG3_ENCODING)),
            "kg3-tight-v1" => Err(format!(
                "Encoding 'kg3-tight-v1' is only valid for {KG3_TARGET}, not '{target_id}'"
            )),
            "symbolic" => Ok(Some(SYMBOLIC_ENCODING)),
            "symbolic-v2" => Ok(Some(SYMBOLIC_V2_ENCODING)),
            "symbolic-v3" => Ok(Some(SYMBOLIC_V3_ENCODING)),
            "symbolic-v4" => Ok(Some(SYMBOLIC_V4_ENCODING)),
            "auto" => Ok(Some(AUTO_ENCODING)),
            other => Err(format!("Unsupported --kg3-encoding '{other}'")),
        }
    } else if target_id.starts_with("ss3_") {
        match ss3_encoding {
            "base" => Ok(None),
            "symbolic" => Ok(Some(SYMBOLIC_ENCODING)),
            "symbolic-v2" => Ok(Some(SYMBOLIC_V2_ENCODING)),
            "symbolic-v3" => Ok(Some(SYMBOLIC_V3_ENCODING)),
            "symbolic-v4" => Ok(Some(SYMBOLIC_V4_ENCODING)),
            "auto" => Ok(Some(AUTO_ENCODING)),
            other => Err(format!("Unsupported --ss3-encoding '{other}'")),
        }
    } else if target_id.starts_with("kt4_") {
        match kt4_encoding {
            "base" => Ok(None),
            "symbolic" => Ok(Some(SYMBOLIC_ENCODING)),
            "symbolic-v2" => Ok(Some(SYMBOLIC_V2_ENCODING)),
            "symbolic-v3" => Ok(Some(SYMBOLIC_V3_ENCODING)),
            "symbolic-v4" => Ok(Some(SYMBOLIC_V4_ENCODING)),
            "auto" => Ok(Some(AUTO_ENCODING)),
            other => Err(format!("Unsupported --kt4-encoding '{other}'")),
        }
    } else {
        Ok(None)
    }
}

fn percentile_sorted(sorted: &[f64], p: f64) -> Option<f64> {
    if sorted.is_empty() {
        return None;
    }
    if sorted.len() == 1 {
        return Some(sorted[0]);
    }
    let idx = p.clamp(0.0, 1.0) * (sorted.len() - 1) as f64;
    let lo = idx.floor() as usize;
    let hi = idx.ceil() as usize;
    let frac = idx - lo as f64;
    Some(sorted[lo] * (1.0 - frac) + sorted[hi] * frac)
}

#[derive(Debug, Clone)]
struct SuiteStats {
    total: usize,
    completed: usize,
    solved: usize,
    unsat: usize,
    sat: usize,
    verified_lrat: usize,
    timeouts: usize,
    lrat_failures: usize,
    soundness_failures: usize,
    errors: usize,
    solve_cpu_s: f64,
    trim_cpu_s: f64,
    check_cpu_s: f64,
    sat_verify_cpu_s: f64,
    total_cpu_s: f64,
    wall_s: f64,
    closed_weight: f64,
    total_weight: f64,
    total_conflicts: u64,
    total_raw_lrat_bytes: u64,
    leaves_per_min: Option<f64>,
    weight_per_cpuh: Option<f64>,
    p50_lat_s: Option<f64>,
    p95_lat_s: Option<f64>,
    lrat_kib_leaf: Option<f64>,
    eff_par: Option<f64>,
    conflicts_kps: Option<f64>,
    timeout_pct: Option<f64>,
}

impl SuiteStats {
    fn from_rows(rows: &[&BenchSuiteRow], total: usize, wall_s: f64, total_weight: f64) -> Self {
        let completed = rows.len();
        let solved = rows.iter().filter(|r| r.is_solved()).count();
        let unsat = rows.iter().filter(|r| r.status == "UNSAT").count();
        let sat = rows.iter().filter(|r| r.status == "SAT").count();
        let verified_lrat = rows.iter().filter(|r| r.lrat_verified).count();
        let timeouts = rows.iter().filter(|r| r.is_timeout()).count();
        let lrat_failures = rows.iter().filter(|r| r.lrat_failure).count();
        let soundness_failures = rows.iter().filter(|r| r.soundness_failure).count();
        let errors = rows
            .iter()
            .filter(|r| {
                !r.is_solved() && !r.is_timeout() && !r.lrat_failure && !r.soundness_failure
            })
            .count();
        let solve_cpu_s: f64 = rows.iter().map(|r| r.solve_cpu).sum();
        let trim_cpu_s: f64 = rows.iter().map(|r| r.trim_cpu).sum();
        let check_cpu_s: f64 = rows.iter().map(|r| r.check_cpu).sum();
        let sat_verify_cpu_s: f64 = rows.iter().map(|r| r.sat_verify_cpu).sum();
        let total_cpu_s: f64 = rows.iter().map(|r| r.total_cpu).sum();
        let closed_weight: f64 = rows
            .iter()
            .filter(|r| r.is_solved())
            .map(|r| r.weight)
            .sum();
        let total_conflicts: u64 = rows.iter().map(|r| r.conflicts).sum();
        let total_raw_lrat_bytes: u64 = rows.iter().map(|r| r.raw_lrat_bytes).sum();

        let mut solved_lats: Vec<f64> = rows
            .iter()
            .filter(|r| r.is_solved())
            .map(|r| r.total_cpu)
            .collect();
        solved_lats.sort_by(|a, b| a.total_cmp(b));

        let leaves_per_min = (wall_s > 0.0).then(|| solved as f64 / (wall_s / 60.0));
        let weight_per_cpuh = (total_cpu_s > 0.0).then(|| closed_weight / (total_cpu_s / 3600.0));
        let p50_lat_s = percentile_sorted(&solved_lats, 0.50);
        let p95_lat_s = percentile_sorted(&solved_lats, 0.95);
        let lrat_kib_leaf = (verified_lrat > 0)
            .then(|| total_raw_lrat_bytes as f64 / 1024.0 / verified_lrat as f64);
        let eff_par = (wall_s > 0.0).then(|| total_cpu_s / wall_s);
        let conflicts_kps =
            (solve_cpu_s > 0.0).then(|| (total_conflicts as f64 / 1000.0) / solve_cpu_s);
        let timeout_pct = (completed > 0).then(|| 100.0 * timeouts as f64 / completed as f64);

        Self {
            total,
            completed,
            solved,
            unsat,
            sat,
            verified_lrat,
            timeouts,
            lrat_failures,
            soundness_failures,
            errors,
            solve_cpu_s,
            trim_cpu_s,
            check_cpu_s,
            sat_verify_cpu_s,
            total_cpu_s,
            wall_s,
            closed_weight,
            total_weight,
            total_conflicts,
            total_raw_lrat_bytes,
            leaves_per_min,
            weight_per_cpuh,
            p50_lat_s,
            p95_lat_s,
            lrat_kib_leaf,
            eff_par,
            conflicts_kps,
            timeout_pct,
        }
    }

    fn to_progress(&self) -> BenchProgress {
        BenchProgress {
            solved: self.solved,
            verified_lrat: self.verified_lrat,
            timeouts: self.timeouts,
            total: self.total,
            leaves_per_min: self.leaves_per_min,
            weight_per_cpuh: self.weight_per_cpuh,
            p50_lat_s: self.p50_lat_s,
            p95_lat_s: self.p95_lat_s,
            lrat_kib_leaf: self.lrat_kib_leaf,
            eff_par: self.eff_par,
            conflicts_kps: self.conflicts_kps,
            timeout_pct: self.timeout_pct,
        }
    }

    fn to_summary_meta(
        &self,
        run_tag: &str,
        suite: &str,
        solver: &str,
        encoding: &str,
        pin_mode: &str,
    ) -> BenchSummary {
        BenchSummary {
            run_tag: run_tag.to_string(),
            suite: suite.to_string(),
            solver: solver.to_string(),
            encoding: encoding.to_string(),
            pin_mode: pin_mode.to_string(),
            lrat_status: if self.lrat_failures == 0 && self.soundness_failures == 0 {
                "OK".to_string()
            } else {
                "FAIL".to_string()
            },
            solve_cpu_s: round4(self.solve_cpu_s),
            trim_cpu_s: round4(self.trim_cpu_s),
            check_cpu_s: round4(self.check_cpu_s),
            wall_s: round4(self.wall_s),
        }
    }

    fn to_json(&self) -> Value {
        json!({
            "total": self.total,
            "completed": self.completed,
            "solved": self.solved,
            "unsat": self.unsat,
            "sat": self.sat,
            "verified_lrat": self.verified_lrat,
            "timeouts": self.timeouts,
            "lrat_failures": self.lrat_failures,
            "soundness_failures": self.soundness_failures,
            "errors": self.errors,
            "solve_cpu_s": round4(self.solve_cpu_s),
            "trim_cpu_s": round4(self.trim_cpu_s),
            "check_cpu_s": round4(self.check_cpu_s),
            "sat_verify_cpu_s": round4(self.sat_verify_cpu_s),
            "total_cpu_s": round4(self.total_cpu_s),
            "wall_s": round4(self.wall_s),
            "closed_weight": self.closed_weight,
            "total_weight": self.total_weight,
            "total_conflicts": self.total_conflicts,
            "total_raw_lrat_bytes": self.total_raw_lrat_bytes,
            "leaves_per_min": self.leaves_per_min.map(round4),
            "weight_per_cpuh": self.weight_per_cpuh,
            "p50_lat_s": self.p50_lat_s.map(round4),
            "p95_lat_s": self.p95_lat_s.map(round4),
            "lrat_kib_leaf": self.lrat_kib_leaf.map(round4),
            "eff_par": self.eff_par.map(round4),
            "conflicts_kps": self.conflicts_kps.map(round4),
            "timeout_pct": self.timeout_pct.map(round4),
        })
    }
}

fn cleanup_stem_files(tmp_dir: &Path, stem: &str) {
    for ext in [
        "cnf", "drat", "lrat", "sout", "dtout", "dterr", "lcout", "lcerr",
    ] {
        let _ = fs::remove_file(tmp_dir.join(format!("{stem}.{ext}")));
    }
}

#[allow(clippy::too_many_arguments)]
fn eval_bench_suite_leaf(
    tools: &ToolPaths,
    cache: &BaseCnfCache,
    templates: Option<&Kg3Templates>,
    specs_cache_dir: &Path,
    tmp_dir: &Path,
    witness_dir: &Path,
    phase: &str,
    idx: usize,
    leaf: &SuiteLeaf,
    solver_kind: SolverKind,
    extra_flags: &[String],
    encoding: Option<&str>,
    timeout_sec: f64,
) -> BenchSuiteRow {
    let enc_label = encoding.unwrap_or("base").to_string();
    let base_row = |status: String, detail: String, lrat_failure: bool, soundness_failure: bool| {
        BenchSuiteRow {
            phase: phase.to_string(),
            suite: leaf.suite.clone(),
            target_id: leaf.target_id.clone(),
            branch_id: leaf.branch_id,
            branch_tag: leaf.branch_tag.clone(),
            rec_level: leaf.rec_level,
            weight: leaf.weight,
            encoding: enc_label.clone(),
            expected_status: leaf.expected_status.clone(),
            status,
            solve_cpu: 0.0,
            trim_cpu: 0.0,
            check_cpu: 0.0,
            sat_verify_cpu: 0.0,
            total_cpu: 0.0,
            wall_sec: 0.0,
            conflicts: 0,
            decisions: 0,
            proof_bytes: 0,
            raw_lrat_bytes: 0,
            lrat_verified: false,
            lrat_failure,
            soundness_failure,
            detail,
        }
    };

    let bd = match cache.get(&leaf.target_id, leaf.branch_id, leaf.assume_minimal) {
        Ok(b) => b,
        Err(e) => return base_row("CACHE_ERR".to_string(), e, false, false),
    };

    let spec = LeafSpec {
        target_id: leaf.target_id.clone(),
        branch_id: leaf.branch_id,
        branch_tag: leaf.branch_tag.clone(),
        a_orbit_idx: None,
        b_orbit_idx: None,
        assume_minimal: leaf.assume_minimal,
        is_refutation: false,
        refute_cubes: Vec::new(),
        rec_level: leaf.rec_level,
        cube_lits: leaf.cube_lits.clone(),
    };

    let stem = format!("bs_{}_{}_{}", std::process::id(), phase, idx);
    let cnf_path = tmp_dir.join(format!("{stem}.cnf"));
    let lrat_path = tmp_dir.join(format!("{stem}.lrat"));
    let proof_path = match solver_kind {
        SolverKind::Kissat => tmp_dir.join(format!("{stem}.drat")),
        SolverKind::Cadical | SolverKind::Nodus => lrat_path.clone(),
    };

    let (n_vars, _) = match cache.write_job(&bd, &spec, encoding, templates, &cnf_path) {
        Ok(x) => x,
        Err(e) => {
            cleanup_stem_files(tmp_dir, &stem);
            return base_row("WRITE_ERR".to_string(), e.to_string(), false, false);
        }
    };

    let dummy = AtomicBool::new(false);
    let deadline = Instant::now() + Duration::from_secs_f64(timeout_sec * 3.0 + 180.0);
    let max_bytes = 2_000_000_000u64;
    let t0 = Instant::now();

    let raw = run_solver_monitored(
        tools,
        solver_kind,
        extra_flags,
        &cnf_path,
        &proof_path,
        n_vars,
        timeout_sec,
        deadline,
        &dummy,
        &dummy,
        max_bytes,
    );

    let mut trim_cpu = 0.0;
    let mut check_cpu = 0.0;
    let mut sat_verify_cpu = 0.0;
    let mut raw_lrat_bytes = 0u64;
    let mut lrat_verified = false;
    let mut lrat_failure = false;
    let mut soundness_failure = false;
    let mut detail = String::new();

    let status = match raw.status {
        SolveStatus::Unsat => {
            let mut ok_for_lrat = true;
            if solver_kind == SolverKind::Kissat {
                let (dt_st, dt_s, dt_det) = run_drat_trim(
                    tools,
                    &cnf_path,
                    &proof_path,
                    &lrat_path,
                    (timeout_sec * 2.5).max(120.0),
                    deadline,
                    &dummy,
                    &dummy,
                    max_bytes,
                );
                trim_cpu = dt_s;
                if dt_st != "OK" {
                    ok_for_lrat = false;
                    lrat_failure = true;
                    detail = format!("{dt_st}: {dt_det}");
                }
            }
            if ok_for_lrat {
                let ver = verify_and_compress_lrat_opts(
                    tools, &cnf_path, &lrat_path, None, false, 120.0, deadline, &dummy, &dummy,
                    false,
                );
                check_cpu = ver.lrat_check_sec;
                raw_lrat_bytes = ver.raw_lrat_bytes;
                lrat_verified = ver.ok;
                if !ver.ok {
                    lrat_failure = true;
                    detail = format!("{}: {}", ver.status, ver.detail);
                    "LRAT_FAIL".to_string()
                } else if leaf.expected_status.as_deref() == Some("SAT") {
                    soundness_failure = true;
                    detail = "Expected SAT but got verified UNSAT".to_string();
                    "SOUNDNESS_FAIL".to_string()
                } else {
                    "UNSAT".to_string()
                }
            } else {
                "DRAT_TRIM_FAIL".to_string()
            }
        }
        SolveStatus::Sat => {
            if let Some(ref model_text) = raw.model_text {
                match verify_sat_model_rust(
                    tools,
                    &leaf.target_id,
                    leaf.branch_id,
                    leaf.assume_minimal,
                    specs_cache_dir,
                    &stem,
                    witness_dir,
                    tmp_dir,
                    model_text,
                    &mut sat_verify_cpu,
                ) {
                    Ok(w_file) => {
                        if !w_file.is_empty() {
                            let _ = fs::remove_file(&w_file);
                        }
                        if leaf.expected_status.as_deref() == Some("UNSAT") {
                            soundness_failure = true;
                            detail = "Expected UNSAT but got verified SAT".to_string();
                            "SOUNDNESS_FAIL".to_string()
                        } else {
                            "SAT".to_string()
                        }
                    }
                    Err(e) => {
                        soundness_failure = true;
                        detail = e;
                        "SAT_VERIFY_FAIL".to_string()
                    }
                }
            } else {
                soundness_failure = true;
                detail = "SAT returned without model text".to_string();
                "SAT_VERIFY_FAIL".to_string()
            }
        }
        SolveStatus::Timeout => "TIMEOUT".to_string(),
        SolveStatus::ProofSizeCap => "PROOF_CAP".to_string(),
        SolveStatus::BudgetStop => "BUDGET_STOP".to_string(),
        SolveStatus::CancelledSat => "CANCELLED".to_string(),
        SolveStatus::Error(rc) => {
            detail = format!("solver exit code {rc}");
            format!("ERROR_{rc}")
        }
    };

    let wall_sec = t0.elapsed().as_secs_f64();
    cleanup_stem_files(tmp_dir, &stem);
    let total_cpu = raw.solver_sec + trim_cpu + check_cpu + sat_verify_cpu;

    BenchSuiteRow {
        phase: phase.to_string(),
        suite: leaf.suite.clone(),
        target_id: leaf.target_id.clone(),
        branch_id: leaf.branch_id,
        branch_tag: leaf.branch_tag.clone(),
        rec_level: leaf.rec_level,
        weight: leaf.weight,
        encoding: enc_label,
        expected_status: leaf.expected_status.clone(),
        status,
        solve_cpu: raw.solver_sec,
        trim_cpu,
        check_cpu,
        sat_verify_cpu,
        total_cpu,
        wall_sec,
        conflicts: raw.conflicts,
        decisions: raw.decisions,
        proof_bytes: raw.proof_bytes,
        raw_lrat_bytes,
        lrat_verified,
        lrat_failure,
        soundness_failure,
        detail,
    }
}

fn format_opt(v: Option<f64>, prec: usize) -> String {
    match v {
        Some(x) if x.is_finite() => format!("{x:.prec$}"),
        _ => "-".to_string(),
    }
}

fn print_suite_line(label: &str, st: &SuiteStats) {
    outln!(
        "  {:<8} {:>3}/{:<3} (U={:<2} S={:<2} LRAT={:<2} TO={:<2} LFail={} SFail={}) | solve={:6.1}s trim={:5.1}s chk={:5.1}s wall={:5.1}s | par={:>5} l/m={:>6} p50={:>6}s p95={:>6}s KiB/l={:>6} k/s={:>6} to%={:>5}",
        label,
        st.solved,
        st.total,
        st.unsat,
        st.sat,
        st.verified_lrat,
        st.timeouts,
        st.lrat_failures,
        st.soundness_failures,
        st.solve_cpu_s,
        st.trim_cpu_s,
        st.check_cpu_s,
        st.wall_s,
        format_opt(st.eff_par, 2),
        format_opt(st.leaves_per_min, 1),
        format_opt(st.p50_lat_s, 3),
        format_opt(st.p95_lat_s, 3),
        format_opt(st.lrat_kib_leaf, 1),
        format_opt(st.conflicts_kps, 2),
        format_opt(st.timeout_pct, 1),
    );
}

#[allow(clippy::too_many_arguments)]
fn run_suite_phase(
    phase: &str,
    leaves: &[SuiteLeaf],
    timeout_sec: f64,
    workers: usize,
    cpus: &[usize],
    tools: &ToolPaths,
    cache: &Arc<BaseCnfCache>,
    templates: Option<&Arc<Kg3Templates>>,
    target_qs: &Arc<HashMap<String, u32>>,
    cfg: &BenchSuiteConfig,
    witness_dir: &Path,
    solver_kind: SolverKind,
    extra_flags: &[String],
    enc_label: &str,
    all_prev_rows: &[BenchSuiteRow],
    prev_wall_s: f64,
    total_all_leaves: usize,
    total_all_weight: f64,
    publisher: Option<&BenchPublisher>,
) -> Result<(Vec<BenchSuiteRow>, f64), String> {
    let n_leaves = leaves.len();
    if n_leaves == 0 {
        return Ok((Vec::new(), 0.0));
    }
    let n_workers = workers.max(1).min(n_leaves);
    let (tx_job, rx_job) = bounded::<(usize, SuiteLeaf)>(n_leaves.max(1));
    let (tx_res, rx_res) = bounded::<BenchSuiteRow>(n_leaves.max(1));
    for (idx, leaf) in leaves.iter().enumerate() {
        let _ = tx_job.send((idx, leaf.clone()));
    }
    drop(tx_job);

    let phase_start = Instant::now();
    let interval = Duration::from_secs_f64(cfg.status_interval.max(1.0));
    let mut next_emit = Instant::now() + interval;
    let mut phase_rows: Vec<BenchSuiteRow> = Vec::with_capacity(n_leaves);

    std::thread::scope(|s| {
        for w in 0..n_workers {
            let rx = rx_job.clone();
            let tx = tx_res.clone();
            let cache_c = Arc::clone(cache);
            let tmpl_c = templates.cloned();
            let tools_c = tools.clone();
            let specs_c = cfg.specs_cache_dir.clone();
            let tmp_c = cfg.tmp_dir.clone();
            let wit_c = witness_dir.to_path_buf();
            let flags_c = extra_flags.to_vec();
            let kg3_enc = cfg.kg3_encoding.clone();
            let ss3_enc = cfg.ss3_encoding.clone();
            let kt4_enc = cfg.kt4_encoding.clone();
            let f3_enc = cfg.f3_encoding.clone();
            let qs_c = Arc::clone(target_qs);
            let phase_c = phase.to_string();
            let pin_cpu = if cpus.is_empty() {
                None
            } else {
                Some(cpus[w % cpus.len()])
            };
            s.spawn(move || {
                if let Some(cpu) = pin_cpu {
                    let _ = pin_current_thread(cpu);
                    set_worker_pin_cpu(Some(cpu));
                }
                while let Ok((idx, leaf)) = rx.recv() {
                    let q = qs_c.get(&leaf.target_id).copied().unwrap_or(0);
                    let enc = encoding_for_target(
                        &leaf.target_id,
                        q,
                        &kg3_enc,
                        &ss3_enc,
                        &kt4_enc,
                        &f3_enc,
                    )
                    .ok()
                    .flatten();
                    let row = eval_bench_suite_leaf(
                        &tools_c,
                        &cache_c,
                        tmpl_c.as_deref(),
                        &specs_c,
                        &tmp_c,
                        &wit_c,
                        &phase_c,
                        idx,
                        &leaf,
                        solver_kind,
                        &flags_c,
                        enc,
                        timeout_sec,
                    );
                    let _ = tx.send(row);
                }
            });
        }
        drop(tx_res);

        loop {
            let wait = next_emit.saturating_duration_since(Instant::now());
            match rx_res.recv_timeout(wait) {
                Ok(row) => {
                    phase_rows.push(row);
                }
                Err(crossbeam_channel::RecvTimeoutError::Timeout) => {}
                Err(crossbeam_channel::RecvTimeoutError::Disconnected) => break,
            }
            if Instant::now() >= next_emit {
                if let Some(pub_) = publisher {
                    let comb_wall = prev_wall_s + phase_start.elapsed().as_secs_f64();
                    let mut comb_refs: Vec<&BenchSuiteRow> =
                        Vec::with_capacity(all_prev_rows.len() + phase_rows.len());
                    comb_refs.extend(all_prev_rows.iter());
                    comb_refs.extend(phase_rows.iter());
                    let st = SuiteStats::from_rows(
                        &comb_refs,
                        total_all_leaves,
                        comb_wall,
                        total_all_weight,
                    );
                    let _ = pub_.emit(
                        &st.to_progress(),
                        &st.to_summary_meta(
                            &cfg.run_tag,
                            phase,
                            &cfg.solver,
                            enc_label,
                            cfg.pin_mode.as_str(),
                        ),
                        "running",
                    );
                }
                next_emit = Instant::now() + interval;
            }
        }
    });

    let phase_wall = phase_start.elapsed().as_secs_f64();
    if let Some(pub_) = publisher {
        let comb_wall = prev_wall_s + phase_wall;
        let mut comb_refs: Vec<&BenchSuiteRow> =
            Vec::with_capacity(all_prev_rows.len() + phase_rows.len());
        comb_refs.extend(all_prev_rows.iter());
        comb_refs.extend(phase_rows.iter());
        let st = SuiteStats::from_rows(&comb_refs, total_all_leaves, comb_wall, total_all_weight);
        let _ = pub_.emit(
            &st.to_progress(),
            &st.to_summary_meta(
                &cfg.run_tag,
                phase,
                &cfg.solver,
                enc_label,
                cfg.pin_mode.as_str(),
            ),
            "running",
        );
    }

    Ok((phase_rows, phase_wall))
}

pub fn run_bench_suite(cfg: BenchSuiteConfig) -> Result<(), String> {
    let manifest_txt = fs::read_to_string(&cfg.manifest_path).map_err(|e| {
        format!(
            "Failed reading manifest {}: {e}",
            cfg.manifest_path.display()
        )
    })?;
    let manifest: SuiteManifest = serde_json::from_str(&manifest_txt).map_err(|e| {
        format!(
            "Failed parsing manifest {}: {e}",
            cfg.manifest_path.display()
        )
    })?;

    let (solver_kind, extra_flags) = resolve_bench_solver(&cfg.solver, &cfg.extra_flags)?;
    let run_a = matches!(cfg.suite.as_str(), "all" | "a");
    let run_b = matches!(cfg.suite.as_str(), "all" | "b");
    if !run_a && !run_b {
        return Err(format!(
            "Unsupported --suite '{}' (expected all|a|b)",
            cfg.suite
        ));
    }

    let leaves_a: &[SuiteLeaf] = if run_a { &manifest.suite_a } else { &[] };
    let leaves_b: &[SuiteLeaf] = if run_b { &manifest.suite_b } else { &[] };
    let total_all_leaves = leaves_a.len() + leaves_b.len();
    let total_all_weight: f64 = leaves_a
        .iter()
        .chain(leaves_b.iter())
        .map(|l| l.weight)
        .sum();

    // Validate encoding flags eagerly before preload.
    if !matches!(
        cfg.kg3_encoding.as_str(),
        "base" | "kg3-tight-v1" | "symbolic" | "symbolic-v2" | "symbolic-v3" | "symbolic-v4" | "auto"
    ) {
        return Err(format!("Unsupported --kg3-encoding '{}'", cfg.kg3_encoding));
    }
    if !matches!(
        cfg.ss3_encoding.as_str(),
        "base" | "symbolic" | "symbolic-v2" | "symbolic-v3" | "symbolic-v4" | "auto"
    ) {
        return Err(format!("Unsupported --ss3-encoding '{}'", cfg.ss3_encoding));
    }
    if !matches!(
        cfg.kt4_encoding.as_str(),
        "base" | "symbolic" | "symbolic-v2" | "symbolic-v3" | "symbolic-v4" | "auto"
    ) {
        return Err(format!("Unsupported --kt4-encoding '{}'", cfg.kt4_encoding));
    }
    if !matches!(cfg.f3_encoding.as_str(), "base" | "f3-v1" | "f3-v2") {
        return Err(format!("Unsupported --f3-encoding '{}'", cfg.f3_encoding));
    }

    let mut branch_modes: HashMap<(String, bool), BTreeSet<usize>> = HashMap::new();
    for leaf in leaves_a.iter().chain(leaves_b.iter()) {
        branch_modes
            .entry((leaf.target_id.clone(), leaf.assume_minimal))
            .or_default()
            .insert(leaf.branch_id);
    }

    fs::create_dir_all(&cfg.tmp_dir).map_err(|e| e.to_string())?;
    let witness_dir = cfg
        .tmp_dir
        .join(format!("witnesses_{}", std::process::id()));
    fs::create_dir_all(&witness_dir).map_err(|e| e.to_string())?;

    let tools = ToolPaths::from_repo_root(&cfg.repo_root);
    let cache = Arc::new(BaseCnfCache::new(
        cfg.repo_root.clone(),
        cfg.specs_cache_dir.clone(),
        cfg.base_cache_dir.clone(),
    ));

    // Preload base branches, KG3 templates, and symbolic contractions BEFORE starting timed clock.
    let t_preload = Instant::now();
    outln!(
        "[bench-suite] Preloading {} target/mode groups for run_tag={} solver={} suite={}...",
        branch_modes.len(),
        cfg.run_tag,
        cfg.solver,
        cfg.suite
    );
    let mut sorted_groups: Vec<((String, bool), BTreeSet<usize>)> =
        branch_modes.into_iter().collect();
    sorted_groups.sort_by(|a, b| a.0.cmp(&b.0));
    for ((tid, am), bids_set) in &sorted_groups {
        let bids: Vec<usize> = bids_set.iter().copied().collect();
        cache.preload_target_branches(tid, &bids, *am)?;
    }

    let mut target_qs_map: HashMap<String, u32> = HashMap::new();
    let mut need_kg3_templates = false;
    let mut symbolic_keys: BTreeSet<(String, usize, bool, &'static str)> = BTreeSet::new();
    for leaf in leaves_a.iter().chain(leaves_b.iter()) {
        let q = if let Some(&q) = target_qs_map.get(&leaf.target_id) {
            q
        } else {
            let q = cache
                .get(&leaf.target_id, leaf.branch_id, leaf.assume_minimal)?
                .meta
                .q;
            target_qs_map.insert(leaf.target_id.clone(), q);
            q
        };
        let enc = encoding_for_target(
            &leaf.target_id,
            q,
            &cfg.kg3_encoding,
            &cfg.ss3_encoding,
            &cfg.kt4_encoding,
            &cfg.f3_encoding,
        )?;
        if enc == Some(KG3_ENCODING) {
            need_kg3_templates = true;
        }
        if let Some(
            sym @ (SYMBOLIC_ENCODING | AUTO_ENCODING | SYMBOLIC_V2_ENCODING | SYMBOLIC_V3_ENCODING
            | SYMBOLIC_V4_ENCODING | F3_SYMBOLIC_ENCODING | F3_SYMBOLIC_V2_ENCODING),
        ) = enc
        {
            symbolic_keys.insert((
                leaf.target_id.clone(),
                leaf.branch_id,
                leaf.assume_minimal,
                sym,
            ));
        }
    }
    let target_qs = Arc::new(target_qs_map);

    let templates = if need_kg3_templates {
        Some(Arc::new(cache.kg3_templates()?))
    } else {
        None
    };
    for (tid, bid, am, enc) in &symbolic_keys {
        let bd = cache.get(tid, *bid, *am)?;
        let _ = cache.symbolic_contraction(&bd, enc)?;
    }
    let preload_sec = t_preload.elapsed().as_secs_f64();
    outln!(
        "[bench-suite] Preload complete in {:.2}s (kg3_templates={}, symbolic_preloaded={}).",
        preload_sec,
        templates.is_some(),
        symbolic_keys.len()
    );

    let has_f3 = target_qs.values().any(|&q| q == 3);
    let mut enc_label = match cfg.suite.as_str() {
        "a" => cfg.kg3_encoding.clone(),
        "b" if cfg.kt4_encoding == "base" => cfg.ss3_encoding.clone(),
        "b" => format!("ss3:{} kt4:{}", cfg.ss3_encoding, cfg.kt4_encoding),
        _ if cfg.kt4_encoding == "base" => {
            format!("kg3:{} ss3:{}", cfg.kg3_encoding, cfg.ss3_encoding)
        }
        _ => format!(
            "kg3:{} ss3:{} kt4:{}",
            cfg.kg3_encoding, cfg.ss3_encoding, cfg.kt4_encoding
        ),
    };
    if has_f3 {
        let all_f3 = !target_qs.is_empty() && target_qs.values().all(|&q| q == 3);
        if all_f3 {
            enc_label = format!("f3:{}", cfg.f3_encoding);
        } else {
            enc_label = format!("{enc_label} f3:{}", cfg.f3_encoding);
        }
    }
    let manifest_stem = cfg
        .manifest_path
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("suite_v1");
    let group_id = sanitize_visualis_id(manifest_stem);
    let publisher = BenchPublisher::open_from_env(
        &cfg.run_tag,
        &group_id,
        RunMeta {
            budget_s: None,
            cadence_s: Some(cfg.status_interval),
        },
    );

    let cpus = discover_cpus(cfg.pin_mode);
    let mut all_rows: Vec<BenchSuiteRow> = Vec::with_capacity(total_all_leaves);
    let mut wall_a = 0.0;
    let mut wall_b = 0.0;
    let mut suite_a_stats: Option<SuiteStats> = None;
    let mut suite_b_stats: Option<SuiteStats> = None;

    if run_a && !leaves_a.is_empty() {
        outln!(
            "[bench-suite] Phase suite_a: {} leaves, workers={}, pin_mode={}, timeout={}s",
            leaves_a.len(),
            cfg.workers,
            cfg.pin_mode.as_str(),
            cfg.timeout_a
        );
        let (rows_a, wa) = run_suite_phase(
            "suite_a",
            leaves_a,
            cfg.timeout_a,
            cfg.workers,
            &cpus,
            &tools,
            &cache,
            templates.as_ref(),
            &target_qs,
            &cfg,
            &witness_dir,
            solver_kind,
            &extra_flags,
            &enc_label,
            &all_rows,
            0.0,
            total_all_leaves,
            total_all_weight,
            publisher.as_ref(),
        )?;
        wall_a = wa;
        let refs_a: Vec<&BenchSuiteRow> = rows_a.iter().collect();
        let weight_a: f64 = leaves_a.iter().map(|l| l.weight).sum();
        suite_a_stats = Some(SuiteStats::from_rows(
            &refs_a,
            leaves_a.len(),
            wall_a,
            weight_a,
        ));
        all_rows.extend(rows_a);
    }

    if run_b && !leaves_b.is_empty() {
        outln!(
            "[bench-suite] Phase suite_b: {} leaves, workers={}, pin_mode={}, timeout={}s",
            leaves_b.len(),
            cfg.workers,
            cfg.pin_mode.as_str(),
            cfg.timeout_b
        );
        let (rows_b, wb) = run_suite_phase(
            "suite_b",
            leaves_b,
            cfg.timeout_b,
            cfg.workers,
            &cpus,
            &tools,
            &cache,
            templates.as_ref(),
            &target_qs,
            &cfg,
            &witness_dir,
            solver_kind,
            &extra_flags,
            &enc_label,
            &all_rows,
            wall_a,
            total_all_leaves,
            total_all_weight,
            publisher.as_ref(),
        )?;
        wall_b = wb;
        let refs_b: Vec<&BenchSuiteRow> = rows_b.iter().collect();
        let weight_b: f64 = leaves_b.iter().map(|l| l.weight).sum();
        suite_b_stats = Some(SuiteStats::from_rows(
            &refs_b,
            leaves_b.len(),
            wall_b,
            weight_b,
        ));
        all_rows.extend(rows_b);
    }

    let _ = fs::remove_dir_all(&witness_dir);

    let overall_wall = wall_a + wall_b;
    let all_refs: Vec<&BenchSuiteRow> = all_rows.iter().collect();
    let overall =
        SuiteStats::from_rows(&all_refs, total_all_leaves, overall_wall, total_all_weight);
    let failed_soundness = overall.lrat_failures > 0 || overall.soundness_failures > 0;

    if let Some(ref pub_) = publisher {
        let _ = pub_.emit(
            &overall.to_progress(),
            &overall.to_summary_meta(
                &cfg.run_tag,
                &cfg.suite,
                &cfg.solver,
                &enc_label,
                cfg.pin_mode.as_str(),
            ),
            if failed_soundness {
                "failed"
            } else {
                "completed"
            },
        );
    }

    let report = json!({
        "manifest_version": manifest.manifest_version,
        "manifest_path": cfg.manifest_path.display().to_string(),
        "generated_utc": utc_now_iso(),
        "run_tag": cfg.run_tag,
        "suite": cfg.suite,
        "solver": cfg.solver,
        "extra_flags": cfg.extra_flags,
        "kg3_encoding": cfg.kg3_encoding,
        "ss3_encoding": cfg.ss3_encoding,
        "kt4_encoding": cfg.kt4_encoding,
        "f3_encoding": cfg.f3_encoding,
        "workers": cfg.workers,
        "pin_mode": cfg.pin_mode.as_str(),
        "pinned_cpus_count": cpus.len(),
        "timeout_a": cfg.timeout_a,
        "timeout_b": cfg.timeout_b,
        "preload_sec": round4(preload_sec),
        "suite_a": suite_a_stats.as_ref().map(SuiteStats::to_json),
        "suite_b": suite_b_stats.as_ref().map(SuiteStats::to_json),
        "overall": overall.to_json(),
        "rows": all_rows.iter().map(BenchSuiteRow::to_json).collect::<Vec<_>>(),
    });
    atomic_write_json(&cfg.out_path, &report, false).map_err(|e| e.to_string())?;

    outln!(
        "\n=== [bench-suite] run_tag={} solver={} enc=[{}] pin={} preload={:.2}s ===",
        cfg.run_tag,
        cfg.solver,
        enc_label,
        cfg.pin_mode.as_str(),
        preload_sec
    );
    if let Some(ref st) = suite_a_stats {
        print_suite_line("suite_a", st);
    }
    if let Some(ref st) = suite_b_stats {
        print_suite_line("suite_b", st);
    }
    print_suite_line("overall", &overall);
    outln!("Saved report to {}", cfg.out_path.display());

    if failed_soundness {
        return Err(format!(
            "Correctness check failed: lrat_failures={}, soundness_failures={}",
            overall.lrat_failures, overall.soundness_failures
        ));
    }
    Ok(())
}
