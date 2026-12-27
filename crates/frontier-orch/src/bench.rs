use crate::cnf::BaseCnfCache;
use crate::solver::{
    generate_tautology_cubes, run_drat_trim, run_march_cu, run_solver_monitored,
    verify_and_compress_lrat, SolveStatus, ToolPaths,
};
use crate::types::{
    atomic_write_json, utc_now_iso, ArmConfig, CampaignState, LeafSpec, RecubeTreeEdge, SolverKind,
};
use crossbeam_channel::bounded;
use rand::rngs::StdRng;
use rand::seq::SliceRandom;
use rand::SeedableRng;
use serde_json::{json, Value};
use std::collections::{HashMap, HashSet};
use std::fs;
use std::path::Path;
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
                let ver = verify_and_compress_lrat(
                    tools, &cnf_path, &lrat_path, None, false, 120.0, deadline, &dummy, &dummy,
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
