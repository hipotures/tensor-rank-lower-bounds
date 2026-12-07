use crate::cnf::BaseBranchData;
use crate::features::{
    infer_parent_tag, CausalHistoryTracker, ParentContext, N_TOTAL_FEATURES,
};
use crate::ml::{FastGbdt, GbdtLoss, GbdtParams, RidgeRegressor};
use crate::types::{
    append_jsonl, utc_now_iso, ArmConfig, ArmDecision, ControllerMode, LeafSpec, SolverKind,
};
use rand::rngs::StdRng;
use rand::{Rng, SeedableRng};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::collections::{HashMap, VecDeque};
use std::path::PathBuf;
use std::time::Instant;

const WARM_START_MIN_LEAVES: usize = 300;
const BANDIT_GAMMA: f64 = 0.995;
const SLIDING_PAIR_WINDOW: usize = 20;
const MAX_TRAIN_BUFFER: usize = 4000;

/// Empirically pruned arm portfolio from Phase 2 paired A/B benchmarks.
/// Strictly dominated arms and unstable `cadical_unsat_factor` (19/28 errors) are excluded.
pub fn portfolio_for_field(q: u32) -> Vec<ArmConfig> {
    if q == 2 {
        vec![
            ArmConfig {
                arm_id: "kissat_unsat".to_string(),
                solver: SolverKind::Kissat,
                extra_flags: vec!["--unsat".to_string()],
                q_filter: Some(2),
                is_anchor: true,
            },
            ArmConfig {
                arm_id: "kissat_unsat_noelim".to_string(),
                solver: SolverKind::Kissat,
                extra_flags: vec!["--unsat".to_string(), "--eliminate=0".to_string()],
                q_filter: Some(2),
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
                q_filter: Some(2),
                is_anchor: false,
            },
            ArmConfig {
                arm_id: "cadical_unsat".to_string(),
                solver: SolverKind::Cadical,
                extra_flags: vec!["--unsat".to_string()],
                q_filter: Some(2),
                is_anchor: false,
            },
        ]
    } else {
        vec![
            ArmConfig {
                arm_id: "cadical_unsat".to_string(),
                solver: SolverKind::Cadical,
                extra_flags: vec!["--unsat".to_string()],
                q_filter: Some(3),
                is_anchor: true,
            },
            ArmConfig {
                arm_id: "cadical_unsat_vivify".to_string(),
                solver: SolverKind::Cadical,
                extra_flags: vec![
                    "--unsat".to_string(),
                    "--vivifyeffort=200".to_string(),
                    "--shrink=0".to_string(),
                ],
                q_filter: Some(3),
                is_anchor: false,
            },
            ArmConfig {
                arm_id: "cadical_default".to_string(),
                solver: SolverKind::Cadical,
                extra_flags: vec![],
                q_filter: Some(3),
                is_anchor: false,
            },
            ArmConfig {
                arm_id: "kissat_unsat_noelim".to_string(),
                solver: SolverKind::Kissat,
                extra_flags: vec!["--unsat".to_string(), "--eliminate=0".to_string()],
                q_filter: Some(3),
                is_anchor: false,
            },
        ]
    }
}

pub fn anchor_arm_for_field(q: u32) -> ArmConfig {
    portfolio_for_field(q)
        .into_iter()
        .find(|a| a.is_anchor)
        .unwrap()
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ArmStats {
    pub arm_id: String,
    pub is_anchor: bool,
    pub total_runs: u64,
    pub exploit_runs: u64,
    pub explore_runs: u64,
    pub fallback_runs: u64,
    pub timeout_runs: u64,
    pub demoted: bool,
    pub demote_reason: Option<String>,
    /// Discounted reward statistics: reward = log(C_anchor / C_arm)
    pub disc_n: f64,
    pub disc_sum_r: f64,
    pub disc_sum_r2: f64,
    /// Discounted log(1 + C_eff) cost
    pub disc_cost_n: f64,
    pub disc_sum_log_cost: f64,
    /// Sliding window of paired log-speedup vs anchor
    pub recent_paired_r: VecDeque<f64>,
    pub paired_wins: u64,
    pub paired_total: u64,
}

impl ArmStats {
    fn new(arm: &ArmConfig) -> Self {
        Self {
            arm_id: arm.arm_id.clone(),
            is_anchor: arm.is_anchor,
            total_runs: 0,
            exploit_runs: 0,
            explore_runs: 0,
            fallback_runs: 0,
            timeout_runs: 0,
            demoted: false,
            demote_reason: None,
            disc_n: 0.0,
            disc_sum_r: 0.0,
            disc_sum_r2: 0.0,
            disc_cost_n: 0.0,
            disc_sum_log_cost: 0.0,
            recent_paired_r: VecDeque::with_capacity(SLIDING_PAIR_WINDOW + 1),
            paired_wins: 0,
            paired_total: 0,
        }
    }

    pub fn mean_reward(&self) -> f64 {
        if self.disc_n > 1e-6 {
            self.disc_sum_r / self.disc_n
        } else {
            0.0
        }
    }

    pub fn fallback_rate(&self) -> f64 {
        if self.total_runs == 0 {
            0.0
        } else {
            self.fallback_runs as f64 / self.total_runs as f64
        }
    }

    fn update_cost(&mut self, log_cost: f64) {
        self.disc_cost_n = self.disc_cost_n * BANDIT_GAMMA + 1.0;
        self.disc_sum_log_cost = self.disc_sum_log_cost * BANDIT_GAMMA + log_cost;
    }

    fn update_paired_reward(&mut self, r: f64, weight: f64) {
        let r_clamped = r.clamp(-3.0, 3.0);
        self.disc_n = self.disc_n * BANDIT_GAMMA + weight;
        self.disc_sum_r = self.disc_sum_r * BANDIT_GAMMA + weight * r_clamped;
        self.disc_sum_r2 = self.disc_sum_r2 * BANDIT_GAMMA + weight * r_clamped * r_clamped;
        self.paired_total += 1;
        if r_clamped > 0.0 {
            self.paired_wins += 1;
        }
        if self.recent_paired_r.len() >= SLIDING_PAIR_WINDOW {
            self.recent_paired_r.pop_front();
        }
        self.recent_paired_r.push_back(r_clamped);
    }

    fn sample_thompson(&self, rng: &mut StdRng) -> f64 {
        if self.is_anchor {
            return 0.0;
        }
        // Normal-inverse-gamma approximate posterior draw around discounted paired reward
        let prior_n = 1.5;
        let post_n = prior_n + self.disc_n;
        let mean = self.disc_sum_r / post_n;
        let var_emp = if self.disc_n > 2.0 {
            ((self.disc_sum_r2 / self.disc_n) - (self.disc_sum_r / self.disc_n).powi(2)).max(0.04)
        } else {
            0.25
        };
        let std = (var_emp / post_n).sqrt();
        // Box-Muller draw
        let u1: f64 = rng.gen::<f64>().max(1e-12);
        let u2: f64 = rng.gen::<f64>();
        let z = (-2.0 * u1.ln()).sqrt() * (2.0 * std::f64::consts::PI * u2).cos();
        mean + std * z
    }
}

#[derive(Debug, Clone)]
struct TrainSample {
    features: [f64; N_TOTAL_FEATURES],
    arm_id: String,
    log_c_eff: f64,
    is_tail: f64,
    is_recubed: f64,
}

#[derive(Debug, Clone)]
struct ExploreCandidate {
    spec: LeafSpec,
    exploit_arm_id: String,
    exploit_c_eff: f64,
    exploit_features: [f64; N_TOTAL_FEATURES],
}

#[derive(Debug, Clone)]
pub struct LeafOutcome {
    pub status: String,
    pub solve_cpu_sec: f64,
    pub drat_trim_sec: f64,
    pub lrat_check_sec: f64,
    pub zstd_sec: f64,
    #[allow(dead_code)]
    pub conflicts: u64,
    pub recubed: bool,
    pub fallback_triggered: bool,
    pub n_children_spawned: usize,
}

impl LeafOutcome {
    pub fn total_measured_cpu(&self) -> f64 {
        self.solve_cpu_sec + self.drat_trim_sec + self.lrat_check_sec + self.zstd_sec
    }
}

struct TargetControllerState {
    q: u32,
    arms: Vec<ArmConfig>,
    arm_stats: HashMap<String, ArmStats>,
    history: CausalHistoryTracker,
    parent_info: HashMap<String, ParentContext>,
    train_buf: VecDeque<TrainSample>,
    explore_pool: VecDeque<ExploreCandidate>,
    exploit_leaves_done: usize,
    leaves_since_refit: usize,
    total_timeouts: usize,
    recent_recube_flags: VecDeque<(bool, usize)>, // (recubed, n_children)
    avg_child_cpu: f64,
    /// Tier-2 warm-start models
    base_cost_model: Option<FastGbdt>,
    arm_delta_models: HashMap<String, RidgeRegressor>,
    tail_clf: Option<FastGbdt>,
    recube_clf: Option<FastGbdt>,
    refit_count: usize,
    last_refit_ms: f64,
}

impl TargetControllerState {
    fn new(q: u32) -> Self {
        let arms = portfolio_for_field(q);
        let mut arm_stats = HashMap::new();
        for a in &arms {
            arm_stats.insert(a.arm_id.clone(), ArmStats::new(a));
        }
        Self {
            q,
            arms,
            arm_stats,
            history: CausalHistoryTracker::default(),
            parent_info: HashMap::new(),
            train_buf: VecDeque::with_capacity(MAX_TRAIN_BUFFER + 1),
            explore_pool: VecDeque::with_capacity(65),
            exploit_leaves_done: 0,
            leaves_since_refit: 0,
            total_timeouts: 0,
            recent_recube_flags: VecDeque::with_capacity(201),
            avg_child_cpu: 5.0,
            base_cost_model: None,
            arm_delta_models: HashMap::new(),
            tail_clf: None,
            recube_clf: None,
            refit_count: 0,
            last_refit_ms: 0.0,
        }
    }

    fn anchor_id(&self) -> String {
        self.arms
            .iter()
            .find(|a| a.is_anchor)
            .map(|a| a.arm_id.clone())
            .unwrap_or_else(|| {
                if self.q == 2 {
                    "kissat_unsat".to_string()
                } else {
                    "cadical_unsat".to_string()
                }
            })
    }

    fn effective_branching_factor(&self) -> f64 {
        if self.recent_recube_flags.len() < 20 {
            return 1.5; // Conservative until enough observations exist
        }
        let tot_children: usize = self
            .recent_recube_flags
            .iter()
            .filter(|(r, _)| *r)
            .map(|(_, nc)| *nc)
            .sum();
        tot_children as f64 / self.recent_recube_flags.len() as f64
    }

    fn active_arms(&self) -> Vec<&ArmConfig> {
        self.arms
            .iter()
            .filter(|a| {
                a.is_anchor
                    || !self
                        .arm_stats
                        .get(&a.arm_id)
                        .map(|s| s.demoted)
                        .unwrap_or(false)
            })
            .collect()
    }

    fn check_guardrails(&mut self, arm_id: &str) -> Option<String> {
        let Some(st) = self.arm_stats.get_mut(arm_id) else {
            return None;
        };
        if st.is_anchor || st.demoted {
            return None;
        }
        // Guardrail 1: fallback rate > 3% (after >= 10 runs, or >= 3 fallbacks early)
        if (st.total_runs >= 10 && st.fallback_rate() > 0.03) || st.fallback_runs >= 3 {
            let reason = format!(
                "fallback_rate={:.1}% ({}/{})",
                100.0 * st.fallback_rate(),
                st.fallback_runs,
                st.total_runs
            );
            st.demoted = true;
            st.demote_reason = Some(reason.clone());
            return Some(reason);
        }
        // Guardrail 2: negative sliding-window paired log-speedup vs anchor
        if st.recent_paired_r.len() >= 8 {
            let mean_r = st.recent_paired_r.iter().sum::<f64>() / st.recent_paired_r.len() as f64;
            if mean_r < -0.05 {
                let reason = format!(
                    "neg_paired_log_speedup={:+.4} (n={})",
                    mean_r,
                    st.recent_paired_r.len()
                );
                st.demoted = true;
                st.demote_reason = Some(reason.clone());
                return Some(reason);
            }
        }
        None
    }

    fn refit(&mut self) -> Option<Value> {
        if self.train_buf.len() < WARM_START_MIN_LEAVES {
            return None;
        }
        let t0 = Instant::now();
        let n = self.train_buf.len();
        let x_refs: Vec<&[f64]> = self
            .train_buf
            .iter()
            .map(|s| s.features.as_slice())
            .collect();
        let y_cost: Vec<f64> = self.train_buf.iter().map(|s| s.log_c_eff).collect();
        let z_tail: Vec<f64> = self.train_buf.iter().map(|s| s.is_tail).collect();
        let z_rec: Vec<f64> = self.train_buf.iter().map(|s| s.is_recubed).collect();

        let base_reg = FastGbdt::fit(
            &x_refs,
            &y_cost,
            GbdtParams {
                n_estimators: 35,
                learning_rate: 0.08,
                max_depth: 3,
                min_samples_leaf: 20,
                l2_leaf: 10.0,
                n_bins: 16,
                loss: GbdtLoss::Mse,
            },
        );
        let base_preds = base_reg.predict_batch(&x_refs);

        // Fit per-arm residual Ridge regressors on arms with >= 25 observations
        let mut arm_deltas = HashMap::new();
        for arm in &self.arms {
            let mut ax = Vec::new();
            let mut ar = Vec::new();
            for (i, s) in self.train_buf.iter().enumerate() {
                if s.arm_id == arm.arm_id {
                    ax.push(s.features.as_slice());
                    ar.push(s.log_c_eff - base_preds[i]);
                }
            }
            if ax.len() >= 25 {
                arm_deltas.insert(arm.arm_id.clone(), RidgeRegressor::fit(&ax, &ar, 50.0));
            }
        }

        let n_tail_pos = z_tail.iter().filter(|&&v| v > 0.5).count();
        let tail_clf = if n_tail_pos >= 10 && n_tail_pos + 10 <= n {
            Some(FastGbdt::fit(
                &x_refs,
                &z_tail,
                GbdtParams {
                    n_estimators: 35,
                    learning_rate: 0.08,
                    max_depth: 3,
                    min_samples_leaf: 20,
                    l2_leaf: 10.0,
                    n_bins: 16,
                    loss: GbdtLoss::LogLoss,
                },
            ))
        } else {
            None
        };

        let n_rec_pos = z_rec.iter().filter(|&&v| v > 0.5).count();
        let recube_clf = if n_rec_pos >= 10 && n_rec_pos + 10 <= n {
            Some(FastGbdt::fit(
                &x_refs,
                &z_rec,
                GbdtParams {
                    n_estimators: 35,
                    learning_rate: 0.08,
                    max_depth: 3,
                    min_samples_leaf: 20,
                    l2_leaf: 10.0,
                    n_bins: 16,
                    loss: GbdtLoss::LogLoss,
                },
            ))
        } else {
            None
        };

        let ms = t0.elapsed().as_secs_f64() * 1000.0;
        self.base_cost_model = Some(base_reg);
        self.arm_delta_models = arm_deltas;
        self.tail_clf = tail_clf;
        self.recube_clf = recube_clf;
        self.refit_count += 1;
        self.last_refit_ms = ms;
        self.leaves_since_refit = 0;

        Some(json!({
            "n_samples": n,
            "refit_ms": (ms * 100.0).round() / 100.0,
            "refit_count": self.refit_count,
            "n_arm_delta_models": self.arm_delta_models.len(),
            "has_tail_clf": self.tail_clf.is_some(),
            "has_recube_clf": self.recube_clf.is_some(),
        }))
    }
}

pub struct AdaptiveController {
    pub mode: ControllerMode,
    pub refit_interval_sec: f64,
    pub explore_workers: usize,
    pub default_ss3_timeout: f64,
    pub default_hard_timeout: f64,
    pub default_recube_depth: usize,
    pub max_rec_level: usize,
    pub enable_bcp0: bool,
    pub events_log_path: Option<PathBuf>,
    targets: HashMap<String, TargetControllerState>,
    last_refit_time: Instant,
    rng: StdRng,
    pub total_explore_cpu_sec: f64,
    pub total_explore_jobs: u64,
    pub total_refit_ms: f64,
    pub guardrail_demotions: u64,
    pub shadow_disagreements: u64,
    pub total_decisions: u64,
}

impl AdaptiveController {
    #[allow(clippy::too_many_arguments)]
    pub fn new(
        mode: ControllerMode,
        refit_interval_sec: f64,
        explore_workers: usize,
        default_ss3_timeout: f64,
        default_hard_timeout: f64,
        default_recube_depth: usize,
        max_rec_level: usize,
        events_log_path: Option<PathBuf>,
    ) -> Self {
        Self {
            mode,
            refit_interval_sec,
            explore_workers,
            default_ss3_timeout,
            default_hard_timeout,
            default_recube_depth,
            max_rec_level,
            enable_bcp0: true, // Proven +0.05-0.06 R2 at 0.038 ms/leaf in Phase 1!
            events_log_path,
            targets: HashMap::new(),
            last_refit_time: Instant::now(),
            rng: StdRng::seed_from_u64(0xA11CE_2026),
            total_explore_cpu_sec: 0.0,
            total_explore_jobs: 0,
            total_refit_ms: 0.0,
            guardrail_demotions: 0,
            shadow_disagreements: 0,
            total_decisions: 0,
        }
    }

    fn ensure_target(&mut self, tid: &str, q: u32) -> &mut TargetControllerState {
        self.targets
            .entry(tid.to_string())
            .or_insert_with(|| TargetControllerState::new(q))
    }

    pub fn register_recube_parent(
        &mut self,
        tid: &str,
        q: u32,
        parent_tag: &str,
        reason: &str,
        n_cubes: usize,
        parent_cpu_sec: f64,
        parent_conflicts: u64,
        child_tags: &[String],
        cubes: &[Vec<i32>],
    ) {
        let ts = self.ensure_target(tid, q);
        for (ctag, clits) in child_tags.iter().zip(cubes.iter()) {
            ts.parent_info.insert(
                ctag.clone(),
                ParentContext {
                    parent_tag: parent_tag.to_string(),
                    parent_recubed: true,
                    parent_lrat_cap: reason == "LRAT_SIZE_CAP" || reason == "PROOF_SIZE_CAP",
                    parent_n_cubes: n_cubes,
                    parent_cpu_sec,
                    parent_conflicts,
                    last_step_lits: clits.clone(),
                },
            );
        }
    }

    fn base_timeout_for(&self, tid: &str, is_refutation: bool) -> f64 {
        let t = if tid == "ss3_f2_r10" {
            self.default_ss3_timeout
        } else {
            self.default_hard_timeout
        };
        if is_refutation {
            t.max(120.0)
        } else {
            t
        }
    }

    pub fn decide(
        &mut self,
        tid: &str,
        q: u32,
        spec: &LeafSpec,
        branch_data: &BaseBranchData,
        pending_count: usize,
        solver_override: &str,
    ) -> (ArmDecision, [f64; N_TOTAL_FEATURES]) {
        let base_to = self.base_timeout_for(tid, spec.is_refutation);

        // Anchor / baseline decision matching `--solver <solver_override>`
        let baseline_arm = match solver_override {
            "cadical" => ArmConfig {
                arm_id: "cadical_default".to_string(),
                solver: SolverKind::Cadical,
                extra_flags: vec![],
                q_filter: None,
                is_anchor: true,
            },
            "cadical-unsat" => ArmConfig {
                arm_id: "cadical_unsat".to_string(),
                solver: SolverKind::Cadical,
                extra_flags: vec!["--unsat".to_string()],
                q_filter: None,
                is_anchor: true,
            },
            "kissat-unsat" => ArmConfig {
                arm_id: "kissat_unsat".to_string(),
                solver: SolverKind::Kissat,
                extra_flags: vec!["--unsat".to_string()],
                q_filter: None,
                is_anchor: true,
            },
            _ => anchor_arm_for_field(q),
        };

        // Mode Off or refutation tasks: zero ML overhead, pure baseline routing
        if self.mode == ControllerMode::Off || spec.is_refutation {
            let dec = ArmDecision {
                arm_id: baseline_arm.arm_id,
                solver: baseline_arm.solver,
                extra_solver_flags: baseline_arm.extra_flags,
                timeout_sec: base_to,
                recube_depth: self.default_recube_depth,
                is_explore: false,
                early_recube: false,
                expected_cpu_sec: 0.0,
                p_timeout: 0.0,
            };
            return (dec, [0.0; N_TOTAL_FEATURES]);
        }

        let enable_bcp0 = self.enable_bcp0;
        let max_rec_lvl = self.max_rec_level;
        let def_depth = self.default_recube_depth;

        let ts = self.targets.entry(tid.to_string()).or_insert_with(|| TargetControllerState::new(q));
        let pctx = ts
            .parent_info
            .get(&spec.branch_tag)
            .cloned()
            .unwrap_or_else(|| ParentContext {
                parent_tag: infer_parent_tag(&spec.branch_tag),
                parent_n_cubes: 16,
                ..Default::default()
            });

        let (features, bcp_opt) = ts.history.extract_features(
            branch_data,
            spec.branch_id,
            &spec.branch_tag,
            spec.rec_level,
            &spec.cube_lits,
            &pctx,
            enable_bcp0,
        );

        let bcp_conflict = bcp_opt.map(|b| b.conflict > 0.5).unwrap_or(false);

        // Predict expected CPU and timeout probability
        let exp_log_cpu = ts
            .base_cost_model
            .as_ref()
            .map(|m| m.predict_one(&features))
            .unwrap_or(ts.history.global_ema_y);
        let expected_cpu_sec = (exp_log_cpu.exp() - 1.0).max(0.0);

        let p_timeout = ts
            .recube_clf
            .as_ref()
            .map(|m| m.predict_one(&features))
            .unwrap_or_else(|| {
                ts.tail_clf
                    .as_ref()
                    .map(|m| 0.5 * m.predict_one(&features))
                    .unwrap_or(ts.history.global_ema_r)
            });

        // Select best active arm (Tier 2 contextual regressor if warm, else Tier 1 discounted bandit)
        let chosen_arm: ArmConfig = if ts.exploit_leaves_done >= WARM_START_MIN_LEAVES
            && ts.base_cost_model.is_some()
        {
            let active = ts.active_arms();
            let mut best = active[0].clone();
            let mut best_pred = f64::INFINITY;
            for arm in active {
                let delta = if let Some(dm) = ts.arm_delta_models.get(&arm.arm_id) {
                    dm.predict_one(&features).clamp(-1.5, 1.5)
                } else {
                    // Use negative paired reward as estimated log-cost delta vs anchor
                    let r = ts
                        .arm_stats
                        .get(&arm.arm_id)
                        .map(|s| s.mean_reward())
                        .unwrap_or(0.0);
                    -r
                };
                let score = exp_log_cpu + delta;
                if score < best_pred {
                    best_pred = score;
                    best = arm.clone();
                }
            }
            best
        } else {
            // Tier 1: Discounted Thompson Sampling over paired log-speedup rewards
            let active: Vec<ArmConfig> = ts.active_arms().into_iter().cloned().collect();
            let mut best = active[0].clone();
            let mut best_val = f64::NEG_INFINITY;
            for arm in active {
                let draw = if let Some(st) = ts.arm_stats.get(&arm.arm_id) {
                    // Slight warm preference for arms with positive paired evidence;
                    // before any paired data, sample lightly around 0.0 so anchor isn't abandoned blindly
                    if st.is_anchor {
                        0.0
                    } else if st.paired_total == 0 {
                        // Do not blindly route Exploit away from anchor before Explore gets at least 2 paired checks
                        -0.02
                    } else {
                        st.sample_thompson(&mut self.rng)
                    }
                } else {
                    -0.05
                };
                if draw > best_val {
                    best_val = draw;
                    best = arm;
                }
            }
            best
        };

        // Adaptive recube_depth grounded directly in Phase 2 empirical results:
        // depth=2 beat depth=4 by 1.7-2.2x CPU on all 10 hard leaves when pending queue is saturated!
        let adapted_depth = if pending_count >= 64 && (spec.rec_level >= 4 || p_timeout < 0.60) {
            2
        } else if pending_count >= 32 && spec.rec_level >= 2 {
            3
        } else {
            def_depth
        };

        // Conservative dynamic soft_timeout: only tighten when sufficient timeout history exists
        let adapted_timeout = if ts.total_timeouts >= 15 && p_timeout >= 0.55 {
            (base_to * 0.5).max(120.0).min(base_to)
        } else {
            base_to
        };

        // Strictly guarded early_recube (never triggers when BCP-0 already sees conflict,
        // near max_rec_level, when branching factor >= 1.0, or without >= 25 observed timeouts)
        let ebf = ts.effective_branching_factor();
        let early_recube = !bcp_conflict
            && ts.total_timeouts >= 25
            && p_timeout >= 0.80
            && spec.rec_level + 2 < max_rec_lvl
            && ebf < 1.0;

        let recommended = ArmDecision {
            arm_id: chosen_arm.arm_id.clone(),
            solver: chosen_arm.solver,
            extra_solver_flags: chosen_arm.extra_flags.clone(),
            timeout_sec: adapted_timeout,
            recube_depth: adapted_depth,
            is_explore: false,
            early_recube,
            expected_cpu_sec: (expected_cpu_sec * 100.0).round() / 100.0,
            p_timeout: (p_timeout * 10000.0).round() / 10000.0,
        };

        self.total_decisions += 1;
        if recommended.arm_id != baseline_arm.arm_id {
            self.shadow_disagreements += 1;
        }

        if self.mode == ControllerMode::Shadow {
            // Shadow mode: Exploit ALWAYS runs baseline unchanged; log what active would have picked
            if let Some(ref lp) = self.events_log_path {
                let _ = append_jsonl(
                    lp,
                    &json!({
                        "event": "shadow_decision",
                        "ts": utc_now_iso(),
                        "target_id": tid,
                        "branch_tag": spec.branch_tag,
                        "actual_arm": baseline_arm.arm_id,
                        "shadow_arm": recommended.arm_id,
                        "shadow_timeout": recommended.timeout_sec,
                        "shadow_depth": recommended.recube_depth,
                        "expected_cpu_sec": recommended.expected_cpu_sec,
                        "p_timeout": recommended.p_timeout,
                    }),
                );
            }
            let baseline_dec = ArmDecision {
                arm_id: baseline_arm.arm_id,
                solver: baseline_arm.solver,
                extra_solver_flags: baseline_arm.extra_flags,
                timeout_sec: base_to,
                recube_depth: def_depth,
                is_explore: false,
                early_recube: false,
                expected_cpu_sec: recommended.expected_cpu_sec,
                p_timeout: recommended.p_timeout,
            };
            return (baseline_dec, features);
        }

        (recommended, features)
    }

    /// Sample a paired A/B Explore job on a recently completed Exploit leaf.
    /// Automatically disabled when `mode == Off`, `explore_workers == 0`,
    /// `workers < 4`, or `pending_count < 64`.
    pub fn sample_explore_job(
        &mut self,
        tid: &str,
        pending_count: usize,
        workers: usize,
    ) -> Option<(LeafSpec, ArmDecision, f64, String, [f64; N_TOTAL_FEATURES])> {
        if self.mode == ControllerMode::Off || self.explore_workers == 0 {
            return None;
        }
        if workers < 4 || pending_count < 64 {
            return None;
        }
        let ts = self.targets.get_mut(tid)?;
        let cand = ts.explore_pool.pop_front()?;

        // Choose least-tested active arm different from the arm that ran on Exploit
        let active: Vec<ArmConfig> = ts
            .active_arms()
            .into_iter()
            .filter(|a| a.arm_id != cand.exploit_arm_id)
            .cloned()
            .collect();
        if active.is_empty() {
            return None;
        }

        let chosen = active
            .into_iter()
            .min_by_key(|a| {
                ts.arm_stats
                    .get(&a.arm_id)
                    .map(|s| s.paired_total)
                    .unwrap_or(0)
            })?;

        let explore_timeout = (2.5 * cand.exploit_c_eff).min(120.0).max(5.0);
        let dec = ArmDecision {
            arm_id: chosen.arm_id,
            solver: chosen.solver,
            extra_solver_flags: chosen.extra_flags,
            timeout_sec: explore_timeout,
            recube_depth: self.default_recube_depth,
            is_explore: true,
            early_recube: false,
            expected_cpu_sec: cand.exploit_c_eff,
            p_timeout: 0.0,
        };
        Some((
            cand.spec,
            dec,
            cand.exploit_c_eff,
            cand.exploit_arm_id,
            cand.exploit_features,
        ))
    }

    #[allow(clippy::too_many_arguments)]
    pub fn record_outcome(
        &mut self,
        tid: &str,
        q: u32,
        spec: &LeafSpec,
        features: &[f64; N_TOTAL_FEATURES],
        decision: &ArmDecision,
        outcome: &LeafOutcome,
        paired_base_cpu: Option<f64>,
        paired_base_arm: Option<&str>,
    ) {
        if self.mode == ControllerMode::Off || spec.is_refutation {
            return;
        }
        let ts = self
            .targets
            .entry(tid.to_string())
            .or_insert_with(|| TargetControllerState::new(q));
        let anchor_id = ts.anchor_id();

        let measured_cpu = outcome.total_measured_cpu();
        let recube_penalty = if outcome.recubed {
            let mult = (1usize << decision.recube_depth.min(5)) as f64;
            0.5 * mult * ts.avg_child_cpu
        } else {
            0.0
        };
        let c_eff = measured_cpu + recube_penalty;
        let log_c_eff = (1.0 + c_eff.max(0.0)).ln();

        // Update arm telemetry
        if let Some(st) = ts.arm_stats.get_mut(&decision.arm_id) {
            st.total_runs += 1;
            if decision.is_explore {
                st.explore_runs += 1;
            } else {
                st.exploit_runs += 1;
            }
            if outcome.fallback_triggered {
                st.fallback_runs += 1;
            }
            if outcome.recubed || outcome.status == "TIMEOUT" || outcome.status == "HARD_TIMEOUT" {
                st.timeout_runs += 1;
            }
            st.update_cost(log_c_eff);
        }

        if decision.is_explore {
            self.total_explore_jobs += 1;
            self.total_explore_cpu_sec += measured_cpu;

            // Compute paired log-speedup reward relative to anchor!
            if let (Some(base_cpu), Some(base_arm)) = (paired_base_cpu, paired_base_arm) {
                let cand_cpu = if outcome.status == "UNSAT" || outcome.status == "SAT" {
                    measured_cpu
                } else {
                    decision.timeout_sec * 1.15
                };
                if base_arm == anchor_id {
                    // Direct paired comparison: cand vs anchor
                    let r = ((base_cpu + 0.05) / (cand_cpu + 0.05)).ln();
                    if let Some(st) = ts.arm_stats.get_mut(&decision.arm_id) {
                        st.update_paired_reward(r, 3.0);
                    }
                } else if decision.arm_id == anchor_id {
                    // Explore ran anchor against non-anchor Exploit arm!
                    let r_exploit_vs_anchor = ((cand_cpu + 0.05) / (base_cpu + 0.05)).ln();
                    if let Some(st) = ts.arm_stats.get_mut(base_arm) {
                        st.update_paired_reward(r_exploit_vs_anchor, 3.0);
                    }
                } else {
                    // Two non-anchor arms: relative update using anchor's baseline offset
                    let base_offset = ts
                        .arm_stats
                        .get(base_arm)
                        .map(|s| s.mean_reward())
                        .unwrap_or(0.0);
                    let r_rel = ((base_cpu + 0.05) / (cand_cpu + 0.05)).ln() + base_offset;
                    if let Some(st) = ts.arm_stats.get_mut(&decision.arm_id) {
                        st.update_paired_reward(r_rel, 1.5);
                    }
                }
            }
        } else {
            // Exploit completion
            ts.exploit_leaves_done += 1;
            ts.leaves_since_refit += 1;
            if outcome.recubed {
                ts.total_timeouts += 1;
            } else if outcome.status == "UNSAT" {
                ts.avg_child_cpu = 0.96 * ts.avg_child_cpu + 0.04 * measured_cpu;
            }
            if ts.recent_recube_flags.len() >= 200 {
                ts.recent_recube_flags.pop_front();
            }
            ts.recent_recube_flags
                .push_back((outcome.recubed, outcome.n_children_spawned));

            let ptag = ts
                .parent_info
                .get(&spec.branch_tag)
                .map(|p| p.parent_tag.clone())
                .unwrap_or_else(|| infer_parent_tag(&spec.branch_tag));
            ts.history.record_completion(
                &ptag,
                spec.branch_id,
                spec.rec_level,
                measured_cpu,
                outcome.recubed,
            );

            if ts.train_buf.len() >= MAX_TRAIN_BUFFER {
                ts.train_buf.pop_front();
            }
            ts.train_buf.push_back(TrainSample {
                features: *features,
                arm_id: decision.arm_id.clone(),
                log_c_eff,
                is_tail: if outcome.recubed || measured_cpu > 120.0 {
                    1.0
                } else {
                    0.0
                },
                is_recubed: if outcome.recubed { 1.0 } else { 0.0 },
            });

            // Enqueue for paired Explore if solved cleanly in informative timing window [1.0s, 90.0s]
            // (using 1.0s lower bound so fast level-6 leaves still produce high-signal A/B pairs!)
            if outcome.status == "UNSAT" && measured_cpu >= 1.0 && measured_cpu <= 90.0 {
                if ts.explore_pool.len() >= 64 {
                    ts.explore_pool.pop_front();
                }
                ts.explore_pool.push_back(ExploreCandidate {
                    spec: spec.compact(),
                    exploit_arm_id: decision.arm_id.clone(),
                    exploit_c_eff: measured_cpu,
                    exploit_features: *features,
                });
            }
        }

        // Check hard anti-collapse guardrails on affected arm(s)
        let mut demoted_event: Option<(String, String)> = None;
        if let Some(reason) = ts.check_guardrails(&decision.arm_id) {
            demoted_event = Some((decision.arm_id.clone(), reason));
        } else if let Some(b_arm) = paired_base_arm {
            if let Some(reason) = ts.check_guardrails(b_arm) {
                demoted_event = Some((b_arm.to_string(), reason));
            }
        }
        if let Some((d_arm, reason)) = demoted_event {
            self.guardrail_demotions += 1;
            println!(
                "[{}] [CTRL_GUARDRAIL] Demoted arm '{}' on {} -> reverting to anchor ({})",
                utc_now_iso(),
                d_arm,
                tid,
                reason
            );
            if let Some(ref lp) = self.events_log_path {
                let _ = append_jsonl(
                    lp,
                    &json!({
                        "event": "guardrail_demote",
                        "ts": utc_now_iso(),
                        "target_id": tid,
                        "arm_id": d_arm,
                        "reason": reason,
                    }),
                );
            }
        }

        // Append decision/outcome audit record
        if let Some(ref lp) = self.events_log_path {
            let _ = append_jsonl(
                lp,
                &json!({
                    "event": if decision.is_explore { "explore_outcome" } else { "exploit_outcome" },
                    "ts": utc_now_iso(),
                    "target_id": tid,
                    "branch_tag": spec.branch_tag,
                    "rec_level": spec.rec_level,
                    "arm_id": decision.arm_id,
                    "status": outcome.status,
                    "solve_cpu_sec": (outcome.solve_cpu_sec * 1000.0).round() / 1000.0,
                    "drat_trim_sec": (outcome.drat_trim_sec * 1000.0).round() / 1000.0,
                    "lrat_check_sec": (outcome.lrat_check_sec * 1000.0).round() / 1000.0,
                    "total_cpu_sec": (measured_cpu * 1000.0).round() / 1000.0,
                    "expected_cpu_sec": decision.expected_cpu_sec,
                    "p_timeout": decision.p_timeout,
                    "timeout_sec": decision.timeout_sec,
                    "recube_depth": decision.recube_depth,
                    "fallback": outcome.fallback_triggered,
                    "paired_base_cpu": paired_base_cpu,
                    "paired_base_arm": paired_base_arm,
                }),
            );
        }
    }

    pub fn maybe_refit(&mut self, force: bool) -> Option<Value> {
        if self.mode == ControllerMode::Off {
            return None;
        }
        let elapsed = self.last_refit_time.elapsed().as_secs_f64();
        let mut results = serde_json::Map::new();
        for (tid, ts) in &mut self.targets {
            if ts.train_buf.len() < WARM_START_MIN_LEAVES {
                continue;
            }
            if force || ts.leaves_since_refit >= 200 || elapsed >= self.refit_interval_sec {
                if let Some(r) = ts.refit() {
                    self.total_refit_ms += r["refit_ms"].as_f64().unwrap_or(0.0);
                    results.insert(tid.clone(), r);
                }
            }
        }
        if !results.is_empty() {
            self.last_refit_time = Instant::now();
            return Some(Value::Object(results));
        }
        None
    }

    pub fn telemetry_json(&self) -> Value {
        let mut t_map = serde_json::Map::new();
        for (tid, ts) in &self.targets {
            let mut arms_j = serde_json::Map::new();
            for a in &ts.arms {
                if let Some(st) = ts.arm_stats.get(&a.arm_id) {
                    arms_j.insert(
                        a.arm_id.clone(),
                        json!({
                            "is_anchor": st.is_anchor,
                            "exploit_runs": st.exploit_runs,
                            "explore_runs": st.explore_runs,
                            "fallback_runs": st.fallback_runs,
                            "fallback_rate": (st.fallback_rate() * 10000.0).round() / 10000.0,
                            "paired_wins": st.paired_wins,
                            "paired_total": st.paired_total,
                            "mean_paired_log_speedup": (st.mean_reward() * 10000.0).round() / 10000.0,
                            "demoted": st.demoted,
                            "demote_reason": st.demote_reason,
                        }),
                    );
                }
            }
            t_map.insert(
                tid.clone(),
                json!({
                    "tier": if ts.exploit_leaves_done >= WARM_START_MIN_LEAVES && ts.base_cost_model.is_some() { 2 } else { 1 },
                    "exploit_leaves_done": ts.exploit_leaves_done,
                    "refit_count": ts.refit_count,
                    "last_refit_ms": (ts.last_refit_ms * 100.0).round() / 100.0,
                    "effective_branching_factor": (ts.effective_branching_factor() * 1000.0).round() / 1000.0,
                    "arms": Value::Object(arms_j),
                }),
            );
        }
        json!({
            "mode": format!("{:?}", self.mode).to_lowercase(),
            "total_decisions": self.total_decisions,
            "shadow_disagreements": self.shadow_disagreements,
            "explore_jobs": self.total_explore_jobs,
            "explore_cpu_sec": (self.total_explore_cpu_sec * 100.0).round() / 100.0,
            "total_refit_ms": (self.total_refit_ms * 100.0).round() / 100.0,
            "guardrail_demotions": self.guardrail_demotions,
            "targets": Value::Object(t_map),
        })
    }

    pub fn state_json(&self) -> Value {
        let mut t_map = serde_json::Map::new();
        for (tid, ts) in &self.targets {
            t_map.insert(
                tid.clone(),
                json!({
                    "q": ts.q,
                    "exploit_leaves_done": ts.exploit_leaves_done,
                    "avg_child_cpu": ts.avg_child_cpu,
                    "arm_stats": ts.arm_stats,
                }),
            );
        }
        json!({
            "version": 1,
            "total_explore_cpu_sec": self.total_explore_cpu_sec,
            "total_explore_jobs": self.total_explore_jobs,
            "guardrail_demotions": self.guardrail_demotions,
            "targets": Value::Object(t_map),
        })
    }

    pub fn load_state_json(&mut self, val: &Value) {
        self.total_explore_cpu_sec = val
            .get("total_explore_cpu_sec")
            .and_then(|v| v.as_f64())
            .unwrap_or(0.0);
        self.total_explore_jobs = val
            .get("total_explore_jobs")
            .and_then(|v| v.as_u64())
            .unwrap_or(0);
        self.guardrail_demotions = val
            .get("guardrail_demotions")
            .and_then(|v| v.as_u64())
            .unwrap_or(0);
        if let Some(tmap) = val.get("targets").and_then(|v| v.as_object()) {
            for (tid, tv) in tmap {
                let q = tv.get("q").and_then(|v| v.as_u64()).unwrap_or(2) as u32;
                let ts = self.ensure_target(tid, q);
                ts.exploit_leaves_done = tv
                    .get("exploit_leaves_done")
                    .and_then(|v| v.as_u64())
                    .unwrap_or(0) as usize;
                ts.avg_child_cpu = tv
                    .get("avg_child_cpu")
                    .and_then(|v| v.as_f64())
                    .unwrap_or(5.0);
                if let Some(ast) = tv.get("arm_stats") {
                    if let Ok(parsed) = serde_json::from_value::<HashMap<String, ArmStats>>(ast.clone()) {
                        for (k, v) in parsed {
                            if ts.arm_stats.contains_key(&k) {
                                ts.arm_stats.insert(k, v);
                            }
                        }
                    }
                }
            }
        }
    }
}
