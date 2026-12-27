use crate::cnf::{BaseBranchData, BaseCnfCache, Bcp0Engine};
use crate::features::{
    infer_parent_tag, CausalHistoryTracker, ParentContext, FEATURE_NAMES, N_TOTAL_FEATURES,
};
use crate::ml::{
    mae_score, r2_score, roc_auc_score, FastGbdt, GbdtLoss, GbdtParams, RidgeRegressor,
};
use crate::types::{
    append_jsonl, utc_now_iso, ArmConfig, ArmDecision, ControllerMode, LeafSpec, RecubeTreeEdge,
    SolverKind, VerifiedRecord,
};
use rand::rngs::StdRng;
use rand::{Rng, SeedableRng};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::collections::{HashMap, HashSet, VecDeque};
use std::fs;
use std::path::{Path, PathBuf};
use std::time::Instant;

const BANDIT_GAMMA: f64 = 0.995;
const SLIDING_PAIR_WINDOW: usize = 30;
const DEMOTE_MIN_WINDOW: usize = 30;
const DEMOTE_MEAN_THRESHOLD: f64 = -0.10;
const COOLDOWN_EXPLOIT_LEAVES: usize = 200;
const MAX_TRAIN_BUFFER: usize = 4000;
const REFIT_WINDOW: usize = 800;
const RECENCY_HALF_LIFE_LEAVES: f64 = 250.0;
pub const TIER2_R2_GATE: f64 = 0.05;
pub const TIER2_TAIL_AUC_GATE: f64 = 0.65;
pub const F2_CADICAL_R2_MIN: f64 = 0.15;
pub const F2_CADICAL_MAX_PRED_CPU: f64 = 25.0;
pub const F2_SPECIALIST_CAP_MIN: f64 = 15.0;
pub const F2_SPECIALIST_CAP_MAX: f64 = 25.0;
/// Minimum timeouts AND non-timeouts in the chronological validation slice before a refit
/// may change the tail-model gate decision; smaller slices hold the previous valid decision.
pub const MIN_VAL_CLASS_SAMPLES: usize = 5;
/// Exp N (shadow only): dispatch-time `p_timeout` at or above which a leaf would be aborted.
pub const EXP_N_SHADOW_THR: f64 = 0.80;
/// Exp N (shadow only): a leaf "survives" when it is still running after this much solve CPU.
pub const EXP_N_SURVIVE_SEC: f64 = 10.0;
/// Exp N go-live criterion (evaluated on factor-lookahead survivors).
pub const EXP_N_GOLIVE_MIN_SURVIVORS: u64 = 30;
pub const EXP_N_GOLIVE_MIN_TIMEOUTS: u64 = 10;
pub const EXP_N_GOLIVE_MIN_AUC: f64 = 0.90;
pub const EXP_N_GOLIVE_MIN_PRECISION: f64 = 0.90;
const EXP_N_SCORE_WINDOW: usize = 1000;

/// 64-bit FNV-1a: stable across processes and builds (unlike `RandomState`).
pub fn stable_hash_fnv1a(s: &str) -> u64 {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for b in s.as_bytes() {
        h ^= *b as u64;
        h = h.wrapping_mul(0x0000_0100_0000_01b3);
    }
    h
}

/// Deterministic 10% audit bucket for Exp N: audit leaves would never be aborted once Exp N
/// goes live, so they keep providing unbiased timeout labels.
pub fn exp_n_shadow_audit(branch_tag: &str) -> bool {
    stable_hash_fnv1a(branch_tag) % 10 == 0
}

/// True for leaves whose parent split came from a primary-factor lookahead cuber.
pub fn is_factor_lookahead_cuber(cuber: &str) -> bool {
    cuber == "factor_lookahead" || cuber == "factor_lookahead_2ply"
}

/// Tail-gate decision for one refit. `fresh` is the validation AUC when the slice was
/// non-degenerate. Returns `(auc_to_use, held)`: a degenerate slice keeps the previous valid
/// AUC (and so the previous gate state); before any valid decision the gate stays closed (0.5).
pub fn hold_tail_auc(prev_auc: f64, prev_valid: bool, fresh: Option<f64>) -> (f64, bool) {
    match fresh {
        Some(a) => (a, false),
        None if prev_valid => (prev_auc, true),
        None => (0.5, false),
    }
}

/// Shadow-only Exp N telemetry over factor-lookahead leaves (no dispatch or abort effect).
#[derive(Debug, Clone, Default, Serialize, Deserialize, PartialEq)]
#[serde(default)]
pub struct ExpNShadowStats {
    /// Factor-lookahead leaves still running after `EXP_N_SURVIVE_SEC` (or timed out).
    pub fl_surv: u64,
    /// Survivors that ended in a timeout (recube).
    pub fl_to: u64,
    /// Survivors flagged at dispatch (`p_timeout >= EXP_N_SHADOW_THR`).
    pub flagged: u64,
    /// Flagged survivors that did time out (true positives).
    pub flagged_to: u64,
    /// Survivors in the deterministic 10% audit bucket.
    pub audit: u64,
    /// Rolling `(p_timeout, timed_out)` pairs of survivors, for the AUC.
    pub scores: VecDeque<(f64, bool)>,
}

impl ExpNShadowStats {
    /// Record one finished exploit leaf. Returns `(survivor, flagged)` for the event log.
    pub fn record(
        &mut self,
        parent_cuber: &str,
        p_timeout: f64,
        solve_cpu_sec: f64,
        timed_out: bool,
        audit: bool,
    ) -> (bool, bool) {
        if !is_factor_lookahead_cuber(parent_cuber) {
            return (false, false);
        }
        let survivor = timed_out || solve_cpu_sec > EXP_N_SURVIVE_SEC;
        if !survivor {
            return (false, false);
        }
        let flagged = p_timeout >= EXP_N_SHADOW_THR;
        self.fl_surv += 1;
        self.fl_to += timed_out as u64;
        self.flagged += flagged as u64;
        self.flagged_to += (flagged && timed_out) as u64;
        self.audit += audit as u64;
        if self.scores.len() >= EXP_N_SCORE_WINDOW {
            self.scores.pop_front();
        }
        self.scores.push_back((p_timeout, timed_out));
        (true, flagged)
    }

    pub fn precision(&self) -> Option<f64> {
        (self.flagged > 0).then(|| self.flagged_to as f64 / self.flagged as f64)
    }

    pub fn auc(&self) -> Option<f64> {
        let pos = self.scores.iter().filter(|s| s.1).count();
        if pos == 0 || pos == self.scores.len() {
            return None;
        }
        let y: Vec<f64> = self
            .scores
            .iter()
            .map(|s| if s.1 { 1.0 } else { 0.0 })
            .collect();
        let p: Vec<f64> = self.scores.iter().map(|s| s.0).collect();
        Some(roc_auc_score(&y, &p))
    }

    pub fn go_live_ready(&self) -> bool {
        self.fl_surv >= EXP_N_GOLIVE_MIN_SURVIVORS
            && self.fl_to >= EXP_N_GOLIVE_MIN_TIMEOUTS
            && self.auc().is_some_and(|a| a >= EXP_N_GOLIVE_MIN_AUC)
            && self
                .precision()
                .is_some_and(|p| p >= EXP_N_GOLIVE_MIN_PRECISION)
    }

    /// Compact `[CTRL]` fragment, e.g. `expN={fl_surv:31,fl_to:12,flag:9,prec:0.89,auc:0.93,ready:no}`.
    pub fn summary(&self) -> String {
        let f = |v: Option<f64>| v.map(|x| format!("{:.2}", x)).unwrap_or_else(|| "-".into());
        format!(
            "expN={{fl_surv:{},fl_to:{},flag:{},prec:{},auc:{},ready:{}}}",
            self.fl_surv,
            self.fl_to,
            self.flagged,
            f(self.precision()),
            f(self.auc()),
            if self.go_live_ready() { "yes" } else { "no" },
        )
    }

    pub fn telemetry(&self) -> Value {
        let r = |v: Option<f64>| v.map(|x| (x * 10000.0).round() / 10000.0);
        json!({
            "mode": "shadow",
            "thr": EXP_N_SHADOW_THR,
            "survive_sec": EXP_N_SURVIVE_SEC,
            "fl_surv": self.fl_surv,
            "fl_to": self.fl_to,
            "flagged": self.flagged,
            "flagged_to": self.flagged_to,
            "audit": self.audit,
            "precision": r(self.precision()),
            "auc": r(self.auc()),
            "go_live_ready": self.go_live_ready(),
        })
    }
}

/// Complete catalog of verified arms (excluding unstable `cadical_unsat_factor`).
pub fn known_arm_catalog() -> Vec<ArmConfig> {
    vec![
        ArmConfig {
            arm_id: "kissat_unsat".to_string(),
            solver: SolverKind::Kissat,
            extra_flags: vec!["--unsat".to_string()],
            q_filter: Some(2),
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
            arm_id: "kissat_unsat_smallproof".to_string(),
            solver: SolverKind::Kissat,
            extra_flags: vec![
                "--unsat".to_string(),
                "--vivifyeffort=250".to_string(),
                "--reduceint=500".to_string(),
            ],
            q_filter: Some(2),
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
        ArmConfig {
            arm_id: "cadical_default".to_string(),
            solver: SolverKind::Cadical,
            extra_flags: vec![],
            q_filter: None,
            is_anchor: false,
        },
        ArmConfig {
            arm_id: "nodus_xor".to_string(),
            solver: SolverKind::Nodus,
            extra_flags: vec!["--xor".to_string()],
            q_filter: Some(2),
            is_anchor: false,
        },
        ArmConfig {
            arm_id: "nodus_unsat".to_string(),
            solver: SolverKind::Nodus,
            extra_flags: vec!["--unsat".to_string(), "--xor".to_string()],
            q_filter: None,
            is_anchor: false,
        },
        ArmConfig {
            arm_id: "nodus_noxor".to_string(),
            solver: SolverKind::Nodus,
            extra_flags: vec!["--no-xor".to_string()],
            q_filter: None,
            is_anchor: false,
        },
    ]
}

/// Empirically pruned arm portfolio from Phase 2 paired A/B benchmarks,
/// optionally restricted/customized via `--controller-arms <CSV>`.
pub fn portfolio_for_field(q: u32, allowed_arms: Option<&[String]>) -> Vec<ArmConfig> {
    let anchor_id = if q == 2 {
        "kissat_unsat_smallproof"
    } else {
        "cadical_unsat"
    };

    if let Some(allowed) = allowed_arms {
        let catalog = known_arm_catalog();
        let mut out = Vec::new();
        for name in allowed {
            if let Some(mut arm) = catalog.iter().find(|a| a.arm_id == *name).cloned() {
                arm.is_anchor = arm.arm_id == anchor_id;
                out.push(arm);
            }
        }
        if !out.is_empty() {
            // Ensure at least one anchor arm is protected
            if !out.iter().any(|a| a.is_anchor) {
                out[0].is_anchor = true;
            }
            return out;
        }
    }

    if q == 2 {
        vec![
            ArmConfig {
                arm_id: "kissat_unsat_smallproof".to_string(),
                solver: SolverKind::Kissat,
                extra_flags: vec![
                    "--unsat".to_string(),
                    "--vivifyeffort=250".to_string(),
                    "--reduceint=500".to_string(),
                ],
                q_filter: Some(2),
                is_anchor: true,
            },
            ArmConfig {
                arm_id: "kissat_unsat".to_string(),
                solver: SolverKind::Kissat,
                extra_flags: vec!["--unsat".to_string()],
                q_filter: Some(2),
                is_anchor: false,
            },
            ArmConfig {
                arm_id: "kissat_unsat_noelim".to_string(),
                solver: SolverKind::Kissat,
                extra_flags: vec!["--unsat".to_string(), "--eliminate=0".to_string()],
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
            ArmConfig {
                arm_id: "nodus_xor".to_string(),
                solver: SolverKind::Nodus,
                extra_flags: vec!["--xor".to_string()],
                q_filter: Some(2),
                is_anchor: false,
            },
            ArmConfig {
                arm_id: "nodus_unsat".to_string(),
                solver: SolverKind::Nodus,
                extra_flags: vec!["--unsat".to_string(), "--xor".to_string()],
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
    portfolio_for_field(q, None)
        .into_iter()
        .find(|a| a.is_anchor)
        .unwrap()
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RecubeDepthPolicy {
    Auto,
    Fixed(usize),
}

impl RecubeDepthPolicy {
    pub fn parse(s: &str) -> Result<Self, String> {
        match s.trim().to_lowercase().as_str() {
            "auto" => Ok(RecubeDepthPolicy::Auto),
            "1" => Ok(RecubeDepthPolicy::Fixed(1)),
            "2" => Ok(RecubeDepthPolicy::Fixed(2)),
            "3" => Ok(RecubeDepthPolicy::Fixed(3)),
            "4" => Ok(RecubeDepthPolicy::Fixed(4)),
            other => Err(format!(
                "Invalid --recube-depth '{}': expected auto, 1, 2, 3, or 4",
                other
            )),
        }
    }
}

#[derive(Debug, Clone)]
pub struct ControllerOptions {
    pub mode: ControllerMode,
    pub tier2_min_leaves: usize,
    pub refit_every_leaves: usize,
    pub refit_interval_sec: f64,
    pub explore_workers: usize,
    pub default_ss3_timeout: f64,
    pub default_hard_timeout: f64,
    pub recube_depth_policy: RecubeDepthPolicy,
    pub max_rec_level: usize,
    pub allowed_arms: Option<Vec<String>>,
    pub log_decisions: bool,
    pub events_log_path: Option<PathBuf>,
    pub refits_log_path: Option<PathBuf>,
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
#[serde(default)]
pub struct ArmStats {
    pub arm_id: String,
    pub is_anchor: bool,
    pub total_runs: u64,
    pub exploit_runs: u64,
    pub explore_runs: u64,
    pub fallback_runs: u64,
    pub timeout_runs: u64,
    pub demoted: bool,
    pub demote_is_fallback: bool,
    pub demoted_at_exploit: usize,
    pub demoted_at_level: usize,
    pub demote_reason: Option<String>,
    pub disc_n: f64,
    pub disc_sum_r: f64,
    pub disc_sum_r2: f64,
    pub disc_cost_n: f64,
    pub disc_sum_log_cost: f64,
    pub recent_paired_r: VecDeque<f64>,
    pub probation_paired_r: VecDeque<f64>,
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
            demote_is_fallback: false,
            demoted_at_exploit: 0,
            demoted_at_level: 0,
            demote_reason: None,
            disc_n: 0.0,
            disc_sum_r: 0.0,
            disc_sum_r2: 0.0,
            disc_cost_n: 0.0,
            disc_sum_log_cost: 0.0,
            recent_paired_r: VecDeque::with_capacity(SLIDING_PAIR_WINDOW + 1),
            probation_paired_r: VecDeque::with_capacity(11),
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
        if self.demoted && !self.demote_is_fallback {
            if self.probation_paired_r.len() >= 10 {
                self.probation_paired_r.pop_front();
            }
            self.probation_paired_r.push_back(r_clamped);
        }
    }

    fn sample_thompson(&self, rng: &mut StdRng) -> f64 {
        if self.is_anchor {
            return 0.0;
        }
        let prior_n = 1.5;
        let post_n = prior_n + self.disc_n;
        let mean = self.disc_sum_r / post_n;
        let var_emp = if self.disc_n > 2.0 {
            ((self.disc_sum_r2 / self.disc_n) - (self.disc_sum_r / self.disc_n).powi(2)).max(0.04)
        } else {
            0.25
        };
        let std = (var_emp / post_n).sqrt();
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
    rec_level: usize,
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
    pub specialist_cpu_sec: f64,
    pub n_children_spawned: usize,
}

impl LeafOutcome {
    fn child_cost(&self, actual: bool, depth: usize, mean: f64) -> f64 {
        if !self.recubed {
            return 0.;
        }
        if actual {
            self.n_children_spawned as f64 * mean
        } else {
            0.5 * (1usize << depth.min(5)) as f64 * mean
        }
    }

    pub fn total_measured_cpu(&self) -> f64 {
        self.specialist_cpu_sec
            + self.solve_cpu_sec
            + self.drat_trim_sec
            + self.lrat_check_sec
            + self.zstd_sec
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
    recent_recube_flags: VecDeque<(bool, usize)>,
    avg_child_cpu: f64,
    base_cost_model: Option<FastGbdt>,
    arm_delta_models: HashMap<String, RidgeRegressor>,
    tail_clf: Option<FastGbdt>,
    recube_clf: Option<FastGbdt>,
    recube_validated: bool,
    validate_extension: bool,
    refit_count: usize,
    last_refit_ms: f64,
    last_reg_r2: f64,
    last_reg_mae: f64,
    last_tail_auc: f64,
    last_top_feats: Vec<String>,
    explore_done: u64,
    explore_cpu_sec: f64,
    guardrails_triggered: u64,
    cuber_factor_lookahead: u64,
    cuber_factor_lookahead_2ply: u64,
    cuber_march_cu: u64,
    /// At least one refit produced a valid (non-degenerate) tail AUC.
    tail_auc_valid: bool,
    /// The last refit held the previous tail decision (degenerate validation slice).
    tail_auc_held: bool,
    last_val_pos: usize,
    last_val_neg: usize,
    /// Cuber that produced each child tag (from recube tree edges); absent = legacy.
    child_cuber: HashMap<String, String>,
    exp_n: ExpNShadowStats,
    horizon: crate::horizon::HorizonModels,
}

impl TargetControllerState {
    fn new(q: u32, allowed_arms: Option<&[String]>) -> Self {
        let arms = portfolio_for_field(q, allowed_arms);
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
            recube_validated: false,
            validate_extension: false,
            refit_count: 0,
            last_refit_ms: 0.0,
            last_reg_r2: 0.0,
            last_reg_mae: 0.0,
            last_tail_auc: 0.5,
            last_top_feats: Vec::new(),
            explore_done: 0,
            explore_cpu_sec: 0.0,
            guardrails_triggered: 0,
            cuber_factor_lookahead: 0,
            cuber_factor_lookahead_2ply: 0,
            cuber_march_cu: 0,
            tail_auc_valid: false,
            tail_auc_held: false,
            last_val_pos: 0,
            last_val_neg: 0,
            child_cuber: HashMap::new(),
            exp_n: ExpNShadowStats::default(),
            horizon: crate::horizon::HorizonModels::default(),
        }
    }

    fn anchor_id(&self) -> String {
        self.arms
            .iter()
            .find(|a| a.is_anchor)
            .map(|a| a.arm_id.clone())
            .unwrap_or_else(|| {
                if self.q == 2 {
                    "kissat_unsat_smallproof".to_string()
                } else {
                    "cadical_unsat".to_string()
                }
            })
    }

    fn record_branching(&mut self, recubed: bool, children: usize) {
        if self.recent_recube_flags.len() >= 200 {
            self.recent_recube_flags.pop_front();
        }
        self.recent_recube_flags.push_back((recubed, children));
    }

    fn effective_branching_factor(&self) -> f64 {
        if self.recent_recube_flags.len() < 20 {
            return 1.5;
        }
        let tot_children: usize = self
            .recent_recube_flags
            .iter()
            .filter(|(r, _)| *r)
            .map(|(_, nc)| *nc)
            .sum();
        tot_children as f64 / self.recent_recube_flags.len() as f64
    }

    fn recent_recube_rate(&self) -> f64 {
        if self.recent_recube_flags.len() < 20 {
            return 0.0;
        }
        let recubed = self.recent_recube_flags.iter().filter(|(r, _)| *r).count();
        recubed as f64 / self.recent_recube_flags.len() as f64
    }

    fn horizon_choice(&self, incumbent: ArmConfig, expected: f64, features: &[f64]) -> ArmConfig {
        if self.q == 2 && incumbent.solver == SolverKind::Cadical {
            return incumbent;
        }
        let horizon = if expected <= 30. {
            60
        } else if expected <= 120. {
            120
        } else {
            240
        };
        let Some(base_p) = self.horizon.predict(&incumbent.arm_id, horizon, features) else {
            return incumbent;
        };
        let mut best_p = base_p;
        let mut best = incumbent;
        for arm in self.active_arms() {
            if arm.solver != best.solver && (self.q == 2 && arm.solver == SolverKind::Cadical) {
                continue;
            }
            if let Some(p) = self.horizon.predict(&arm.arm_id, horizon, features) {
                if p > base_p + 0.10 && p > best_p {
                    best = arm.clone();
                    best_p = p;
                }
            }
        }
        best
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

    fn current_median_level(&self) -> usize {
        if self.train_buf.is_empty() {
            return 0;
        }
        let recent_start = self.train_buf.len().saturating_sub(32);
        let mut recent_lvls: Vec<usize> = self
            .train_buf
            .iter()
            .skip(recent_start)
            .map(|s| s.rec_level)
            .collect();
        recent_lvls.sort_unstable();
        recent_lvls.get(recent_lvls.len() / 2).copied().unwrap_or(0)
    }

    fn is_eligible_for_probation(&self, st: &ArmStats) -> bool {
        if !st.demoted || st.demote_is_fallback || st.is_anchor {
            return false;
        }
        let leaves_elapsed = self
            .exploit_leaves_done
            .saturating_sub(st.demoted_at_exploit);
        let level_shifted =
            self.train_buf.len() >= 16 && self.current_median_level() != st.demoted_at_level;
        leaves_elapsed >= COOLDOWN_EXPLOIT_LEAVES || level_shifted
    }

    fn check_guardrails(&mut self, arm_id: &str) -> Option<(String, String)> {
        let cur_exploit = self.exploit_leaves_done;
        let cur_level = self.current_median_level();
        let Some(st) = self.arm_stats.get_mut(arm_id) else {
            return None;
        };
        if st.is_anchor {
            return None;
        }
        // Strict immediate permanent demotion for proof/soundness fallbacks (>3% or >=3)
        if !st.demote_is_fallback
            && ((st.total_runs >= 10 && st.fallback_rate() > 0.03) || st.fallback_runs >= 3)
        {
            let reason = format!(
                "fallback_rate={:.1}%({}/{})",
                100.0 * st.fallback_rate(),
                st.fallback_runs,
                st.total_runs
            );
            st.demoted = true;
            st.demote_is_fallback = true;
            st.demote_reason = Some(reason.clone());
            st.probation_paired_r.clear();
            self.guardrails_triggered += 1;
            return Some(("DEMOTED".to_string(), reason));
        }

        // If arm is currently in temporary cooldown, check probation revival / re-cooldown
        if st.demoted {
            if st.demote_is_fallback {
                return None;
            }
            if st.probation_paired_r.len() >= 2 {
                let p_n = st.probation_paired_r.len() as f64;
                let p_mean = st.probation_paired_r.iter().sum::<f64>() / p_n;
                if p_mean > 0.0 {
                    let reason = format!(
                        "probation_log_r={:+.4}(n={})",
                        p_mean,
                        st.probation_paired_r.len()
                    );
                    st.demoted = false;
                    st.demote_reason = None;
                    st.recent_paired_r = st.probation_paired_r.clone();
                    st.probation_paired_r.clear();
                    return Some(("REVIVED".to_string(), reason));
                } else if st.probation_paired_r.len() >= 4 && p_mean < -0.05 {
                    // Probation failed: extend cooldown for another cycle
                    st.demoted_at_exploit = cur_exploit;
                    st.demoted_at_level = cur_level;
                    st.probation_paired_r.clear();
                }
            }
            return None;
        }

        // Wider window (>=30) + statistical significance gate for temporary performance cooldown
        if st.recent_paired_r.len() >= DEMOTE_MIN_WINDOW {
            let n = st.recent_paired_r.len() as f64;
            let mean_r = st.recent_paired_r.iter().sum::<f64>() / n;
            let var = st
                .recent_paired_r
                .iter()
                .map(|&x| (x - mean_r).powi(2))
                .sum::<f64>()
                / (n - 1.0).max(1.0);
            let stderr = (var / n).sqrt();
            if mean_r < DEMOTE_MEAN_THRESHOLD && (mean_r + 1.0 * stderr) < 0.0 {
                let reason = format!(
                    "cooldown_neg_paired_log_r={:+.4}+/-{:.4}(n={})",
                    mean_r,
                    stderr,
                    st.recent_paired_r.len()
                );
                st.demoted = true;
                st.demote_is_fallback = false;
                st.demoted_at_exploit = cur_exploit;
                st.demoted_at_level = cur_level;
                st.demote_reason = Some(reason.clone());
                st.probation_paired_r.clear();
                self.guardrails_triggered += 1;
                return Some(("REVERT_ANCHOR".to_string(), reason));
            }
        }
        None
    }

    fn is_tier2_fitted(&self, tier2_min: usize) -> bool {
        self.train_buf.len() >= tier2_min && self.base_cost_model.is_some()
    }

    fn is_tier2_routing_active(&self, tier2_min: usize) -> bool {
        self.is_tier2_fitted(tier2_min) && self.last_reg_r2 >= TIER2_R2_GATE
    }

    fn is_tail_model_calibrated(&self, tier2_min: usize) -> bool {
        self.is_tier2_fitted(tier2_min) && self.last_tail_auc >= TIER2_TAIL_AUC_GATE
    }

    fn tier_status_label(&self, tier2_min: usize) -> &'static str {
        if !self.is_tier2_fitted(tier2_min) {
            "1"
        } else if self.last_reg_r2 < TIER2_R2_GATE {
            "2(r2_gated)"
        } else if self.last_tail_auc < TIER2_TAIL_AUC_GATE {
            "2(active,tail_gated)"
        } else {
            "2(active)"
        }
    }

    fn refit(&mut self, tid: &str, min_leaves: usize) -> Option<Value> {
        if self.train_buf.len() < min_leaves {
            return None;
        }
        let t0 = Instant::now();
        let anchor_id = self.anchor_id();
        let total_n = self.train_buf.len();
        let win_start = total_n.saturating_sub(REFIT_WINDOW);
        let win_len = total_n - win_start;

        // Estimate current operating rec_level from the most recent 32 leaves
        let recent_start = total_n.saturating_sub(32);
        let mut recent_lvls: Vec<usize> = self
            .train_buf
            .iter()
            .skip(recent_start)
            .map(|s| s.rec_level)
            .collect();
        recent_lvls.sort_unstable();
        let recent_level = recent_lvls.get(recent_lvls.len() / 2).copied().unwrap_or(0);

        // Build recency- and level-weighted, anchor-normalized regression & tail datasets
        let mut reg_x: Vec<&[f64]> = Vec::with_capacity(win_len);
        let mut reg_y: Vec<f64> = Vec::with_capacity(win_len);
        let mut reg_w: Vec<f64> = Vec::with_capacity(win_len);

        let mut clf_x: Vec<&[f64]> = Vec::with_capacity(win_len);
        let mut z_tail: Vec<f64> = Vec::with_capacity(win_len);
        let mut z_rec: Vec<f64> = Vec::with_capacity(win_len);
        let mut clf_w: Vec<f64> = Vec::with_capacity(win_len);

        for (idx_in_win, s) in self.train_buf.iter().skip(win_start).enumerate() {
            let age = (win_len - 1 - idx_in_win) as f64;
            let w_rec = 0.5_f64.powf(age / RECENCY_HALF_LIFE_LEAVES).max(0.15);
            let lvl_diff = (s.rec_level as isize - recent_level as isize).abs();
            let w_lvl = if lvl_diff <= 1 {
                1.5
            } else if s.rec_level == 0 && recent_level >= 2 {
                0.35
            } else {
                1.0
            };
            let sample_w = w_rec * w_lvl;

            if s.arm_id == anchor_id {
                reg_x.push(s.features.as_slice());
                reg_y.push(s.log_c_eff);
                reg_w.push(sample_w);
                clf_x.push(s.features.as_slice());
                z_tail.push(s.is_tail);
                z_rec.push(s.is_recubed);
                clf_w.push(sample_w);
            } else {
                let st_opt = self.arm_stats.get(&s.arm_id);
                let severely_penalized = st_opt
                    .map(|st| st.demoted || (st.paired_total >= 2 && st.mean_reward() < -0.50))
                    .unwrap_or(false);
                let f2_cadical_blowup =
                    self.q == 2 && s.arm_id.starts_with("cadical") && s.log_c_eff > 2.5;
                if severely_penalized || f2_cadical_blowup {
                    continue;
                }
                // Normalize non-anchor observation to anchor-equivalent log cost:
                // paired_log_r = ln(anchor_cpu / arm_cpu) => anchor_log_cost ~= arm_log_cost + mean_log_r
                let arm_offset = st_opt
                    .map(|st| st.mean_reward())
                    .unwrap_or(0.0)
                    .clamp(-1.5, 1.5);
                let y_norm = (s.log_c_eff + arm_offset).max(0.0);
                reg_x.push(s.features.as_slice());
                reg_y.push(y_norm);
                reg_w.push(sample_w);
                clf_x.push(s.features.as_slice());
                z_tail.push(s.is_tail);
                z_rec.push(s.is_recubed);
                clf_w.push(sample_w);
            }
        }

        // Degenerate safety fallback if aggressive filtering left too few rows
        if reg_x.len() < 30 {
            reg_x.clear();
            reg_y.clear();
            reg_w.clear();
            clf_x.clear();
            z_tail.clear();
            z_rec.clear();
            clf_w.clear();
            for (idx_in_win, s) in self.train_buf.iter().skip(win_start).enumerate() {
                let age = (win_len - 1 - idx_in_win) as f64;
                let sample_w = 0.5_f64.powf(age / RECENCY_HALF_LIFE_LEAVES).max(0.15);
                reg_x.push(s.features.as_slice());
                reg_y.push(s.log_c_eff);
                reg_w.push(sample_w);
                clf_x.push(s.features.as_slice());
                z_tail.push(s.is_tail);
                z_rec.push(s.is_recubed);
                clf_w.push(sample_w);
            }
        }

        let norm_weights = |ws: &mut Vec<f64>| {
            if ws.is_empty() {
                return;
            }
            let mean = ws.iter().sum::<f64>() / ws.len() as f64;
            if mean > 1e-12 {
                for v in ws.iter_mut() {
                    *v /= mean;
                }
            }
        };
        norm_weights(&mut reg_w);
        norm_weights(&mut clf_w);

        let reg_n = reg_x.len();
        let clf_n = clf_x.len();
        let reg_params = GbdtParams {
            n_estimators: 35,
            learning_rate: 0.08,
            max_depth: 3,
            min_samples_leaf: (reg_n / 25).clamp(8, 20),
            l2_leaf: 10.0,
            n_bins: 16,
            loss: GbdtLoss::Mse,
        };
        let clf_params = GbdtParams {
            loss: GbdtLoss::LogLoss,
            ..reg_params
        };

        // Honest chronological 80/20 validation metrics on normalized recent window
        let reg_split = if reg_n < 30 {
            reg_n
        } else {
            (reg_n * 4 / 5).clamp(20, reg_n - 10)
        };
        let (val_r2, val_mae) = if reg_split < reg_n && reg_n >= 30 {
            let v_reg = FastGbdt::fit_weighted(
                &reg_x[..reg_split],
                &reg_y[..reg_split],
                Some(&reg_w[..reg_split]),
                reg_params,
            );
            let vp = v_reg.predict_batch(&reg_x[reg_split..]);
            (
                r2_score(&reg_y[reg_split..], &vp),
                mae_score(&reg_y[reg_split..], &vp),
            )
        } else {
            (0.0, 0.0)
        };

        let clf_split = if clf_n < 30 {
            clf_n
        } else {
            (clf_n * 4 / 5).clamp(20, clf_n - 10)
        };
        // A validation slice with too few timeouts (or too few non-timeouts) yields a noisy AUC
        // (e.g. 0.44 with a single timeout) that would wrongly close the tail gate: such a refit
        // holds the previous valid decision instead.
        let (mut val_pos, mut val_neg) = (0usize, 0usize);
        let fresh_tail_auc = if clf_split < clf_n && clf_n >= 30 {
            let pos_tr = z_tail[..clf_split].iter().filter(|&&v| v > 0.5).count();
            val_pos = z_tail[clf_split..].iter().filter(|&&v| v > 0.5).count();
            val_neg = (clf_n - clf_split) - val_pos;
            if pos_tr >= 5 && val_pos >= MIN_VAL_CLASS_SAMPLES && val_neg >= MIN_VAL_CLASS_SAMPLES {
                let v_clf = FastGbdt::fit_weighted(
                    &clf_x[..clf_split],
                    &z_tail[..clf_split],
                    Some(&clf_w[..clf_split]),
                    clf_params,
                );
                let cp = v_clf.predict_batch(&clf_x[clf_split..]);
                Some(roc_auc_score(&z_tail[clf_split..], &cp))
            } else {
                None
            }
        } else {
            None
        };
        let (val_tail_auc, tail_auc_held) =
            hold_tail_auc(self.last_tail_auc, self.tail_auc_valid, fresh_tail_auc);

        // A tail label can be a slow success. Validate the recube predictor
        // itself before allowing it to spend an extended timeout budget.
        self.recube_validated = false;
        if self.validate_extension && clf_n >= 100 {
            let (train, test) = z_rec.split_at(clf_split);
            let mixed = |ys: &[f64]| {
                let pos = ys.iter().filter(|&&y| y > 0.5).count();
                pos >= 5 && ys.len() - pos >= 5
            };
            if mixed(train) && mixed(test) {
                let model = FastGbdt::fit_weighted(
                    &clf_x[..clf_split],
                    train,
                    Some(&clf_w[..clf_split]),
                    clf_params,
                );
                let predictions = model.predict_batch(&clf_x[clf_split..]);
                let prior = train.iter().sum::<f64>() / train.len() as f64;
                let brier = test
                    .iter()
                    .zip(&predictions)
                    .map(|(y, p)| (y - p).powi(2))
                    .sum::<f64>();
                let naive = test.iter().map(|y| (y - prior).powi(2)).sum::<f64>();
                self.recube_validated =
                    roc_auc_score(test, &predictions) >= TIER2_TAIL_AUC_GATE && brier < naive;
            }
        }

        // Full weighted model fit on the clean recent window
        let base_reg = FastGbdt::fit_weighted(&reg_x, &reg_y, Some(&reg_w), reg_params);

        let mut arm_deltas = HashMap::new();
        for arm in &self.arms {
            if !arm.is_anchor
                && self
                    .arm_stats
                    .get(&arm.arm_id)
                    .map(|st| st.demoted)
                    .unwrap_or(false)
            {
                continue;
            }
            let mut ax = Vec::new();
            let mut ar = Vec::new();
            for s in self.train_buf.iter().skip(win_start) {
                if s.arm_id == arm.arm_id {
                    let base_p = base_reg.predict_one(&s.features);
                    ax.push(s.features.as_slice());
                    ar.push(s.log_c_eff - base_p);
                }
            }
            if ax.len() >= 25 {
                arm_deltas.insert(arm.arm_id.clone(), RidgeRegressor::fit(&ax, &ar, 50.0));
            }
        }

        let n_tail_pos = z_tail.iter().filter(|&&v| v > 0.5).count();
        let tail_clf = if n_tail_pos >= 8 && n_tail_pos + 8 <= clf_n {
            Some(FastGbdt::fit_weighted(
                &clf_x,
                &z_tail,
                Some(&clf_w),
                clf_params,
            ))
        } else {
            None
        };

        let n_rec_pos = z_rec.iter().filter(|&&v| v > 0.5).count();
        let recube_clf = if n_rec_pos >= 8 && n_rec_pos + 8 <= clf_n {
            Some(FastGbdt::fit_weighted(
                &clf_x,
                &z_rec,
                Some(&clf_w),
                clf_params,
            ))
        } else {
            None
        };

        let mut feat_ranks: Vec<(usize, f64)> =
            base_reg.feature_gain.iter().copied().enumerate().collect();
        feat_ranks.sort_by(|a, b| b.1.total_cmp(&a.1));
        let top_feats: Vec<String> = feat_ranks
            .iter()
            .take(3)
            .map(|&(j, _)| FEATURE_NAMES.get(j).copied().unwrap_or("?").to_string())
            .collect();
        // Log every feature with non-zero (rounded) importance, sorted descending, so dead
        // features can be audited; zero-gain features are only counted.
        let top_feats_with_gain: Vec<(String, f64)> = feat_ranks
            .iter()
            .map(|&(j, g)| {
                (
                    FEATURE_NAMES.get(j).copied().unwrap_or("?").to_string(),
                    (g * 10000.0).round() / 10000.0,
                )
            })
            .filter(|(_, g)| *g > 0.0)
            .collect();
        let n_zero_gain_features = feat_ranks.len() - top_feats_with_gain.len();

        let ms = t0.elapsed().as_secs_f64() * 1000.0;
        self.base_cost_model = Some(base_reg);
        self.arm_delta_models = arm_deltas;
        self.tail_clf = tail_clf;
        self.recube_clf = recube_clf;
        self.refit_count += 1;
        self.last_refit_ms = ms;
        self.last_reg_r2 = val_r2;
        self.last_reg_mae = val_mae;
        self.last_tail_auc = val_tail_auc;
        self.tail_auc_valid |= fresh_tail_auc.is_some();
        self.tail_auc_held = tail_auc_held;
        self.last_val_pos = val_pos;
        self.last_val_neg = val_neg;
        self.last_top_feats = top_feats.clone();
        self.leaves_since_refit = 0;

        let r2_gated = val_r2 < TIER2_R2_GATE;
        let tail_gated = val_tail_auc < TIER2_TAIL_AUC_GATE;
        let tier_label = self.tier_status_label(min_leaves);
        outln!(
            "[REFIT] {} tier={} n={} fit_ms={:.1} reg_r2={:.3} reg_mae={:.3} tail_auc={:.3} tail_gate={}{} top_feats=({})",
            tid,
            tier_label,
            reg_n,
            ms,
            val_r2,
            val_mae,
            val_tail_auc,
            if tail_gated { "gated" } else { "open" },
            if tail_auc_held {
                format!(" tail_auc_held=true(val_pos={},val_neg={})", val_pos, val_neg)
            } else {
                String::new()
            },
            top_feats.join(","),
        );

        Some(json!({
            "ts": utc_now_iso(),
            "target_id": tid,
            "tier": 2,
            "tier_status": tier_label,
            "r2_gated": r2_gated,
            "tail_gated": tail_gated,
            "n_samples": reg_n,
            "window_n": win_len,
            "recent_level": recent_level,
            "fit_ms": (ms * 100.0).round() / 100.0,
            "refit_count": self.refit_count,
            "val_reg_r2": (val_r2 * 10000.0).round() / 10000.0,
            "val_reg_mae": (val_mae * 10000.0).round() / 10000.0,
            "val_tail_auc": (val_tail_auc * 10000.0).round() / 10000.0,
            "tail_auc_held": tail_auc_held,
            "val_pos": val_pos,
            "val_neg": val_neg,
            "top_features": top_feats_with_gain,
            "n_zero_gain_features": n_zero_gain_features,
            "n_arm_delta_models": self.arm_delta_models.len(),
            "has_tail_clf": self.tail_clf.is_some(),
            "recube_validated_for_extension": self.recube_validated,
            "has_recube_clf": self.recube_clf.is_some(),
        }))
    }
}

/// Split counts per cuber; the opt-in two-ply key appears only once it was used.
pub fn cuber_counts_json(factor: u64, factor_2ply: u64, march: u64) -> Value {
    let mut m = json!({ "factor_lookahead": factor, "march_cu": march });
    if factor_2ply > 0 {
        m["factor_lookahead_2ply"] = json!(factor_2ply);
    }
    m
}

pub struct AdaptiveController {
    pub opts: ControllerOptions,
    pub enable_bcp0: bool,
    pub adaptive_timeout_max: Option<f64>,
    pub adaptive_binary_recube: bool,
    pub no_timeout_shortening: bool,
    pub explore_cpu_pct: Option<f64>,
    pub horizon_ml: bool,
    pub actual_recube_cost: bool,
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
    pub fn new(opts: ControllerOptions) -> Self {
        Self {
            opts,
            enable_bcp0: true,
            adaptive_timeout_max: None,
            adaptive_binary_recube: false,
            no_timeout_shortening: false,
            explore_cpu_pct: None,
            horizon_ml: false,
            actual_recube_cost: false,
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
        let allowed = self.opts.allowed_arms.clone();
        self.targets
            .entry(tid.to_string())
            .or_insert_with(|| TargetControllerState::new(q, allowed.as_deref()))
    }

    /// Warm-start Tier-2 models at launch from historical `verified_<tid>.jsonl`
    /// (and optional sibling `recube_trees_<tid>.jsonl`) in either a directory or single JSONL file.
    pub fn warm_start_from_path(
        &mut self,
        warm_path: &Path,
        target_ids: &[String],
        target_qs: &HashMap<String, u32>,
        cache: &BaseCnfCache,
    ) -> Result<usize, String> {
        self.load_historical_samples(warm_path, target_ids, target_qs, cache, false)
    }

    /// Resume-safe rehydration: if `--run-dir` already contains `verified_<tid>.jsonl`
    /// (and optional `recube_trees_<tid>.jsonl`) for any target whose in-memory Tier-2
    /// training buffer is currently empty, rebuild `train_buf`, causal history, and
    /// `parent_info` from those existing logs without double-counting `exploit_leaves_done`,
    /// then immediately trigger `[REFIT]`.
    pub fn rehydrate_from_run_dir(
        &mut self,
        run_dir: &Path,
        target_ids: &[String],
        target_qs: &HashMap<String, u32>,
        cache: &BaseCnfCache,
    ) -> Result<usize, String> {
        if self.opts.mode == ControllerMode::Off || !run_dir.is_dir() {
            return Ok(0);
        }
        let missing_tids: Vec<String> = target_ids
            .iter()
            .filter(|tid| {
                let buf_empty = self
                    .targets
                    .get(*tid)
                    .map(|ts| ts.train_buf.is_empty())
                    .unwrap_or(true);
                buf_empty && run_dir.join(format!("verified_{}.jsonl", tid)).exists()
            })
            .cloned()
            .collect();
        if missing_tids.is_empty() {
            return Ok(0);
        }
        self.load_historical_samples(run_dir, &missing_tids, target_qs, cache, true)
    }

    fn load_historical_samples(
        &mut self,
        warm_path: &Path,
        target_ids: &[String],
        target_qs: &HashMap<String, u32>,
        cache: &BaseCnfCache,
        preserve_existing_counts: bool,
    ) -> Result<usize, String> {
        if self.opts.mode == ControllerMode::Off {
            return Ok(0);
        }
        let mut total_loaded = 0usize;

        let pairs: Vec<(String, PathBuf, Option<PathBuf>)> = if warm_path.is_file() {
            let fname = warm_path.file_name().and_then(|s| s.to_str()).unwrap_or("");
            let guessed_tid = fname
                .strip_prefix("verified_")
                .and_then(|s| s.strip_suffix(".jsonl"))
                .map(|s| s.to_string())
                .or_else(|| target_ids.first().cloned())
                .unwrap_or_else(|| "kg3_f2_r12".to_string());
            let tree_p = warm_path
                .parent()
                .map(|p| p.join(format!("recube_trees_{}.jsonl", guessed_tid)))
                .filter(|p| p.exists());
            vec![(guessed_tid, warm_path.to_path_buf(), tree_p)]
        } else if warm_path.is_dir() {
            let mut v = Vec::new();
            for tid in target_ids {
                let vp = warm_path.join(format!("verified_{}.jsonl", tid));
                if vp.exists() {
                    let tp = warm_path.join(format!("recube_trees_{}.jsonl", tid));
                    v.push((tid.clone(), vp, tp.exists().then_some(tp)));
                }
            }
            v
        } else {
            return Err(format!(
                "--controller-warm-start path does not exist: {}",
                warm_path.display()
            ));
        };

        for (tid, ver_path, tree_opt) in pairs {
            let q = *target_qs
                .get(&tid)
                .unwrap_or(if tid.contains("_f3_") { &3 } else { &2 });

            let ver_txt = fs::read_to_string(&ver_path)
                .map_err(|e| format!("Failed reading warm-start {}: {}", ver_path.display(), e))?;
            let ver_rows: Vec<VerifiedRecord> = ver_txt
                .lines()
                .filter_map(|l| serde_json::from_str::<VerifiedRecord>(l.trim()).ok())
                .filter(|r| !r.is_refutation)
                .collect();

            let edge_rows: Vec<RecubeTreeEdge> = tree_opt
                .as_ref()
                .and_then(|p| fs::read_to_string(p).ok())
                .map(|txt| {
                    txt.lines()
                        .filter_map(|l| serde_json::from_str::<RecubeTreeEdge>(l.trim()).ok())
                        .collect()
                })
                .unwrap_or_default();

            // Reconstruct cube_lits where recube_trees is available
            let mut tag_lits: HashMap<String, Vec<i32>> = HashMap::new();
            let mut tag_last: HashMap<String, Vec<i32>> = HashMap::new();
            let mut tag_parent: HashMap<String, String> = HashMap::new();
            for bid in 0..128 {
                tag_lits.insert(format!("{}_b{:03}", tid, bid), Vec::new());
            }
            for _ in 0..14 {
                let mut ch = false;
                for e in &edge_rows {
                    if let Some(pl) = tag_lits.get(&e.parent_tag).cloned() {
                        for (ct, cl) in e.child_tags.iter().zip(e.cubes.iter()) {
                            if !tag_lits.contains_key(ct) {
                                let mut comb = pl.clone();
                                comb.extend_from_slice(cl);
                                tag_lits.insert(ct.clone(), comb);
                                tag_last.insert(ct.clone(), cl.clone());
                                tag_parent.insert(ct.clone(), e.parent_tag.clone());
                                ch = true;
                            }
                        }
                    }
                }
                if !ch {
                    break;
                }
            }

            // Merge verified leaves and recube edges in chronological timestamp order so the
            // 80/20 warm-start validation split has realistic positive/negative label balance.
            enum WarmItem<'a> {
                Ver(&'a VerifiedRecord),
                Rec(&'a RecubeTreeEdge),
            }
            let mut merged: Vec<(String, WarmItem<'_>)> =
                Vec::with_capacity(ver_rows.len() + edge_rows.len());
            for r in &ver_rows {
                merged.push((r.ts.clone(), WarmItem::Ver(r)));
            }
            for e in &edge_rows {
                if e.reason.is_some() {
                    merged.push((e.ts.clone().unwrap_or_default(), WarmItem::Rec(e)));
                }
            }
            merged.sort_by(|a, b| a.0.cmp(&b.0));

            let start_idx = merged.len().saturating_sub(MAX_TRAIN_BUFFER);
            let slice = &merged[start_idx..];
            let mut used_bids: Vec<usize> = slice
                .iter()
                .map(|(_, it)| match it {
                    WarmItem::Ver(r) => r.branch_id,
                    WarmItem::Rec(e) => e.branch_id,
                })
                .collect::<HashSet<_>>()
                .into_iter()
                .collect();
            used_bids.sort_unstable();
            let _ = cache.preload_target_branches(&tid, &used_bids, true);

            let est_cpu = self.base_timeout_for(&tid, false);
            let ts = self.ensure_target(&tid, q);
            let anchor_id = ts.anchor_id();

            // Resume the recent growth window from this run only. The merge
            // excludes coverage records and initial partitions without a reason.
            // Legacy timestamps have second precision, so boundary ties are approximate.
            if preserve_existing_counts && ts.recent_recube_flags.is_empty() {
                for (_, item) in &merged[merged.len().saturating_sub(200)..] {
                    match item {
                        WarmItem::Ver(_) => ts.record_branching(false, 0),
                        WarmItem::Rec(e) => ts.record_branching(true, e.child_tags.len()),
                    }
                }
            }

            // Rehydrate parent_info (and cuber provenance) for pending children from recube_trees
            for e in &edge_rows {
                let reason = e.reason.as_deref().unwrap_or("");
                if let Some(c) = e.cuber.as_deref() {
                    for ct in &e.child_tags {
                        ts.child_cuber
                            .entry(ct.clone())
                            .or_insert_with(|| c.to_string());
                    }
                }
                for (ct, cl) in e.child_tags.iter().zip(e.cubes.iter()) {
                    ts.parent_info
                        .entry(ct.clone())
                        .or_insert_with(|| ParentContext {
                            parent_tag: e.parent_tag.clone(),
                            parent_recubed: e.reason.is_some(),
                            parent_lrat_cap: reason == "LRAT_SIZE_CAP"
                                || reason == "PROOF_SIZE_CAP",
                            parent_n_cubes: e.n_cubes.max(1),
                            parent_cpu_sec: if e.reason.is_some() { est_cpu } else { 0.0 },
                            parent_conflicts: 0,
                            last_step_lits: cl.clone(),
                        });
                }
            }

            let mut loaded_ver_tid = 0usize;
            let mut loaded_rec_tid = 0usize;

            for (_, item) in slice {
                match item {
                    WarmItem::Ver(r) => {
                        let Ok(bd) = cache.get(&tid, r.branch_id, true) else {
                            continue;
                        };
                        let cl = tag_lits.get(&r.branch_tag).cloned().unwrap_or_default();
                        let ptag = tag_parent
                            .get(&r.branch_tag)
                            .cloned()
                            .unwrap_or_else(|| infer_parent_tag(&r.branch_tag));
                        let pctx = ParentContext {
                            parent_tag: ptag.clone(),
                            parent_n_cubes: 16,
                            last_step_lits: tag_last
                                .get(&r.branch_tag)
                                .cloned()
                                .unwrap_or_default(),
                            ..Default::default()
                        };
                        let (feat, _) = ts.history.extract_features(
                            &bd,
                            &bd.bcp0,
                            r.branch_id,
                            &r.branch_tag,
                            r.rec_level,
                            &cl,
                            &pctx,
                            true,
                        );
                        let arm_id = r.arm_id.clone().unwrap_or_else(|| {
                            if r.solver.contains("kissat") {
                                if q == 2 {
                                    "kissat_unsat_smallproof".to_string()
                                } else {
                                    "kissat_unsat".to_string()
                                }
                            } else if r.solver.contains("cadical") {
                                "cadical_unsat".to_string()
                            } else {
                                anchor_id.clone()
                            }
                        });
                        let log_c = (1.0 + r.cpu_sec.max(0.0)).ln();
                        ts.history.record_completion(
                            &ptag,
                            r.branch_id,
                            r.rec_level,
                            r.cpu_sec,
                            false,
                        );
                        if ts.train_buf.len() >= MAX_TRAIN_BUFFER {
                            ts.train_buf.pop_front();
                        }
                        ts.train_buf.push_back(TrainSample {
                            features: feat,
                            arm_id,
                            rec_level: r.rec_level,
                            log_c_eff: log_c,
                            is_tail: if r.cpu_sec > 120.0 { 1.0 } else { 0.0 },
                            is_recubed: 0.0,
                        });
                        loaded_ver_tid += 1;
                        total_loaded += 1;
                    }
                    WarmItem::Rec(e) => {
                        let Ok(bd) = cache.get(&tid, e.branch_id, true) else {
                            continue;
                        };
                        let cl = tag_lits.get(&e.parent_tag).cloned().unwrap_or_default();
                        let ptag = tag_parent
                            .get(&e.parent_tag)
                            .cloned()
                            .unwrap_or_else(|| infer_parent_tag(&e.parent_tag));
                        let pctx = ParentContext {
                            parent_tag: ptag.clone(),
                            parent_n_cubes: 16,
                            last_step_lits: tag_last
                                .get(&e.parent_tag)
                                .cloned()
                                .unwrap_or_default(),
                            ..Default::default()
                        };
                        let (feat, _) = ts.history.extract_features(
                            &bd,
                            &bd.bcp0,
                            e.branch_id,
                            &e.parent_tag,
                            e.rec_level,
                            &cl,
                            &pctx,
                            true,
                        );
                        ts.history.record_completion(
                            &ptag,
                            e.branch_id,
                            e.rec_level,
                            est_cpu,
                            true,
                        );
                        if ts.train_buf.len() >= MAX_TRAIN_BUFFER {
                            ts.train_buf.pop_front();
                        }
                        ts.train_buf.push_back(TrainSample {
                            features: feat,
                            arm_id: anchor_id.clone(),
                            rec_level: e.rec_level,
                            log_c_eff: (1.0 + est_cpu).ln(),
                            is_tail: 1.0,
                            is_recubed: 1.0,
                        });
                        loaded_rec_tid += 1;
                        total_loaded += 1;
                    }
                }
            }

            if preserve_existing_counts {
                ts.exploit_leaves_done = ts.exploit_leaves_done.max(loaded_ver_tid);
                ts.total_timeouts = ts.total_timeouts.max(loaded_rec_tid);
            } else {
                ts.exploit_leaves_done += loaded_ver_tid;
                ts.total_timeouts += loaded_rec_tid;
            }
        }

        // Immediately run Tier-2 warm-start/resume refit (prints [REFIT] & writes controller_refits.jsonl)
        let _ = self.maybe_refit(true);
        Ok(total_loaded)
    }

    #[allow(clippy::too_many_arguments)]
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
            self.opts.default_ss3_timeout
        } else {
            self.opts.default_hard_timeout
        };
        if is_refutation {
            t.max(120.0)
        } else {
            t
        }
    }

    fn resolve_recube_depth(
        &self,
        pending_count: usize,
        rec_level: usize,
        p_timeout: f64,
    ) -> usize {
        match self.opts.recube_depth_policy {
            RecubeDepthPolicy::Fixed(d) => d,
            RecubeDepthPolicy::Auto => {
                if self.opts.mode != ControllerMode::Active {
                    2 // Phase 2 empirically proven default when fixed/non-active
                } else if pending_count >= 64 && (rec_level >= 4 || p_timeout < 0.60) {
                    2
                } else if pending_count >= 32 && rec_level >= 2 {
                    3
                } else {
                    4
                }
            }
        }
    }

    pub fn decide(
        &mut self,
        tid: &str,
        q: u32,
        spec: &LeafSpec,
        branch_data: &BaseBranchData,
        active_bcp0: &Bcp0Engine,
        pending_count: usize,
        solver_override: &str,
    ) -> (ArmDecision, [f64; N_TOTAL_FEATURES]) {
        let base_to = self.base_timeout_for(tid, spec.is_refutation);
        let fixed_or_default_depth = match self.opts.recube_depth_policy {
            RecubeDepthPolicy::Fixed(d) => d,
            RecubeDepthPolicy::Auto => 2,
        };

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
            "nodus" => ArmConfig {
                arm_id: "nodus_xor".to_string(),
                solver: SolverKind::Nodus,
                extra_flags: vec!["--xor".to_string()],
                q_filter: None,
                is_anchor: true,
            },
            "nodus-unsat" => ArmConfig {
                arm_id: "nodus_unsat".to_string(),
                solver: SolverKind::Nodus,
                extra_flags: vec!["--unsat".to_string(), "--xor".to_string()],
                q_filter: None,
                is_anchor: true,
            },
            "nodus-noxor" => ArmConfig {
                arm_id: "nodus_noxor".to_string(),
                solver: SolverKind::Nodus,
                extra_flags: vec!["--no-xor".to_string()],
                q_filter: None,
                is_anchor: true,
            },
            _ => anchor_arm_for_field(q),
        };

        if self.opts.mode == ControllerMode::Off || spec.is_refutation {
            let dec = ArmDecision {
                arm_id: baseline_arm.arm_id,
                solver: baseline_arm.solver,
                extra_solver_flags: baseline_arm.extra_flags,
                timeout_sec: base_to,
                recube_depth: fixed_or_default_depth,
                is_explore: false,
                early_recube: false,
                expected_cpu_sec: 0.0,
                p_timeout: 0.0,
                specialist_cap_sec: None,
                handoff_arm: None,
            };
            return (dec, [0.0; N_TOTAL_FEATURES]);
        }

        let enable_bcp0 = self.enable_bcp0;
        let max_rec_lvl = self.opts.max_rec_level;
        let tier2_min = self.opts.tier2_min_leaves;
        let allowed_arms = self.opts.allowed_arms.clone();

        let ts = self
            .targets
            .entry(tid.to_string())
            .or_insert_with(|| TargetControllerState::new(q, allowed_arms.as_deref()));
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
            active_bcp0,
            spec.branch_id,
            &spec.branch_tag,
            spec.rec_level,
            &spec.cube_lits,
            &pctx,
            enable_bcp0,
        );

        let bcp_conflict = bcp_opt.map(|b| b.conflict > 0.5).unwrap_or(false);
        let bcp_vars_left = bcp_opt.map(|b| b.vars_left.round() as usize).unwrap_or(0);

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

        let use_tier2_routing = ts.is_tier2_routing_active(tier2_min);
        let tail_calibrated = ts.is_tail_model_calibrated(tier2_min);

        let mut best_kissat_arm: Option<ArmConfig> = None;
        let mut chosen_arm: ArmConfig = if use_tier2_routing {
            let active = ts.active_arms();
            let mut best = active[0].clone();
            let mut best_pred = f64::INFINITY;
            let mut best_kissat_pred = f64::INFINITY;
            for arm in active {
                let delta = if let Some(dm) = ts.arm_delta_models.get(&arm.arm_id) {
                    dm.predict_one(&features).clamp(-1.5, 1.5)
                } else {
                    let r = ts
                        .arm_stats
                        .get(&arm.arm_id)
                        .map(|s| s.mean_reward())
                        .unwrap_or(0.0);
                    -r
                };
                let score = exp_log_cpu + delta;
                if arm.solver == SolverKind::Kissat && score < best_kissat_pred {
                    best_kissat_pred = score;
                    best_kissat_arm = Some(arm.clone());
                }
                // Strict specialist guard: on F2, CaDiCaL is ONLY allowed for predicted fast leaves
                // (<= 25.0s) when the Tier-2 regressor is well-calibrated (reg_r2 >= 0.15).
                if q == 2
                    && arm.solver == SolverKind::Cadical
                    && !arm.is_anchor
                    && (ts.last_reg_r2 < F2_CADICAL_R2_MIN
                        || expected_cpu_sec > F2_CADICAL_MAX_PRED_CPU)
                {
                    continue;
                }
                if score < best_pred {
                    best_pred = score;
                    best = arm.clone();
                }
            }
            best
        } else {
            // Tier 1 (or Tier 2 r2_gated fallback): Discounted Thompson Sampling over paired Explore rewards.
            // On F2 in uncontextual mode, keep CaDiCaL out of Exploit routing.
            let active: Vec<ArmConfig> = ts.active_arms().into_iter().cloned().collect();
            let mut best = active[0].clone();
            let mut best_val = f64::NEG_INFINITY;
            for arm in active {
                if q == 2 && arm.solver == SolverKind::Cadical && !arm.is_anchor {
                    continue;
                }
                let draw = if let Some(st) = ts.arm_stats.get(&arm.arm_id) {
                    if st.is_anchor {
                        0.0
                    } else if st.paired_total == 0 {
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

        // Compare probabilities at one fixed CPU horizon, never across different
        // solver backends or through an uncalibrated model. Legacy guardrails
        // remain authoritative. F2 CaDiCaL specialist routing is unchanged.
        // Shadow logs the same candidate, then returns the unchanged baseline below.
        if self.horizon_ml {
            chosen_arm = ts.horizon_choice(chosen_arm, expected_cpu_sec, &features);
        }

        let total_timeouts = ts.total_timeouts;
        let recent_recube_count = ts.recent_recube_flags.len();
        let ebf = ts.effective_branching_factor();
        let recube_rate = ts.recent_recube_rate();
        let kissat_fallback = best_kissat_arm.or_else(|| {
            ts.active_arms()
                .into_iter()
                .find(|a| a.solver == SolverKind::Kissat)
                .cloned()
                .or_else(|| Some(anchor_arm_for_field(2)))
        });
        let eff_p_timeout = if tail_calibrated { p_timeout } else { 0.0 };
        let growth = Growth {
            samples: recent_recube_count,
            ebf,
            recube_rate,
            level: spec.rec_level,
        };
        let calibrated = ts.recube_validated && tail_calibrated;
        let adapted_depth = if self.adaptive_binary_recube
            && growth.binary(self.opts.recube_depth_policy, pending_count)
        {
            1
        } else {
            self.resolve_recube_depth(pending_count, spec.rec_level, eff_p_timeout)
        };
        let adapted_timeout = if let Some(extra) =
            growth.extension(base_to, self.adaptive_timeout_max, calibrated, p_timeout)
        {
            extra
        } else if !self.no_timeout_shortening
            && tail_calibrated
            && total_timeouts >= 15
            && p_timeout >= 0.55
        {
            (base_to * 0.5).max(120.0).min(base_to)
        } else {
            base_to
        };

        let early_recube = !self.no_timeout_shortening
            && tail_calibrated
            && !bcp_conflict
            && total_timeouts >= 25
            && p_timeout >= 0.80
            && spec.rec_level + 2 < max_rec_lvl
            && ebf < 1.0;

        // Fast specialist escape hatch on F2: cap CaDiCaL at clamp(5 * pred_cpu, 15, 25)s
        // and hand off cleanly to best active Kissat arm if exceeded.
        let (specialist_cap_sec, handoff_arm) =
            if q == 2 && chosen_arm.solver == SolverKind::Cadical && !chosen_arm.is_anchor {
                let cap = (5.0 * expected_cpu_sec)
                    .clamp(F2_SPECIALIST_CAP_MIN, F2_SPECIALIST_CAP_MAX)
                    .min(adapted_timeout);
                (Some(cap), kissat_fallback)
            } else {
                (None, None)
            };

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
            specialist_cap_sec,
            handoff_arm,
        };

        self.total_decisions += 1;
        if recommended.arm_id != baseline_arm.arm_id {
            self.shadow_disagreements += 1;
        }

        if self.opts.log_decisions {
            outln!(
                "[DECIDE] {}:{} arm={} timeout={:.0}s depth={} pred_cpu={:.2}s p_to={:.3} bcp0_vars={}",
                tid,
                spec.branch_tag,
                if self.opts.mode == ControllerMode::Shadow {
                    &baseline_arm.arm_id
                } else {
                    &recommended.arm_id
                },
                if self.opts.mode == ControllerMode::Shadow {
                    base_to
                } else {
                    recommended.timeout_sec
                },
                if self.opts.mode == ControllerMode::Shadow {
                    fixed_or_default_depth
                } else {
                    recommended.recube_depth
                },
                recommended.expected_cpu_sec,
                recommended.p_timeout,
                bcp_vars_left,
            );
        }

        if self.opts.mode == ControllerMode::Shadow {
            if let Some(ref lp) = self.opts.events_log_path {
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
                        "bcp0_vars_left": bcp_vars_left,
                    }),
                );
            }
            let baseline_dec = ArmDecision {
                arm_id: baseline_arm.arm_id,
                solver: baseline_arm.solver,
                extra_solver_flags: baseline_arm.extra_flags,
                timeout_sec: base_to,
                recube_depth: fixed_or_default_depth,
                is_explore: false,
                early_recube: false,
                expected_cpu_sec: recommended.expected_cpu_sec,
                p_timeout: recommended.p_timeout,
                specialist_cap_sec: None,
                handoff_arm: None,
            };
            return (baseline_dec, features);
        }

        (recommended, features)
    }

    pub fn sample_explore_job(
        &mut self,
        tid: &str,
        pending_count: usize,
        cpu_slots: usize,
    ) -> Option<(LeafSpec, ArmDecision, f64, String, [f64; N_TOTAL_FEATURES])> {
        if self.opts.mode == ControllerMode::Off || self.opts.explore_workers == 0 {
            return None;
        }
        if cpu_slots < 4 || pending_count < 64 {
            return None;
        }
        let ts = self.targets.get_mut(tid)?;
        let cand = ts.explore_pool.pop_front()?;

        let is_cand_allowed = |a: &ArmConfig| -> bool {
            a.arm_id != cand.exploit_arm_id
                && !(ts.q == 2
                    && a.solver == SolverKind::Cadical
                    && !a.is_anchor
                    && cand.exploit_c_eff > 30.0)
        };

        // First check if any cooled-down arm is eligible for an Explore probation probe
        let probation_arm: Option<ArmConfig> = ts
            .arms
            .iter()
            .filter(|a| {
                is_cand_allowed(a)
                    && ts
                        .arm_stats
                        .get(&a.arm_id)
                        .map(|st| ts.is_eligible_for_probation(st))
                        .unwrap_or(false)
            })
            .min_by_key(|a| {
                ts.arm_stats
                    .get(&a.arm_id)
                    .map(|s| s.probation_paired_r.len())
                    .unwrap_or(0)
            })
            .cloned();

        let chosen = if let Some(pa) = probation_arm {
            pa
        } else {
            let active: Vec<ArmConfig> = ts
                .active_arms()
                .into_iter()
                .filter(|a| is_cand_allowed(a))
                .cloned()
                .collect();
            if active.is_empty() {
                return None;
            }
            active.into_iter().min_by_key(|a| {
                ts.arm_stats
                    .get(&a.arm_id)
                    .map(|s| s.paired_total)
                    .unwrap_or(0)
            })?
        };

        let max_explore_timeout = if self.explore_cpu_pct.is_some() {
            self.opts.default_hard_timeout.max(120.0)
        } else {
            120.0
        };
        let explore_timeout = (2.5 * cand.exploit_c_eff).min(max_explore_timeout).max(5.0);
        let dec = ArmDecision {
            arm_id: chosen.arm_id,
            solver: chosen.solver,
            extra_solver_flags: chosen.extra_flags,
            timeout_sec: explore_timeout,
            recube_depth: 2,
            is_explore: true,
            early_recube: false,
            expected_cpu_sec: cand.exploit_c_eff,
            p_timeout: 0.0,
            specialist_cap_sec: None,
            handoff_arm: None,
        };
        Some((
            cand.spec,
            dec,
            cand.exploit_c_eff,
            cand.exploit_arm_id,
            cand.exploit_features,
        ))
    }

    pub fn charge_cancelled_exploration(&mut self, tid: &str, cpu: f64) {
        self.total_explore_cpu_sec += cpu;
        if let Some(ts) = self.targets.get_mut(tid) {
            ts.explore_cpu_sec += cpu;
        }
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
        if self.opts.mode == ControllerMode::Off || spec.is_refutation {
            return;
        }
        let allowed = self.opts.allowed_arms.clone();
        let ts = self
            .targets
            .entry(tid.to_string())
            .or_insert_with(|| TargetControllerState::new(q, allowed.as_deref()));
        let anchor_id = ts.anchor_id();

        let measured_cpu = outcome.total_measured_cpu();
        let recube_penalty = outcome.child_cost(
            self.actual_recube_cost,
            decision.recube_depth,
            ts.avg_child_cpu,
        );
        let c_eff = measured_cpu + recube_penalty;
        let log_c_eff = (1.0 + c_eff.max(0.0)).ln();
        // Exp N shadow fields of an exploit leaf: (parent_cuber, survivor, flagged, audit).
        let mut exp_n_fields: Option<(String, bool, bool, bool)> = None;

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
            ts.explore_done += 1;
            ts.explore_cpu_sec += measured_cpu;

            if let (Some(base_cpu), Some(base_arm)) = (paired_base_cpu, paired_base_arm) {
                let cand_cpu = if outcome.status == "UNSAT" || outcome.status == "SAT" {
                    measured_cpu
                } else if self.explore_cpu_pct.is_some() {
                    measured_cpu.max(decision.timeout_sec).max(base_cpu) * 1.15
                } else {
                    decision.timeout_sec * 1.15
                };
                let direct_log_r = ((base_cpu + 0.05) / (cand_cpu + 0.05)).ln();
                let (wins, total) = if base_arm == anchor_id {
                    if let Some(st) = ts.arm_stats.get_mut(&decision.arm_id) {
                        st.update_paired_reward(direct_log_r, 3.0);
                        (st.paired_wins, st.paired_total)
                    } else {
                        (0, 0)
                    }
                } else if decision.arm_id == anchor_id {
                    let r_exp = ((cand_cpu + 0.05) / (base_cpu + 0.05)).ln();
                    if let Some(st) = ts.arm_stats.get_mut(base_arm) {
                        st.update_paired_reward(r_exp, 3.0);
                        (st.paired_wins, st.paired_total)
                    } else {
                        (0, 0)
                    }
                } else {
                    let base_offset = ts
                        .arm_stats
                        .get(base_arm)
                        .map(|s| s.mean_reward())
                        .unwrap_or(0.0);
                    let r_rel = direct_log_r + base_offset;
                    if let Some(st) = ts.arm_stats.get_mut(&decision.arm_id) {
                        st.update_paired_reward(r_rel, 1.5);
                        (st.paired_wins, st.paired_total)
                    } else {
                        (0, 0)
                    }
                };
                outln!(
                    "[EXPLORE] {}:{} arm={} vs {} base_cpu={:.2}s cand_cpu={:.2}s log_r={:+.3} wins={}/{}",
                    tid,
                    spec.branch_tag,
                    decision.arm_id,
                    base_arm,
                    base_cpu,
                    cand_cpu,
                    direct_log_r,
                    wins,
                    total,
                );
            }
        } else {
            let parent_cuber = ts
                .child_cuber
                .get(&spec.branch_tag)
                .cloned()
                .unwrap_or_else(|| "legacy".to_string());
            let audit = exp_n_shadow_audit(&spec.branch_tag);
            let (survivor, flagged) = ts.exp_n.record(
                &parent_cuber,
                decision.p_timeout,
                outcome.solve_cpu_sec,
                outcome.recubed,
                audit,
            );
            exp_n_fields = Some((parent_cuber, survivor, flagged, audit));
            ts.exploit_leaves_done += 1;
            ts.leaves_since_refit += 1;
            if outcome.recubed {
                ts.total_timeouts += 1;
            } else if outcome.status == "UNSAT" {
                ts.avg_child_cpu = 0.96 * ts.avg_child_cpu + 0.04 * measured_cpu;
            }
            ts.record_branching(outcome.recubed, outcome.n_children_spawned);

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
                rec_level: spec.rec_level,
                log_c_eff,
                is_tail: if outcome.recubed || measured_cpu > 120.0 {
                    1.0
                } else {
                    0.0
                },
                is_recubed: if outcome.recubed { 1.0 } else { 0.0 },
            });

            let candidate_max = if self.explore_cpu_pct.is_some() {
                self.opts.default_hard_timeout.max(90.0)
            } else {
                90.0
            };
            if outcome.status == "UNSAT" && measured_cpu >= 1.0 && measured_cpu <= candidate_max {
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

        // Immediate guardrail check & stdout reporting
        if outcome.fallback_triggered {
            outln!(
                "[GUARDRAIL] {} arm={} action=REVERT_ANCHOR reason=leaf_fallback({})",
                tid,
                decision.arm_id,
                outcome.status
            );
        }

        let mut guardrail_event: Option<(String, String, String)> = None;
        if let Some((action, reason)) = ts.check_guardrails(&decision.arm_id) {
            guardrail_event = Some((decision.arm_id.clone(), action, reason));
        } else if let Some(b_arm) = paired_base_arm {
            if let Some((action, reason)) = ts.check_guardrails(b_arm) {
                guardrail_event = Some((b_arm.to_string(), action, reason));
            }
        }
        if let Some((g_arm, action, reason)) = guardrail_event {
            let is_revive = action == "REVIVED";
            if !is_revive {
                self.guardrail_demotions += 1;
            }
            outln!(
                "[GUARDRAIL] {} arm={} action={} reason={}",
                tid,
                g_arm,
                action,
                reason
            );
            if let Some(ref lp) = self.opts.events_log_path {
                let _ = append_jsonl(
                    lp,
                    &json!({
                        "event": if is_revive { "guardrail_revive" } else { "guardrail_demote" },
                        "ts": utc_now_iso(),
                        "target_id": tid,
                        "arm_id": g_arm,
                        "action": action,
                        "reason": reason,
                    }),
                );
            }
        }

        if let Some(ref lp) = self.opts.events_log_path {
            let mut ev = json!({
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
                    "archive_cpu_sec": outcome.zstd_sec,
                    "specialist_cpu_sec": outcome.specialist_cpu_sec,
                    "children": outcome.n_children_spawned,
                    "child_cost_estimate_sec": recube_penalty,
                    "total_cpu_sec": (measured_cpu * 1000.0).round() / 1000.0,
                    "expected_cpu_sec": decision.expected_cpu_sec,
                    "p_timeout": decision.p_timeout,
                    "timeout_sec": decision.timeout_sec,
                    "recube_depth": decision.recube_depth,
                    "fallback": outcome.fallback_triggered,
                    "paired_base_cpu": paired_base_cpu,
                    "paired_base_arm": paired_base_arm,
            });
            if let Some((parent_cuber, survivor, flagged, audit)) = exp_n_fields {
                ev["parent_cuber"] = json!(parent_cuber);
                ev["exp_n_survivor"] = json!(survivor);
                ev["exp_n_flag"] = json!(flagged);
                ev["shadow_audit"] = json!(audit);
            }
            let _ = append_jsonl(lp, &ev);
        }
    }

    /// Record a fast-specialist cap handoff (e.g. F2 `cadical_unsat` hitting its 15-25s cap
    /// and handing off cleanly to Kissat). Does NOT increment `fallback_runs` and does NOT
    /// pollute the base cost regressor.
    #[allow(clippy::too_many_arguments)]
    pub fn record_specialist_handoff(
        &mut self,
        tid: &str,
        q: u32,
        spec: &LeafSpec,
        orig_arm_id: &str,
        handoff_arm_id: &str,
        pred_cpu_sec: f64,
        cap_sec: f64,
        specialist_cpu_sec: f64,
        handoff_cpu_sec: f64,
        handoff_status: &str,
    ) {
        if self.opts.mode == ControllerMode::Off || spec.is_refutation {
            return;
        }
        let allowed = self.opts.allowed_arms.clone();
        let ts = self
            .targets
            .entry(tid.to_string())
            .or_insert_with(|| TargetControllerState::new(q, allowed.as_deref()));

        if let Some(st) = ts.arm_stats.get_mut(orig_arm_id) {
            st.total_runs += 1;
            st.exploit_runs += 1;
            st.timeout_runs += 1;
            // Symmetrically update paired reward whether Kissat beat CaDiCaL's cap (r < 0)
            // or took longer / timed out (r >= 0), skipping only benign shutdown stops.
            if handoff_status != "BUDGET_STOP"
                && handoff_status != "CANCELLED_SAT"
                && handoff_cpu_sec > 0.0
            {
                let r = ((handoff_cpu_sec + 0.05) / (specialist_cpu_sec * 1.15 + 0.05)).ln();
                st.update_paired_reward(r, 1.5);
            }
        }
        if let Some(ref lp) = self.opts.events_log_path {
            let _ = append_jsonl(
                lp,
                &json!({
                    "event": "specialist_handoff",
                    "ts": utc_now_iso(),
                    "target_id": tid,
                    "branch_tag": spec.branch_tag,
                    "rec_level": spec.rec_level,
                    "orig_arm": orig_arm_id,
                    "handoff_arm": handoff_arm_id,
                    "pred_cpu_sec": (pred_cpu_sec * 100.0).round() / 100.0,
                    "cap_sec": (cap_sec * 100.0).round() / 100.0,
                    "specialist_cpu_sec": (specialist_cpu_sec * 1000.0).round() / 1000.0,
                    "handoff_cpu_sec": (handoff_cpu_sec * 1000.0).round() / 1000.0,
                    "handoff_status": handoff_status,
                }),
            );
        }
    }

    /// Capture actual attempt costs, excluding mixed solver handoffs, synthetic
    /// warm-start durations and the cost of descendants after splitting.
    pub fn record_horizon_observation(
        &mut self,
        spec: &LeafSpec,
        q: u32,
        decision: &ArmDecision,
        features: &[f64; N_TOTAL_FEATURES],
        cpu_sec: f64,
        certified: bool,
    ) {
        if !self.horizon_ml
            || self.opts.mode == ControllerMode::Off
            || decision.is_explore
            || spec.is_refutation
        {
            return;
        }
        let family = infer_parent_tag(&spec.branch_tag);
        let family = if family.is_empty() {
            spec.branch_tag.clone()
        } else {
            family
        };
        self.ensure_target(&spec.target_id, q).horizon.observe(
            &decision.arm_id,
            family,
            *features,
            cpu_sec,
            certified,
        );
    }

    pub fn maybe_refit(&mut self, force: bool) -> Option<Value> {
        if self.opts.mode == ControllerMode::Off {
            return None;
        }
        let elapsed = self.last_refit_time.elapsed().as_secs_f64();
        let min_leaves = self.opts.tier2_min_leaves;
        let every_leaves = self.opts.refit_every_leaves;
        let interval = self.opts.refit_interval_sec;
        let refits_log = self.opts.refits_log_path.clone();
        let horizon_ml = self.horizon_ml;

        let min_time_refit_leaves = (every_leaves / 4).max(25);
        let mut results = serde_json::Map::new();
        for (tid, ts) in &mut self.targets {
            if ts.train_buf.len() < min_leaves {
                continue;
            }
            let needs_initial_fit = ts.base_cost_model.is_none();
            let count_trigger = ts.leaves_since_refit >= every_leaves;
            let time_trigger =
                elapsed >= interval && ts.leaves_since_refit >= min_time_refit_leaves;
            if force || needs_initial_fit || count_trigger || time_trigger {
                ts.validate_extension = self.adaptive_timeout_max.is_some();
                if let Some(mut r) = ts.refit(tid, min_leaves) {
                    if horizon_ml {
                        ts.horizon.refit();
                        r["cpu_horizon"] = ts.horizon.telemetry();
                    }
                    self.total_refit_ms += r["fit_ms"].as_f64().unwrap_or(0.0);
                    if let Some(ref rp) = refits_log {
                        let _ = append_jsonl(rp, &r);
                    }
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

    /// Print dedicated live `[CTRL]` telemetry lines (called on every status interval).
    pub fn record_cuber(&mut self, tid: &str, q: u32, cuber_used: &str) {
        let ts = self.ensure_target(tid, q);
        match cuber_used {
            "factor_lookahead" => ts.cuber_factor_lookahead += 1,
            "factor_lookahead_2ply" => ts.cuber_factor_lookahead_2ply += 1,
            _ => ts.cuber_march_cu += 1,
        }
    }

    /// Record which cuber produced a split's children (Exp N provenance).
    pub fn register_child_cuber(
        &mut self,
        tid: &str,
        q: u32,
        child_tags: &[String],
        cuber_used: &str,
    ) {
        let ts = self.ensure_target(tid, q);
        for ct in child_tags {
            ts.child_cuber.insert(ct.clone(), cuber_used.to_string());
        }
    }

    /// Session split counts over all targets: `(factor_lookahead, factor_lookahead_2ply, march_cu)`.
    pub fn cuber_totals(&self) -> (u64, u64, u64) {
        let mut f = 0u64;
        let mut f2 = 0u64;
        let mut m = 0u64;
        for ts in self.targets.values() {
            f += ts.cuber_factor_lookahead;
            f2 += ts.cuber_factor_lookahead_2ply;
            m += ts.cuber_march_cu;
        }
        (f, f2, m)
    }

    pub fn print_status_lines(&self, target_order: &[String]) {
        if self.opts.mode == ControllerMode::Off {
            return;
        }
        for tid in target_order {
            let Some(ts) = self.targets.get(tid) else {
                continue;
            };
            let tier_label = ts.tier_status_label(self.opts.tier2_min_leaves);
            let tot_exp: u64 = ts.arm_stats.values().map(|s| s.exploit_runs).sum();
            let mut shares: Vec<(String, u64)> = ts
                .arms
                .iter()
                .filter_map(|a| {
                    let c = ts
                        .arm_stats
                        .get(&a.arm_id)
                        .map(|s| s.exploit_runs)
                        .unwrap_or(0);
                    if c > 0 {
                        Some((a.arm_id.clone(), c))
                    } else {
                        None
                    }
                })
                .collect();
            shares.sort_by(|a, b| b.1.cmp(&a.1));
            let arms_str = if tot_exp > 0 {
                shares
                    .iter()
                    .map(|(aid, c)| {
                        format!("{}:{:.0}%", aid, 100.0 * (*c as f64) / (tot_exp as f64))
                    })
                    .collect::<Vec<_>>()
                    .join(",")
            } else {
                "warming".to_string()
            };
            let factor2 = if ts.cuber_factor_lookahead_2ply > 0 {
                format!(",factor2:{}", ts.cuber_factor_lookahead_2ply)
            } else {
                String::new()
            };
            let held = if ts.tail_auc_held {
                format!(
                    " tail_auc_held=true(val_pos={},val_neg={})",
                    ts.last_val_pos, ts.last_val_neg
                )
            } else {
                String::new()
            };
            outln!(
                "[CTRL] {} tier={} arms={{{}}} cubers={{factor:{}{},march:{}}} explore={}({:.1}s) refits={} guardrails={}{} {}",
                tid,
                tier_label,
                arms_str,
                ts.cuber_factor_lookahead,
                factor2,
                ts.cuber_march_cu,
                ts.explore_done,
                ts.explore_cpu_sec,
                ts.refit_count,
                ts.guardrails_triggered,
                held,
                ts.exp_n.summary(),
            );
        }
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
                            "demote_is_fallback": st.demote_is_fallback,
                            "demote_reason": st.demote_reason,
                        }),
                    );
                }
            }
            let tier_fitted = ts.is_tier2_fitted(self.opts.tier2_min_leaves);
            let tier = if tier_fitted { 2 } else { 1 };
            let tier_status = ts.tier_status_label(self.opts.tier2_min_leaves);
            let r2_gated = tier_fitted && ts.last_reg_r2 < TIER2_R2_GATE;
            let tail_gated = tier_fitted && ts.last_tail_auc < TIER2_TAIL_AUC_GATE;
            t_map.insert(
                tid.clone(),
                json!({
                    "tier": tier,
                    "tier_status": tier_status,
                    "r2_gated": r2_gated,
                    "tail_gated": tail_gated,
                    "exploit_leaves_done": ts.exploit_leaves_done,
                    "train_buf_len": ts.train_buf.len(),
                    "refit_count": ts.refit_count,
                    "last_refit_ms": (ts.last_refit_ms * 100.0).round() / 100.0,
                    "last_val_reg_r2": (ts.last_reg_r2 * 10000.0).round() / 10000.0,
                    "last_val_reg_mae": (ts.last_reg_mae * 10000.0).round() / 10000.0,
                    "last_val_tail_auc": (ts.last_tail_auc * 10000.0).round() / 10000.0,
                    "last_top_feats": ts.last_top_feats,
                    "cpu_horizon": if self.horizon_ml { ts.horizon.telemetry() } else { Value::Null },
                    "effective_branching_factor": (ts.effective_branching_factor() * 1000.0).round() / 1000.0,
                    "cuber_counts": cuber_counts_json(
                        ts.cuber_factor_lookahead,
                        ts.cuber_factor_lookahead_2ply,
                        ts.cuber_march_cu,
                    ),
                    "tail_auc_held": ts.tail_auc_held,
                    "last_val_pos": ts.last_val_pos,
                    "last_val_neg": ts.last_val_neg,
                    "exp_n_shadow": ts.exp_n.telemetry(),
                    "arms": Value::Object(arms_j),
                }),
            );
        }
        json!({
            "mode": format!("{:?}", self.opts.mode).to_lowercase(),
            "tier2_min_leaves": self.opts.tier2_min_leaves,
            "refit_every_leaves": self.opts.refit_every_leaves,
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
                    "explore_done": ts.explore_done,
                    "explore_cpu_sec": ts.explore_cpu_sec,
                    "guardrails_triggered": ts.guardrails_triggered,
                    "cuber_factor_lookahead": ts.cuber_factor_lookahead,
                    "cuber_factor_lookahead_2ply": ts.cuber_factor_lookahead_2ply,
                    "cuber_march_cu": ts.cuber_march_cu,
                    "exp_n_shadow": ts.exp_n,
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
                ts.explore_done = tv.get("explore_done").and_then(|v| v.as_u64()).unwrap_or(0);
                ts.explore_cpu_sec = tv
                    .get("explore_cpu_sec")
                    .and_then(|v| v.as_f64())
                    .unwrap_or(0.0);
                ts.guardrails_triggered = tv
                    .get("guardrails_triggered")
                    .and_then(|v| v.as_u64())
                    .unwrap_or(0);
                ts.cuber_factor_lookahead = tv
                    .get("cuber_factor_lookahead")
                    .and_then(|v| v.as_u64())
                    .unwrap_or(0);
                ts.cuber_march_cu = tv
                    .get("cuber_march_cu")
                    .and_then(|v| v.as_u64())
                    .unwrap_or(0);
                ts.cuber_factor_lookahead_2ply = tv
                    .get("cuber_factor_lookahead_2ply")
                    .and_then(|v| v.as_u64())
                    .unwrap_or(0);
                // Absent in older state files: start from empty shadow stats.
                ts.exp_n = tv
                    .get("exp_n_shadow")
                    .and_then(|v| serde_json::from_value::<ExpNShadowStats>(v.clone()).ok())
                    .unwrap_or_default();
                if let Some(ast) = tv.get("arm_stats") {
                    if let Ok(parsed) =
                        serde_json::from_value::<HashMap<String, ArmStats>>(ast.clone())
                    {
                        for (k, mut v) in parsed {
                            if ts.arm_stats.contains_key(&k) {
                                let is_cur_anchor =
                                    ts.arms.iter().any(|a| a.arm_id == k && a.is_anchor);
                                v.is_anchor = is_cur_anchor;
                                // On resume, clear any old non-fallback permanent demotions (and never demote anchor).
                                if v.demoted {
                                    let is_fb = !is_cur_anchor
                                        && (v.demote_is_fallback
                                            || v.demote_reason
                                                .as_deref()
                                                .map(|r| r.contains("fallback"))
                                                .unwrap_or(false)
                                            || v.fallback_runs >= 3
                                            || (v.total_runs >= 10 && v.fallback_rate() > 0.03));
                                    if is_fb {
                                        v.demote_is_fallback = true;
                                    } else {
                                        outln!(
                                            "[GUARDRAIL] {} arm={} action=REVIVED reason=resume_clear_legacy_demotion",
                                            tid, k
                                        );
                                        v.demoted = false;
                                        v.demote_is_fallback = false;
                                        v.demote_reason = None;
                                        v.recent_paired_r.clear();
                                        v.probation_paired_r.clear();
                                    }
                                }
                                ts.arm_stats.insert(k, v);
                            }
                        }
                    }
                }
            }
        }
    }

    #[cfg(test)]
    pub fn set_test_calibration_metrics(&mut self, tid: &str, reg_r2: f64, tail_auc: f64) {
        if let Some(ts) = self.targets.get_mut(tid) {
            ts.last_reg_r2 = reg_r2;
            ts.last_tail_auc = tail_auc;
        }
    }
}

#[cfg(test)]
mod hold_and_shadow_tests {
    use super::*;

    const ANCHOR: &str = "kissat_unsat_smallproof";

    /// Push `n` anchor samples; `tail(i)` marks timeouts, which also get a separating feature.
    fn push_samples(
        ts: &mut TargetControllerState,
        n: usize,
        tail: impl Fn(usize) -> bool,
        separable: bool,
    ) {
        for i in 0..n {
            let is_tail = tail(i);
            let mut features = [0.0; N_TOTAL_FEATURES];
            if separable {
                features[0] = if is_tail { 1.0 } else { 0.0 };
                features[1] = (i % 7) as f64;
            }
            ts.train_buf.push_back(TrainSample {
                features,
                arm_id: ANCHOR.to_string(),
                rec_level: 4,
                log_c_eff: if is_tail {
                    5.0
                } else {
                    1.0 + (i % 5) as f64 * 0.1
                },
                is_tail: if is_tail { 1.0 } else { 0.0 },
                is_recubed: if is_tail { 1.0 } else { 0.0 },
            });
        }
    }

    #[test]
    fn growth_policy_dispatches_only_under_calibrated_difficulty() {
        use crate::tests::{default_test_ctrl_opts, make_dummy_branch};
        let mut opts = default_test_ctrl_opts(ControllerMode::Active);
        opts.default_hard_timeout = 460.;
        let mut ctl = AdaptiveController::new(opts);
        let branch = make_dummy_branch();
        let spec: LeafSpec = serde_json::from_value(json!({
            "target_id":"test_f2","branch_id":0,"branch_tag":"test_f2_b000_R4_c001",
            "rec_level":4, "cube_lits":[1]
        }))
        .unwrap();
        let decide = |c: &mut AdaptiveController, n| {
            c.decide("test_f2", 2, &spec, &branch, &branch.bcp0, n, "auto")
                .0
        };
        let ts = ctl.ensure_target("test_f2", 2);
        push_samples(ts, 200, |i| i % 2 == 1, true);
        ts.validate_extension = true;
        ts.refit("test_f2", 150).unwrap();
        assert!(ts.recube_validated && ts.is_tail_model_calibrated(150));
        assert!(decide(&mut ctl, 200).p_timeout >= 0.8);
        let growing = |c: &mut AdaptiveController, splits: usize| {
            let ts = c.ensure_target("test_f2", 2);
            ts.recent_recube_flags = (0..20).map(|i| (i < splits, 4)).collect();
        };
        growing(&mut ctl, 8);
        assert_eq!(decide(&mut ctl, 200).recube_depth, 2);
        assert_eq!(decide(&mut ctl, 200).timeout_sec, 460.);
        ctl.adaptive_binary_recube = true;
        assert_eq!(decide(&mut ctl, 200).recube_depth, 1);
        assert_ne!(decide(&mut ctl, 63).recube_depth, 1);
        // Binary splits at 45% recube rate yield EBF = 0.90 (< 1.0), but must
        // stay binary so switching back to 4-way does not bounce EBF to 1.80.
        ctl.ensure_target("test_f2", 2).recent_recube_flags = (0..20).map(|i| (i < 9, 2)).collect();
        assert_eq!(decide(&mut ctl, 200).recube_depth, 1);
        // At 20% recube rate (4-way EBF = 0.80 < 1.0), 4-way splits resume on a
        // modest queue, but stay binary when the backlog is large (>= 512).
        ctl.ensure_target("test_f2", 2).recent_recube_flags = (0..20).map(|i| (i < 4, 2)).collect();
        assert_eq!(decide(&mut ctl, 200).recube_depth, 2);
        assert_eq!(decide(&mut ctl, 512).recube_depth, 1);
        growing(&mut ctl, 8);
        ctl.adaptive_binary_recube = false;
        ctl.adaptive_timeout_max = Some(920.);
        assert_eq!(decide(&mut ctl, 200).timeout_sec, 920.);
        growing(&mut ctl, 5);
        assert_eq!(decide(&mut ctl, 200).timeout_sec, 690.);
        growing(&mut ctl, 4);
        assert_eq!(decide(&mut ctl, 200).timeout_sec, 460.);
        growing(&mut ctl, 8);
        ctl.ensure_target("test_f2", 2).recube_validated = false;
        assert_eq!(decide(&mut ctl, 200).timeout_sec, 460.);

        ctl.ensure_target("test_f2", 2).total_timeouts = 30;
        assert_eq!(decide(&mut ctl, 200).timeout_sec, 230.);
        ctl.no_timeout_shortening = true;
        assert_eq!(decide(&mut ctl, 200).timeout_sec, 460.);
        ctl.ensure_target("test_f2", 2).recube_validated = true;
        assert_eq!(decide(&mut ctl, 200).timeout_sec, 920.);
        ctl.adaptive_timeout_max = None;
        growing(&mut ctl, 2);
        let full = decide(&mut ctl, 200);
        assert!(!full.early_recube);
        assert_eq!(full.timeout_sec, 460.);
        ctl.no_timeout_shortening = false;
        assert!(decide(&mut ctl, 200).early_recube);
    }

    #[test]
    fn degenerate_validation_slice_holds_previous_open_gate() {
        let mut ts = TargetControllerState::new(2, None);
        // Non-degenerate: every 5th leaf times out (8 timeouts / 32 non-timeouts in validation).
        push_samples(&mut ts, 200, |i| i % 5 == 0, true);
        ts.refit("t", 150).unwrap();
        assert!(!ts.tail_auc_held);
        assert!(ts.tail_auc_valid);
        assert!(
            ts.last_val_pos >= MIN_VAL_CLASS_SAMPLES && ts.last_val_neg >= MIN_VAL_CLASS_SAMPLES
        );
        let open_auc = ts.last_tail_auc;
        assert!(
            open_auc >= TIER2_TAIL_AUC_GATE,
            "separable data opens the gate, got {open_auc}"
        );
        assert!(ts.is_tail_model_calibrated(150));

        // Degenerate: the newest leaves (whole validation slice) have no timeouts at all.
        push_samples(&mut ts, 200, |_| false, true);
        let rec = ts.refit("t", 150).unwrap();
        assert!(ts.tail_auc_held, "degenerate slice must hold");
        assert_eq!(ts.last_val_pos, 0);
        assert_eq!(ts.last_tail_auc, open_auc, "previous valid AUC is kept");
        assert!(ts.is_tail_model_calibrated(150), "gate stays open");
        assert_eq!(rec["tail_auc_held"], true);
        assert_eq!(rec["tail_gated"], false);
        assert_eq!(rec["val_pos"], 0);

        // Non-degenerate again but uninformative features: updates normally and closes the gate.
        push_samples(&mut ts, 400, |i| i % 4 == 0, false);
        ts.refit("t", 150).unwrap();
        assert!(!ts.tail_auc_held);
        assert!(
            ts.last_tail_auc < TIER2_TAIL_AUC_GATE,
            "got {}",
            ts.last_tail_auc
        );
        assert!(!ts.is_tail_model_calibrated(150));
    }

    #[test]
    fn degenerate_slice_before_any_valid_refit_keeps_gate_closed() {
        let mut ts = TargetControllerState::new(2, None);
        // Only 3 timeouts in the validation slice: below MIN_VAL_CLASS_SAMPLES.
        push_samples(&mut ts, 200, |i| i % 5 == 0 && (i < 160 || i >= 197), true);
        ts.refit("t", 150).unwrap();
        assert!(ts.last_val_pos < MIN_VAL_CLASS_SAMPLES);
        assert!(!ts.tail_auc_held && !ts.tail_auc_valid);
        assert_eq!(ts.last_tail_auc, 0.5);
        assert!(!ts.is_tail_model_calibrated(150));
    }

    #[test]
    fn hold_tail_auc_rules() {
        assert_eq!(hold_tail_auc(0.95, true, Some(0.7)), (0.7, false));
        assert_eq!(hold_tail_auc(0.95, true, None), (0.95, true));
        assert_eq!(hold_tail_auc(0.95, false, None), (0.5, false));
    }

    #[test]
    fn exp_n_audit_bucket_is_deterministic_fnv1a() {
        // FNV-1a 64 reference values.
        assert_eq!(stable_hash_fnv1a(""), 0xcbf2_9ce4_8422_2325);
        assert_eq!(stable_hash_fnv1a("a"), 0xaf63_dc4c_8601_ec8c);
        let tags: Vec<String> = (0..5000)
            .map(|i| format!("kt4_d1_f2_r11_b{:03}_R1_c{:03}", i % 76, i))
            .collect();
        let first: Vec<bool> = tags.iter().map(|t| exp_n_shadow_audit(t)).collect();
        let again: Vec<bool> = tags.iter().map(|t| exp_n_shadow_audit(t)).collect();
        assert_eq!(first, again);
        let share = first.iter().filter(|&&b| b).count() as f64 / tags.len() as f64;
        assert!((0.08..=0.12).contains(&share), "audit share {share}");
    }

    #[test]
    fn exp_n_shadow_counts_only_factor_lookahead_survivors() {
        let mut st = ExpNShadowStats::default();
        assert_eq!(
            st.record("legacy", 0.99, 300.0, true, false),
            (false, false)
        );
        assert_eq!(
            st.record("march_cu", 0.99, 300.0, true, false),
            (false, false)
        );
        assert_eq!(
            st.record("factor_lookahead", 0.99, 2.0, false, false),
            (false, false),
            "fast leaf: not a survivor"
        );
        assert_eq!(
            st.record("factor_lookahead", 0.95, 360.0, true, true),
            (true, true)
        );
        assert_eq!(
            st.record("factor_lookahead_2ply", 0.85, 40.0, false, false),
            (true, true)
        );
        assert_eq!(
            st.record("factor_lookahead", 0.20, 30.0, false, false),
            (true, false)
        );
        assert_eq!(
            (st.fl_surv, st.fl_to, st.flagged, st.flagged_to, st.audit),
            (3, 1, 2, 1, 1)
        );
        assert_eq!(st.precision(), Some(0.5));
        assert_eq!(st.auc(), Some(1.0));
        assert!(!st.go_live_ready());
        assert!(st
            .summary()
            .starts_with("expN={fl_surv:3,fl_to:1,flag:2,prec:0.50,auc:1.00,ready:no}"));

        // Go-live criterion: >= 30 survivors, >= 10 timeouts, AUC >= 0.90, precision >= 0.90.
        let mut g = ExpNShadowStats::default();
        for i in 0..40 {
            let to = i < 12;
            g.record(
                "factor_lookahead",
                if to { 0.9 } else { 0.1 },
                50.0,
                to,
                false,
            );
        }
        assert!(g.go_live_ready(), "{}", g.summary());
    }

    #[test]
    fn controller_state_without_shadow_fields_loads_and_round_trips() {
        let mut opts_ctl = AdaptiveController::new(ControllerOptions {
            mode: ControllerMode::Active,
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
        });
        // A state.json `adaptive_controller` block written before this change.
        let legacy = json!({"version": 1, "total_explore_jobs": 3, "targets": {"t": {
            "q": 2, "exploit_leaves_done": 10, "cuber_factor_lookahead": 4, "cuber_march_cu": 1}}});
        opts_ctl.load_state_json(&legacy);
        assert_eq!(opts_ctl.cuber_totals(), (4, 0, 1));
        let ts = opts_ctl.targets.get("t").unwrap();
        assert_eq!(ts.exp_n, ExpNShadowStats::default());
        // Without a 2-ply split, cuber_counts keep exactly the v1 keys.
        let tel = opts_ctl.telemetry_json();
        assert_eq!(
            tel["targets"]["t"]["cuber_counts"],
            json!({"factor_lookahead": 4, "march_cu": 1})
        );

        // New fields round-trip; a partial exp_n_shadow object fills defaults.
        opts_ctl.record_cuber("t", 2, "factor_lookahead_2ply");
        opts_ctl.targets.get_mut("t").unwrap().exp_n.record(
            "factor_lookahead",
            0.9,
            60.0,
            true,
            false,
        );
        let saved = opts_ctl.state_json();
        let mut reloaded = AdaptiveController::new(opts_ctl.opts.clone());
        reloaded.load_state_json(&saved);
        assert_eq!(reloaded.cuber_totals(), (4, 1, 1));
        assert_eq!(reloaded.targets["t"].exp_n.fl_to, 1);
        let partial: ExpNShadowStats = serde_json::from_value(json!({"fl_surv": 2})).unwrap();
        assert_eq!(
            (partial.fl_surv, partial.fl_to, partial.scores.len()),
            (2, 0, 0)
        );
        assert_eq!(
            reloaded.telemetry_json()["targets"]["t"]["cuber_counts"]["factor_lookahead_2ply"],
            1
        );
    }
}

#[test]
fn separate_pipeline_and_expected_children() {
    let mut outcome = LeafOutcome {
        status: "RECUBED".into(),
        solve_cpu_sec: 60.,
        drat_trim_sec: 5.,
        lrat_check_sec: 2.,
        zstd_sec: 1.,
        specialist_cpu_sec: 15.,
        conflicts: 2,
        recubed: true,
        fallback_triggered: true,
        n_children_spawned: 3,
    };
    assert_eq!(outcome.total_measured_cpu(), 83.);
    assert_eq!(outcome.child_cost(true, 2, 10.), 30.);
    assert_eq!(outcome.child_cost(false, 2, 10.), 20.);
    outcome.recubed = false;
    assert_eq!(outcome.child_cost(true, 2, 10.), 0.);
}

#[derive(Clone, Copy)]
struct Growth {
    samples: usize,
    ebf: f64,
    recube_rate: f64,
    level: usize,
}
impl Growth {
    fn eligible(self) -> bool {
        self.samples >= 20 && self.level >= 3 && self.ebf >= 1.0 && self.ebf.is_finite()
    }
    fn binary(self, policy: RecubeDepthPolicy, pending: usize) -> bool {
        if policy != RecubeDepthPolicy::Auto || self.level < 3 {
            return false;
        }
        // Under a large backlog, stay on binary splits so a temporary easy
        // patch cannot trigger 4-way splits from the lagging 200-leaf window.
        if pending >= 512 {
            return true;
        }
        // Otherwise stay on binary splits whenever switching back to four-way
        // splits would push the branching factor back to >= 1.0 (recube_rate >= 0.25).
        let quad_would_grow =
            self.samples >= 20 && self.recube_rate.is_finite() && 4.0 * self.recube_rate >= 1.0;
        pending >= 64 && (self.eligible() || quad_would_grow)
    }
    fn extension(self, base: f64, max: Option<f64>, calibrated: bool, p: f64) -> Option<f64> {
        let cap = max.filter(|v| v.is_finite() && *v > base)?;
        if !self.eligible() || !calibrated || !(0.55..=1.0).contains(&p) {
            return None;
        }
        let factor = if self.ebf >= 1.5 && p >= 0.80 {
            2.0
        } else {
            1.5
        };
        Some((base * factor).min(cap))
    }
}
#[test]
fn calibrated_extension_and_depth_gates() {
    let g = Growth {
        samples: 20,
        ebf: 1.5,
        recube_rate: 0.375,
        level: 3,
    };
    let ext = |g: Growth, p| g.extension(460., Some(920.), true, p);
    assert_eq!(ext(g, 0.55), Some(690.));
    assert_eq!(ext(g, 0.80), Some(920.));
    assert_eq!(ext(Growth { ebf: 1.49, ..g }, 0.80), Some(690.));
    assert_eq!(g.extension(460., Some(700.), true, 0.9), Some(700.));
    assert_eq!(g.extension(460., Some(920.), false, 0.9), None);
    assert_eq!(g.extension(460., None, true, 0.9), None);
    assert_eq!(ext(g, 0.54), None);
    assert!(g.binary(RecubeDepthPolicy::Auto, 64));
    assert!(!g.binary(RecubeDepthPolicy::Fixed(2), 64));
    assert!(!g.binary(RecubeDepthPolicy::Auto, 63));
    // Under binary splits with 45% recube rate, EBF is 0.90 (< 1.0), so
    // extensions stop, but binary splitting must stay active because 4-way
    // splits would jump EBF to 1.80.
    let binary_shrinking = Growth {
        ebf: 0.90,
        recube_rate: 0.45,
        ..g
    };
    assert_eq!(ext(binary_shrinking, 0.9), None);
    assert!(binary_shrinking.binary(RecubeDepthPolicy::Auto, 100));
    let low_rate = Growth {
        ebf: 0.40,
        recube_rate: 0.20,
        ..g
    };
    assert!(!low_rate.binary(RecubeDepthPolicy::Auto, 511));
    assert!(low_rate.binary(RecubeDepthPolicy::Auto, 512));
    assert!(!low_rate.binary(RecubeDepthPolicy::Fixed(2), 512));
    assert!(!Growth {
        level: 2,
        ..low_rate
    }
    .binary(RecubeDepthPolicy::Auto, 512));
    for v in [
        Growth { samples: 19, ..g },
        Growth { level: 2, ..g },
        Growth {
            ebf: 0.99,
            recube_rate: 0.24,
            ..g
        },
    ] {
        assert_eq!(ext(v, 0.9), None);
        assert!(!v.binary(RecubeDepthPolicy::Auto, 100));
    }
}

#[test]
fn horizon_requires_eligible_comparable_arms_and_no_specialist_override() {
    let mut ts = TargetControllerState::new(2, None);
    let anchor = ts.arms[0].clone();
    let alt = ts.arms[1].clone();
    let specialist = ts
        .arms
        .iter()
        .find(|a| a.solver == SolverKind::Cadical)
        .unwrap()
        .clone();
    let mut x = [0.; N_TOTAL_FEATURES];
    x[0] = 1.;
    let train = |ts: &mut TargetControllerState, arm: &ArmConfig, invert: bool| {
        for i in 0..200 {
            let mut features = [0.; N_TOTAL_FEATURES];
            features[0] = (i % 2) as f64;
            let fast = (i % 2 == 1) ^ invert;
            ts.horizon.observe(
                &arm.arm_id,
                format!("parent{i}"),
                features,
                if fast { 5. } else { 480. },
                true,
            );
        }
        ts.horizon.refit();
    };
    let choose =
        |ts: &TargetControllerState, arm: &ArmConfig| ts.horizon_choice(arm.clone(), 5., &x).arm_id;
    train(&mut ts, &specialist, false);
    train(&mut ts, &alt, false);
    assert_eq!(choose(&ts, &anchor), anchor.arm_id);
    train(&mut ts, &anchor, true);
    assert_eq!(choose(&ts, &anchor), alt.arm_id);
    assert_eq!(choose(&ts, &specialist), specialist.arm_id);
    ts.arm_stats.get_mut(&alt.arm_id).unwrap().demoted = true;
    assert_eq!(choose(&ts, &anchor), anchor.arm_id);
    assert_eq!(
        ts.horizon_choice(anchor.clone(), 5., &[0.; N_TOTAL_FEATURES])
            .arm_id,
        anchor.arm_id
    );
}

#[test]
fn calibrated_horizon_recommendations_reach_shadow_logs_only() {
    use crate::tests::{default_test_ctrl_opts, make_dummy_branch};
    let mut opts = default_test_ctrl_opts(ControllerMode::Shadow);
    let path = std::env::temp_dir().join(format!("frontier-shadow-{}.jsonl", std::process::id()));
    opts.events_log_path = Some(path.clone());
    let mut ctl = AdaptiveController::new(opts);
    ctl.horizon_ml = true;
    let branch = make_dummy_branch();
    let spec: LeafSpec = serde_json::from_value(json!({
        "target_id":"test_f2","branch_id":0,"branch_tag":"test_f2_b000_R4_c001",
        "rec_level":4, "cube_lits":[1]
    }))
    .unwrap();
    let ts = ctl.ensure_target("test_f2", 2);
    let incumbent = ts.arms[0].arm_id.clone();
    let alternative = ts.arms[1].arm_id.clone();
    for i in 0..200 {
        let mut x = [0.; N_TOTAL_FEATURES];
        x[2] = if i % 2 == 1 { 4. } else { 1. };
        for arm in [&incumbent, &alternative] {
            let fast = (i % 2 == 1) == (arm == &alternative);
            ts.horizon.observe(
                arm,
                format!("parent{i}"),
                x,
                if fast { 5. } else { 500. },
                true,
            );
        }
    }
    ts.horizon.refit();
    let decide = |c: &mut AdaptiveController| {
        c.decide("test_f2", 2, &spec, &branch, &branch.bcp0, 200, "auto")
            .0
            .arm_id
    };
    assert_eq!(decide(&mut ctl), incumbent);
    let log = std::fs::read_to_string(&path).unwrap();
    std::fs::remove_file(path).unwrap();
    let row: Value = serde_json::from_str(log.lines().last().unwrap()).unwrap();
    assert_eq!(row["actual_arm"], incumbent);
    assert_eq!(row["shadow_arm"], alternative);
    ctl.opts.mode = ControllerMode::Active;
    assert_eq!(decide(&mut ctl), alternative);
    ctl.horizon_ml = false;
    assert_eq!(decide(&mut ctl), incumbent);
}

#[test]
fn f2_portfolio_includes_nodus_xor_and_thresholds_and_symmetric_handoff() {
    let f2_arms = portfolio_for_field(2, None);
    assert!(
        f2_arms.iter().any(|a| a.arm_id == "nodus_xor"),
        "expected nodus_xor in default F2 portfolio"
    );
    assert_eq!(F2_CADICAL_MAX_PRED_CPU, 25.0);

    // Symmetric handoff reward: when Kissat takes longer than CaDiCaL's cap, CaDiCaL gets a
    // positive paired reward update (not skipped); benign stops do not update reward.
    let mut ctl = AdaptiveController::new(ControllerOptions {
        mode: ControllerMode::Active,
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
    });
    let spec: LeafSpec = serde_json::from_value(json!({
        "target_id":"ho_f2","branch_id":0,"branch_tag":"ho_f2_b000_R2_c001",
        "rec_level":2, "cube_lits":[1]
    }))
    .unwrap();
    ctl.record_specialist_handoff(
        "ho_f2",
        2,
        &spec,
        "cadical_unsat",
        "kissat_unsat_smallproof",
        10.0,
        20.0,
        20.0,
        120.0,
        "TIMEOUT",
    );
    let st = &ctl.targets["ho_f2"].arm_stats["cadical_unsat"];
    assert_eq!(st.paired_total, 1);
    assert_eq!(st.paired_wins, 1);
    assert!(st.disc_sum_r > 0.0);

    ctl.record_specialist_handoff(
        "ho_f2",
        2,
        &spec,
        "cadical_unsat",
        "kissat_unsat_smallproof",
        10.0,
        20.0,
        20.0,
        120.0,
        "BUDGET_STOP",
    );
    assert_eq!(
        ctl.targets["ho_f2"].arm_stats["cadical_unsat"].paired_total,
        1
    );

    // Cross-solver horizon comparison works across non-CaDiCaL solvers on F2 (Kissat <-> Nodus).
    let mut ts = TargetControllerState::new(2, None);
    let anchor = ts.arms[0].clone();
    let nodus = ts
        .arms
        .iter()
        .find(|a| a.arm_id == "nodus_xor")
        .unwrap()
        .clone();
    let mut x = [0.; N_TOTAL_FEATURES];
    x[0] = 1.;
    for i in 0..200 {
        let mut features = [0.; N_TOTAL_FEATURES];
        features[0] = (i % 2) as f64;
        let fast = i % 2 == 1;
        ts.horizon.observe(
            &anchor.arm_id,
            format!("p{i}"),
            features,
            if fast { 480. } else { 5. },
            true,
        );
        ts.horizon.observe(
            &nodus.arm_id,
            format!("p{i}"),
            features,
            if fast { 5. } else { 480. },
            true,
        );
    }
    ts.horizon.refit();
    assert_eq!(ts.horizon_choice(anchor, 5., &x).arm_id, nodus.arm_id);
}

#[test]
fn f2_warm_start_maps_legacy_kissat_to_smallproof_anchor() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap();
    let tmp = std::env::temp_dir().join(format!("warm_f2_anchor_{}", std::process::id()));
    let _ = fs::create_dir_all(&tmp);
    let ver_path = tmp.join("verified_ss2_f2_r6.jsonl");
    let rec = json!({
        "branch_tag": "ss2_f2_r6_b000_R1_c000",
        "branch_id": 0,
        "is_refutation": false,
        "rec_level": 1,
        "solver": "kissat-4.0.4-unsat",
        "drat_trim_sec": 0.1,
        "conflicts": 10,
        "cpu_sec": 1.2,
        "wall_sec": 1.2,
        "raw_lrat_bytes": 100,
        "raw_lrat_sha256": "a".repeat(64),
        "lrat_zst_bytes": 50,
        "lrat_zst_sha256": "b".repeat(64),
        "lrat_zst_path": "p",
        "lrat_verified": true,
        "ts": "2026-12-01T00:00:00Z"
    });
    fs::write(&ver_path, format!("{}\n", rec)).unwrap();
    let cache = BaseCnfCache::new(root.to_path_buf(), tmp.join("specs"), tmp.join("base"));
    let mut ctl = AdaptiveController::new(ControllerOptions {
        mode: ControllerMode::Active,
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
    });
    let mut tqs = HashMap::new();
    tqs.insert("ss2_f2_r6".to_string(), 2);
    let loaded = ctl
        .warm_start_from_path(&ver_path, &["ss2_f2_r6".to_string()], &tqs, &cache)
        .unwrap();
    assert_eq!(loaded, 1);
    assert_eq!(
        ctl.targets["ss2_f2_r6"].train_buf[0].arm_id,
        "kissat_unsat_smallproof"
    );
    let _ = fs::remove_dir_all(&tmp);
}
