use crate::cnf::{BaseBranchData, Bcp0Engine, Bcp0Stats};
use std::collections::HashMap;

pub const N_GROUP_A: usize = 20;
pub const N_GROUP_B: usize = 17;
pub const N_GROUP_C: usize = 8;
pub const N_TOTAL_FEATURES: usize = N_GROUP_A + N_GROUP_B + N_GROUP_C;

pub const FEATURE_NAMES: [&str; N_TOTAL_FEATURES] = [
    // Group A: Tree/Metadata + Strictly Causal History (20)
    "q",
    "branch_id",
    "rec_level",
    "cube_len",
    "child_idx_norm",
    "parent_recubed",
    "parent_lrat_cap",
    "parent_n_cubes",
    "parent_cpu_log",
    "parent_conflicts_log",
    "sib_n_done",
    "sib_mean_log_cpu",
    "sib_max_log_cpu",
    "sib_recube_rate",
    "blvl_n_done",
    "blvl_mean_log_cpu",
    "blvl_recube_rate",
    "branch_ema_log_cpu",
    "branch_ema_recube_rate",
    "global_ema_log_cpu",
    // Group B: Algebraic Cube Structure (17)
    "frac_factor",
    "frac_A",
    "frac_B",
    "frac_C",
    "frac_P",
    "frac_aux",
    "n_factor",
    "n_aux",
    "frac_forced_zero_factor",
    "frac_neg_all",
    "n_cols_touched",
    "frac_cols_touched",
    "min_col_norm",
    "max_col_norm",
    "last_len",
    "last_frac_neg",
    "last_frac_factor",
    // Group C: Native Rust BCP-0 Probe (8)
    "bcp0_conflict",
    "bcp0_propagated",
    "bcp0_prop_ratio",
    "bcp0_vars_left",
    "bcp0_clauses_left",
    "bcp0_bin_clause_ratio",
    "bcp0_tern_clause_ratio",
    "bcp0_clause_var_ratio",
];

#[derive(Debug, Clone, Default)]
pub struct ParentContext {
    pub parent_tag: String,
    pub parent_recubed: bool,
    pub parent_lrat_cap: bool,
    pub parent_n_cubes: usize,
    pub parent_cpu_sec: f64,
    pub parent_conflicts: u64,
    pub last_step_lits: Vec<i32>,
}

#[derive(Debug, Clone, Default)]
struct GroupAgg {
    cnt: usize,
    sum_log_cpu: f64,
    max_log_cpu: f64,
    sum_recubed: f64,
}

#[derive(Debug, Clone)]
pub struct CausalHistoryTracker {
    sib: HashMap<String, GroupAgg>,
    blvl: HashMap<(usize, usize), GroupAgg>,
    branch_ema_y: HashMap<usize, f64>,
    branch_ema_r: HashMap<usize, f64>,
    pub global_ema_y: f64,
    pub global_ema_r: f64,
    pub total_observed: usize,
}

impl Default for CausalHistoryTracker {
    fn default() -> Self {
        Self {
            sib: HashMap::new(),
            blvl: HashMap::new(),
            branch_ema_y: HashMap::new(),
            branch_ema_r: HashMap::new(),
            global_ema_y: 2.0,
            global_ema_r: 0.10,
            total_observed: 0,
        }
    }
}

impl CausalHistoryTracker {
    pub fn record_completion(
        &mut self,
        parent_tag: &str,
        branch_id: usize,
        rec_level: usize,
        cpu_sec: f64,
        recubed: bool,
    ) {
        let ly = (1.0 + cpu_sec.max(0.0)).ln();
        let rec = if recubed { 1.0 } else { 0.0 };
        if !parent_tag.is_empty() {
            let e = self.sib.entry(parent_tag.to_string()).or_default();
            e.cnt += 1;
            e.sum_log_cpu += ly;
            if ly > e.max_log_cpu {
                e.max_log_cpu = ly;
            }
            e.sum_recubed += rec;
        }
        {
            let e = self.blvl.entry((branch_id, rec_level)).or_default();
            e.cnt += 1;
            e.sum_log_cpu += ly;
            if ly > e.max_log_cpu {
                e.max_log_cpu = ly;
            }
            e.sum_recubed += rec;
        }
        self.branch_ema_y
            .entry(branch_id)
            .and_modify(|v| *v = 0.95 * *v + 0.05 * ly)
            .or_insert(ly);
        self.branch_ema_r
            .entry(branch_id)
            .and_modify(|v| *v = 0.95 * *v + 0.05 * rec)
            .or_insert(rec);
        self.global_ema_y = 0.98 * self.global_ema_y + 0.02 * ly;
        self.global_ema_r = 0.98 * self.global_ema_r + 0.02 * rec;
        self.total_observed += 1;
    }

    pub fn extract_features(
        &self,
        branch_data: &BaseBranchData,
        active_bcp0: &Bcp0Engine,
        branch_id: usize,
        branch_tag: &str,
        rec_level: usize,
        cube_lits: &[i32],
        parent: &ParentContext,
        include_bcp0: bool,
    ) -> ([f64; N_TOTAL_FEATURES], Option<Bcp0Stats>) {
        let mut f = [0.0f64; N_TOTAL_FEATURES];

        let p_ncubes = if parent.parent_n_cubes > 0 {
            parent.parent_n_cubes as f64
        } else {
            16.0
        };
        let cidx_norm = parse_child_idx(branch_tag)
            .map(|c| (c as f64) / (p_ncubes - 1.0).max(1.0))
            .unwrap_or(0.5);

        let b_ema_y = *self
            .branch_ema_y
            .get(&branch_id)
            .unwrap_or(&self.global_ema_y);
        let b_ema_r = *self
            .branch_ema_r
            .get(&branch_id)
            .unwrap_or(&self.global_ema_r);

        let (sib_n, sib_mean, sib_max, sib_rr) = if let Some(s) = self.sib.get(&parent.parent_tag) {
            if s.cnt > 0 {
                (
                    s.cnt as f64,
                    s.sum_log_cpu / s.cnt as f64,
                    s.max_log_cpu,
                    s.sum_recubed / s.cnt as f64,
                )
            } else {
                (0.0, b_ema_y, b_ema_y, b_ema_r)
            }
        } else {
            (0.0, b_ema_y, b_ema_y, b_ema_r)
        };

        let (blvl_n, blvl_mean, blvl_rr) = if let Some(b) = self.blvl.get(&(branch_id, rec_level)) {
            if b.cnt > 0 {
                (
                    b.cnt as f64,
                    b.sum_log_cpu / b.cnt as f64,
                    b.sum_recubed / b.cnt as f64,
                )
            } else {
                (0.0, b_ema_y, b_ema_r)
            }
        } else {
            (0.0, b_ema_y, b_ema_r)
        };

        // Group A (0..20)
        f[0] = branch_data.meta.q as f64;
        f[1] = branch_id as f64;
        f[2] = rec_level as f64;
        f[3] = cube_lits.len() as f64;
        f[4] = cidx_norm;
        f[5] = if parent.parent_recubed { 1.0 } else { 0.0 };
        f[6] = if parent.parent_lrat_cap { 1.0 } else { 0.0 };
        f[7] = p_ncubes;
        f[8] = (1.0 + parent.parent_cpu_sec.max(0.0)).ln();
        f[9] = (1.0 + parent.parent_conflicts as f64).ln();
        f[10] = sib_n;
        f[11] = sib_mean;
        f[12] = sib_max;
        f[13] = sib_rr;
        f[14] = blvl_n;
        f[15] = blvl_mean;
        f[16] = blvl_rr;
        f[17] = b_ema_y;
        f[18] = b_ema_r;
        f[19] = self.global_ema_y;

        // Group B: Algebraic cube structure (20..37)
        let n = cube_lits.len();
        if n > 0 {
            let mut n_a = 0usize;
            let mut n_b = 0usize;
            let mut n_c = 0usize;
            let mut n_p = 0usize;
            let mut n_aux = 0usize;
            let mut n_neg_all = 0usize;
            let mut n_fac_zero = 0usize;
            let mut n_fac_nz_vars = 0usize;
            let mut col_mask: u64 = 0;
            let mut min_col = u16::MAX;
            let mut max_col = 0u16;

            for &lit in cube_lits {
                if lit < 0 {
                    n_neg_all += 1;
                }
                let v = lit.unsigned_abs() as usize;
                let vi = if v < branch_data.var_info.len() {
                    branch_data.var_info[v]
                } else {
                    Default::default()
                };
                match vi.kind {
                    1 => n_a += 1,
                    2 => n_b += 1,
                    3 => n_c += 1,
                    4 => n_p += 1,
                    _ => n_aux += 1,
                }
                if vi.kind >= 1 && vi.kind <= 3 {
                    if vi.col < 64 {
                        col_mask |= 1u64 << vi.col;
                    }
                    if vi.col < min_col {
                        min_col = vi.col;
                    }
                    if vi.col > max_col {
                        max_col = vi.col;
                    }
                    if vi.is_nz {
                        n_fac_nz_vars += 1;
                        if lit < 0 {
                            n_fac_zero += 1;
                        }
                    }
                }
            }

            let n_fac = n_a + n_b + n_c;
            let inv_n = 1.0 / (n as f64);
            let n_cols = col_mask.count_ones() as f64;
            let rank = branch_data.meta.core_rank.max(1) as f64;
            let rank_m1 = (branch_data.meta.core_rank.saturating_sub(1)).max(1) as f64;

            let n_ls = parent.last_step_lits.len();
            let mut ls_neg = 0usize;
            let mut ls_fac = 0usize;
            for &lit in &parent.last_step_lits {
                if lit < 0 {
                    ls_neg += 1;
                }
                let v = lit.unsigned_abs() as usize;
                if v < branch_data.var_info.len() {
                    let k = branch_data.var_info[v].kind;
                    if k >= 1 && k <= 3 {
                        ls_fac += 1;
                    }
                }
            }

            f[20] = n_fac as f64 * inv_n;
            f[21] = n_a as f64 * inv_n;
            f[22] = n_b as f64 * inv_n;
            f[23] = n_c as f64 * inv_n;
            f[24] = n_p as f64 * inv_n;
            f[25] = (n_p + n_aux) as f64 * inv_n;
            f[26] = n_fac as f64;
            f[27] = (n_p + n_aux) as f64;
            f[28] = if n_fac_nz_vars > 0 {
                n_fac_zero as f64 / n_fac_nz_vars as f64
            } else {
                0.0
            };
            f[29] = n_neg_all as f64 * inv_n;
            f[30] = n_cols;
            f[31] = n_cols / rank;
            f[32] = if min_col < u16::MAX {
                min_col as f64 / rank_m1
            } else {
                1.0
            };
            f[33] = if min_col < u16::MAX {
                max_col as f64 / rank_m1
            } else {
                0.0
            };
            f[34] = n_ls as f64;
            f[35] = if n_ls > 0 {
                ls_neg as f64 / n_ls as f64
            } else {
                0.0
            };
            f[36] = if n_ls > 0 {
                ls_fac as f64 / n_ls as f64
            } else {
                0.0
            };
        } else {
            f[32] = 1.0;
        }

        // Group C: Native Rust BCP-0 Probe (37..45)
        let bcp_opt = if include_bcp0 {
            let bp = active_bcp0.probe(cube_lits);
            f[37] = bp.conflict;
            f[38] = bp.propagated_count;
            f[39] = bp.prop_ratio;
            f[40] = bp.vars_left;
            f[41] = bp.clauses_left;
            f[42] = bp.bin_clause_ratio;
            f[43] = bp.tern_clause_ratio;
            f[44] = bp.clause_var_ratio;
            Some(bp)
        } else {
            None
        };

        (f, bcp_opt)
    }
}

pub fn parse_child_idx(tag: &str) -> Option<usize> {
    let idx = tag.rfind("_c")?;
    tag[idx + 2..].parse::<usize>().ok()
}

pub fn infer_parent_tag(tag: &str) -> String {
    if let Some(pos) = tag.rfind("_R") {
        if tag[pos..].contains("_c") {
            return tag[..pos].to_string();
        }
    }
    if let Some(pos) = tag.rfind("_L") {
        if tag[pos..].contains("_c") {
            return tag[..pos].to_string();
        }
    }
    String::new()
}
