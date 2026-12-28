use crate::contraction::build_contraction_clauses;
use crate::encoder::{build_branch_meta, build_encoded_branch};
use crate::stabilizer::{TargetAutGroup, STAB_H_V2_TAG};
use crate::tensor::{build_target_context_fresh, load_or_build_target_context, TargetContext};
use crate::types::{atomic_write_json, BaseBranchMeta, LeafSpec};
use rayon::prelude::*;
use sha2::{Digest, Sha256};
use std::collections::{HashMap, VecDeque};
use std::fs::{self, OpenOptions};
use std::io::{BufWriter, Write};
use std::path::{Path, PathBuf};
use std::sync::{Arc, RwLock};

#[derive(Debug, Clone, Copy, Default)]
pub struct VarInfo {
    /// 0 = Aux, 1 = A, 2 = B, 3 = C, 4 = P
    pub kind: u8,
    pub col: u16,
    pub is_nz: bool,
}

#[derive(Debug, Clone, Copy, Default)]
pub struct Bcp0Stats {
    pub conflict: f64,
    pub propagated_count: f64,
    pub prop_ratio: f64,
    pub vars_left: f64,
    pub clauses_left: f64,
    pub bin_clause_ratio: f64,
    pub tern_clause_ratio: f64,
    pub clause_var_ratio: f64,
}

/// Flat CSR-based Level-0 Unit Propagation (BCP-0) engine over a pre-simplified base CNF.
/// Probing a leaf touches ONLY clauses hit by `cube_lits` and their unit cascade,
/// typically completing in 20–80 microseconds (< 0.1 ms).
pub struct Bcp0Engine {
    pub n_vars: usize,
    pub base_n_vars: usize,
    pub base_conflict: bool,
    pub base_assign: Vec<u8>, // 0 = unassigned, 1 = true, 2 = false
    #[cfg_attr(not(test), allow(dead_code))]
    pub base_unassigned_vars: usize,
    pub base_unassigned_base_vars: usize,
    pub n_base_clauses: usize,
    pub base_bin_count: i32,
    pub base_tern_count: i32,
    /// Flat clause literal arena
    pub clause_lits: Vec<i32>,
    pub clause_offsets: Vec<u32>,
    pub base_lens: Vec<u16>,
    /// CSR occurrence lists indexed by lit_idx(lit) in 0..2*(n_vars+1)
    /// `pos_occ[lit_idx(lit)]` = clauses containing `+lit`
    /// `neg_occ[lit_idx(lit)]` = clauses containing `-lit`
    pub pos_offsets: Vec<u32>,
    pub pos_clauses: Vec<u32>,
    pub neg_offsets: Vec<u32>,
    pub neg_clauses: Vec<u32>,
}

#[inline(always)]
fn lit_to_idx(lit: i32, n_vars: usize) -> usize {
    if lit > 0 {
        lit as usize
    } else {
        (n_vars + 1) + (-lit) as usize
    }
}

impl Bcp0Engine {
    pub fn try_from_dimacs_body(n_vars: usize, body: &[u8]) -> Result<Self, String> {
        let raw_clauses = Self::parse_dimacs_body(body)?;
        Self::try_from_raw_clauses(n_vars, n_vars, raw_clauses)
    }

    #[allow(dead_code)]
    pub fn from_dimacs_body(n_vars: usize, body: &[u8]) -> Self {
        Self::try_from_dimacs_body(n_vars, body).expect("Invalid DIMACS body for Bcp0Engine")
    }

    /// Build a `Bcp0Engine` combining a base DIMACS body with extra clauses (e.g.
    /// `SymbolicContraction` clauses). Variables above `base_n_vars` are accommodated
    /// automatically while keeping `base_n_vars` for scoring and feature scaling.
    pub fn try_from_base_and_extra(
        base_n_vars: usize,
        body: &[u8],
        extra_clauses: &[Vec<i32>],
    ) -> Result<Self, String> {
        let mut raw_clauses = Self::parse_dimacs_body(body)?;
        let mut eff_n_vars = base_n_vars;
        raw_clauses.reserve(extra_clauses.len());
        for cl in extra_clauses {
            for &lit in cl {
                if lit == 0 || lit == i32::MIN {
                    return Err(format!("Invalid extra clause literal {lit}"));
                }
                eff_n_vars = eff_n_vars.max(lit.unsigned_abs() as usize);
            }
            raw_clauses.push(cl.clone());
        }
        Self::try_from_raw_clauses(eff_n_vars, base_n_vars, raw_clauses)
    }

    pub fn from_base_and_extra(
        base_n_vars: usize,
        body: &[u8],
        extra_clauses: &[Vec<i32>],
    ) -> Self {
        Self::try_from_base_and_extra(base_n_vars, body, extra_clauses)
            .expect("Invalid DIMACS/extra clauses for Bcp0Engine")
    }

    fn parse_dimacs_body(body: &[u8]) -> Result<Vec<Vec<i32>>, String> {
        let mut raw_clauses: Vec<Vec<i32>> = Vec::with_capacity(20_000);
        let mut cur: Vec<i32> = Vec::with_capacity(8);

        // Strict ASCII integer parser over DIMACS body (audit §1.5 / H6):
        // - Accepts only ASCII whitespace (rejects arbitrary control characters < 0x20).
        // - Preserves explicit empty clauses (`0`).
        // - Rejects unterminated trailing non-empty clauses.
        let mut i = 0;
        let len = body.len();
        while i < len {
            let b = body[i];
            if b.is_ascii_whitespace() {
                i += 1;
                continue;
            }
            let neg = b == b'-';
            if neg {
                i += 1;
            }
            let start_digits = i;
            let mut val: u64 = 0;
            while i < len {
                let d = body[i];
                if d.is_ascii_digit() {
                    val = val
                        .checked_mul(10)
                        .and_then(|v| v.checked_add((d - b'0') as u64))
                        .ok_or_else(|| "DIMACS literal integer overflow".to_string())?;
                    i += 1;
                } else {
                    break;
                }
            }
            if i == start_digits || (i < len && !body[i].is_ascii_whitespace()) {
                return Err("Malformed DIMACS token in Bcp0Engine::parse_dimacs_body".into());
            }
            if val == 0 {
                if neg {
                    return Err("Malformed '-0' token in DIMACS body".into());
                }
                // Push even if `cur` is empty: explicit `0` encodes an empty (UNSAT) clause!
                raw_clauses.push(std::mem::take(&mut cur));
            } else {
                let lit_i32 =
                    i32::try_from(val).map_err(|_| "DIMACS literal exceeds i32::MAX".to_string())?;
                cur.push(if neg { -lit_i32 } else { lit_i32 });
            }
        }
        if !cur.is_empty() {
            return Err("Unterminated DIMACS clause missing trailing 0".into());
        }
        Ok(raw_clauses)
    }

    fn try_from_raw_clauses(
        n_vars: usize,
        base_n_vars: usize,
        raw_clauses: Vec<Vec<i32>>,
    ) -> Result<Self, String> {
        if n_vars > i32::MAX as usize {
            return Err(format!("n_vars ({n_vars}) exceeds i32::MAX"));
        }
        let base_n_vars = base_n_vars.min(n_vars);
        // Level-0 base simplification once, deduplicating literals per clause (H6)
        // so repeated literals cannot weaken unit detection.
        let mut base_assign = vec![0u8; n_vars + 1];
        let mut units: VecDeque<i32> = VecDeque::new();
        let mut base_conflict = false;
        let mut cleaned_clauses: Vec<Vec<i32>> = Vec::with_capacity(raw_clauses.len());
        for cl in raw_clauses {
            if cl.len() >= u16::MAX as usize {
                return Err(format!(
                    "Clause length {} exceeds u16::MAX - 1 (65534)",
                    cl.len()
                ));
            }
            if cl.is_empty() {
                base_conflict = true;
                continue;
            }
            let mut dedup: Vec<i32> = Vec::with_capacity(cl.len());
            let mut tautology = false;
            for lit in cl {
                if lit == 0 || lit == i32::MIN {
                    return Err(format!("Invalid DIMACS literal {lit}"));
                }
                let v = lit.unsigned_abs() as usize;
                if v == 0 || v > n_vars {
                    return Err(format!("Invalid DIMACS literal {lit} outside 1..={n_vars}"));
                }
                if tautology {
                    continue;
                }
                if dedup.contains(&-lit) {
                    tautology = true;
                    continue;
                }
                if !dedup.contains(&lit) {
                    dedup.push(lit);
                }
            }
            if tautology {
                continue;
            }
            if dedup.len() == 1 {
                units.push_back(dedup[0]);
            }
            cleaned_clauses.push(dedup);
        }
        let mut cur_clauses = if base_conflict {
            Vec::new()
        } else {
            cleaned_clauses
        };

        while !units.is_empty() && !base_conflict {
            while let Some(lit) = units.pop_front() {
                let v = lit.unsigned_abs() as usize;
                if v == 0 || v > n_vars {
                    return Err(format!("Invalid unit literal {lit} outside 1..={n_vars}"));
                }
                let val = if lit > 0 { 1u8 } else { 2u8 };
                let prev = base_assign[v];
                if prev == 0 {
                    base_assign[v] = val;
                } else if prev != val {
                    base_conflict = true;
                    break;
                }
            }
            if base_conflict {
                break;
            }
            let mut nxt: Vec<Vec<i32>> = Vec::with_capacity(cur_clauses.len());
            for cl in cur_clauses {
                let mut sat = false;
                let mut rem = Vec::with_capacity(cl.len());
                for lit in cl {
                    let v = lit.unsigned_abs() as usize;
                    let cur_v = base_assign[v];
                    if cur_v == 0 {
                        rem.push(lit);
                    } else if (cur_v == 1 && lit > 0) || (cur_v == 2 && lit < 0) {
                        sat = true;
                        break;
                    }
                }
                if sat {
                    continue;
                }
                if rem.is_empty() {
                    base_conflict = true;
                    break;
                }
                if rem.len() == 1 {
                    units.push_back(rem[0]);
                } else {
                    nxt.push(rem);
                }
            }
            cur_clauses = nxt;
        }

        let base_unassigned_vars = base_assign[1..].iter().filter(|&&v| v == 0).count();
        let base_unassigned_base_vars = base_assign[1..=base_n_vars]
            .iter()
            .filter(|&&v| v == 0)
            .count();
        let n_base_clauses = cur_clauses.len();
        let _ = u32::try_from(n_base_clauses)
            .map_err(|_| "n_base_clauses exceeds u32::MAX".to_string())?;
        let mut clause_lits = Vec::with_capacity(n_base_clauses * 3);
        let mut clause_offsets = Vec::with_capacity(n_base_clauses + 1);
        let mut base_lens = Vec::with_capacity(n_base_clauses);
        let mut base_bin_count = 0i32;
        let mut base_tern_count = 0i32;

        let n_lit_slots = n_vars
            .checked_add(1)
            .and_then(|v| v.checked_mul(2))
            .ok_or_else(|| "Literal slot count overflow".to_string())?;
        let mut pos_deg = vec![0u32; n_lit_slots];
        let mut neg_deg = vec![0u32; n_lit_slots];

        for cl in &cur_clauses {
            if cl.len() >= u16::MAX as usize {
                return Err(format!(
                    "Simplified clause length {} exceeds u16::MAX - 1",
                    cl.len()
                ));
            }
            let off = u32::try_from(clause_lits.len())
                .map_err(|_| "clause_lits arena exceeds u32::MAX".to_string())?;
            clause_offsets.push(off);
            let clen = cl.len() as u16;
            base_lens.push(clen);
            if clen == 2 {
                base_bin_count += 1;
            } else if clen == 3 {
                base_tern_count += 1;
            }
            for &lit in cl {
                clause_lits.push(lit);
                let pi = lit_to_idx(lit, n_vars);
                let ni = lit_to_idx(-lit, n_vars);
                pos_deg[pi] = pos_deg[pi]
                    .checked_add(1)
                    .ok_or_else(|| "pos_deg overflow".to_string())?;
                neg_deg[ni] = neg_deg[ni]
                    .checked_add(1)
                    .ok_or_else(|| "neg_deg overflow".to_string())?;
            }
        }
        clause_offsets.push(
            u32::try_from(clause_lits.len())
                .map_err(|_| "clause_lits arena exceeds u32::MAX".to_string())?,
        );

        let mut pos_offsets = vec![0u32; n_lit_slots + 1];
        let mut neg_offsets = vec![0u32; n_lit_slots + 1];
        for idx in 0..n_lit_slots {
            pos_offsets[idx + 1] = pos_offsets[idx]
                .checked_add(pos_deg[idx])
                .ok_or_else(|| "pos_offsets overflow".to_string())?;
            neg_offsets[idx + 1] = neg_offsets[idx]
                .checked_add(neg_deg[idx])
                .ok_or_else(|| "neg_offsets overflow".to_string())?;
        }
        let mut pos_clauses = vec![0u32; pos_offsets[n_lit_slots] as usize];
        let mut neg_clauses = vec![0u32; neg_offsets[n_lit_slots] as usize];
        let mut pos_cur = pos_offsets[..n_lit_slots].to_vec();
        let mut neg_cur = neg_offsets[..n_lit_slots].to_vec();

        for (ci, cl) in cur_clauses.iter().enumerate() {
            let ci_u32 = u32::try_from(ci)
                .map_err(|_| "clause index exceeds u32::MAX".to_string())?;
            for &lit in cl {
                let pi = lit_to_idx(lit, n_vars);
                pos_clauses[pos_cur[pi] as usize] = ci_u32;
                pos_cur[pi] += 1;
                let ni = lit_to_idx(-lit, n_vars);
                neg_clauses[neg_cur[ni] as usize] = ci_u32;
                neg_cur[ni] += 1;
            }
        }

        Ok(Self {
            n_vars,
            base_n_vars,
            base_conflict,
            base_assign,
            base_unassigned_vars,
            base_unassigned_base_vars,
            n_base_clauses,
            base_bin_count,
            base_tern_count,
            clause_lits,
            clause_offsets,
            base_lens,
            pos_offsets,
            pos_clauses,
            neg_offsets,
            neg_clauses,
        })
    }

    pub fn try_probe(&self, cube_lits: &[i32]) -> Result<Bcp0Stats, String> {
        for &lit in cube_lits {
            if lit == 0 || lit == i32::MIN || lit.unsigned_abs() as usize > self.n_vars {
                return Err(format!(
                    "Invalid assumption literal {lit} outside 1..={}",
                    self.n_vars
                ));
            }
        }
        Ok(self.probe_validated(cube_lits))
    }

    pub fn probe(&self, cube_lits: &[i32]) -> Bcp0Stats {
        self.try_probe(cube_lits)
            .expect("Invalid assumption literal passed to Bcp0Engine::probe")
    }

    fn probe_validated(&self, cube_lits: &[i32]) -> Bcp0Stats {
        if self.base_conflict {
            return Bcp0Stats {
                conflict: 1.0,
                propagated_count: 0.0,
                prop_ratio: 1.0,
                vars_left: 0.0,
                clauses_left: 0.0,
                bin_clause_ratio: 0.0,
                tern_clause_ratio: 0.0,
                clause_var_ratio: 0.0,
            };
        }

        // Direct flat arrays: ~4.5 KB for assign + ~40 KB for rem_len — fits entirely in L1/L2 cache!
        let mut assign = self.base_assign.clone();
        let mut rem_len = self.base_lens.clone();
        let mut queue: Vec<i32> = Vec::with_capacity(128);
        let mut q_head = 0usize;
        let mut conflict = false;
        let mut base_prop_count = 0usize;
        let mut sat_count = 0usize;
        let mut bin_delta = 0i32;
        let mut tern_delta = 0i32;

        for &lit in cube_lits {
            let v = lit.unsigned_abs() as usize;
            if v == 0 || v > self.n_vars {
                continue;
            }
            let val = if lit > 0 { 1u8 } else { 2u8 };
            let cur = assign[v];
            if cur == 0 {
                assign[v] = val;
                if v <= self.base_n_vars {
                    base_prop_count += 1;
                }
                queue.push(lit);
            } else if cur != val {
                conflict = true;
                break;
            }
        }

        while q_head < queue.len() && !conflict {
            let lit = queue[q_head];
            q_head += 1;
            let idx = lit_to_idx(lit, self.n_vars);

            // Mark clauses containing +lit as satisfied (rem_len[ci] = u16::MAX)
            let p_start = self.pos_offsets[idx] as usize;
            let p_end = self.pos_offsets[idx + 1] as usize;
            for &ci_u32 in &self.pos_clauses[p_start..p_end] {
                let ci = ci_u32 as usize;
                let old = rem_len[ci];
                if old != u16::MAX {
                    if old == 2 {
                        bin_delta -= 1;
                    } else if old == 3 {
                        tern_delta -= 1;
                    }
                    rem_len[ci] = u16::MAX;
                    sat_count += 1;
                }
            }

            // Decrement remaining length on clauses containing -lit
            let n_start = self.neg_offsets[idx] as usize;
            let n_end = self.neg_offsets[idx + 1] as usize;
            for &ci_u32 in &self.neg_clauses[n_start..n_end] {
                let ci = ci_u32 as usize;
                let old = rem_len[ci];
                if old == u16::MAX {
                    continue;
                }
                let new_ln = old.saturating_sub(1);
                if old == 3 {
                    tern_delta -= 1;
                    bin_delta += 1;
                } else if old == 2 {
                    bin_delta -= 1;
                } else if new_ln == 3 {
                    tern_delta += 1;
                }
                rem_len[ci] = new_ln;

                if new_ln == 1 {
                    let c_start = self.clause_offsets[ci] as usize;
                    let c_end = self.clause_offsets[ci + 1] as usize;
                    let mut unit_lit = 0i32;
                    let mut already_sat = false;
                    for &cl_lit in &self.clause_lits[c_start..c_end] {
                        let cv = cl_lit.unsigned_abs() as usize;
                        let av = assign[cv];
                        if av == 0 {
                            unit_lit = cl_lit;
                            break;
                        } else if (av == 1 && cl_lit > 0) || (av == 2 && cl_lit < 0) {
                            already_sat = true;
                            break;
                        }
                    }
                    if already_sat {
                        rem_len[ci] = u16::MAX;
                        sat_count += 1;
                        continue;
                    }
                    if unit_lit == 0 {
                        conflict = true;
                        break;
                    }
                    let uv = unit_lit.unsigned_abs() as usize;
                    assign[uv] = if unit_lit > 0 { 1u8 } else { 2u8 };
                    if uv <= self.base_n_vars {
                        base_prop_count += 1;
                    }
                    queue.push(unit_lit);
                } else if new_ln == 0 {
                    conflict = true;
                    break;
                }
            }
        }

        let vars_left = self.base_unassigned_base_vars.saturating_sub(base_prop_count) as f64;
        let clauses_left = self.n_base_clauses.saturating_sub(sat_count) as f64;
        let bin_left = (self.base_bin_count + bin_delta).max(0) as f64;
        let tern_left = (self.base_tern_count + tern_delta).max(0) as f64;
        let cl_denom = clauses_left.max(1.0);
        let var_denom = vars_left.max(1.0);

        Bcp0Stats {
            conflict: if conflict { 1.0 } else { 0.0 },
            propagated_count: base_prop_count as f64,
            prop_ratio: base_prop_count as f64 / (self.base_unassigned_base_vars.max(1) as f64),
            vars_left,
            clauses_left,
            bin_clause_ratio: bin_left / cl_denom,
            tern_clause_ratio: tern_left / cl_denom,
            clause_var_ratio: clauses_left / var_denom,
        }
    }

    /// Fast in-place Level-0 unit propagation starting from an existing `(assign, rem_len)` state.
    /// Returns `Ok((conflict, base_propagated, total_propagated))` including `init_lits`, or `Err`
    /// if any assumption literal is zero, `i32::MIN`, or outside `1..=n_vars` (H6).
    fn propagate_inplace(
        &self,
        assign: &mut [u8],
        rem_len: &mut [u16],
        init_lits: &[i32],
        queue: &mut Vec<i32>,
    ) -> Result<(bool, usize, usize), String> {
        queue.clear();
        let mut q_head = 0usize;
        let mut conflict = false;
        let mut base_prop_count = 0usize;
        let mut total_prop_count = 0usize;

        for &lit in init_lits {
            if lit == 0 || lit == i32::MIN {
                return Err(format!("Invalid BCP assumption literal {lit}"));
            }
            let v = lit.unsigned_abs() as usize;
            if v == 0 || v > self.n_vars {
                return Err(format!(
                    "Invalid BCP assumption literal {lit} outside 1..={}",
                    self.n_vars
                ));
            }
            let val = if lit > 0 { 1u8 } else { 2u8 };
            let cur = assign[v];
            if cur == 0 {
                assign[v] = val;
                total_prop_count += 1;
                if v <= self.base_n_vars {
                    base_prop_count += 1;
                }
                queue.push(lit);
            } else if cur != val {
                conflict = true;
                break;
            }
        }

        while q_head < queue.len() && !conflict {
            let lit = queue[q_head];
            q_head += 1;
            let idx = lit_to_idx(lit, self.n_vars);

            let p_start = self.pos_offsets[idx] as usize;
            let p_end = self.pos_offsets[idx + 1] as usize;
            for &ci_u32 in &self.pos_clauses[p_start..p_end] {
                rem_len[ci_u32 as usize] = u16::MAX;
            }

            let n_start = self.neg_offsets[idx] as usize;
            let n_end = self.neg_offsets[idx + 1] as usize;
            for &ci_u32 in &self.neg_clauses[n_start..n_end] {
                let ci = ci_u32 as usize;
                let old = rem_len[ci];
                if old == u16::MAX {
                    continue;
                }
                let new_ln = old.saturating_sub(1);
                rem_len[ci] = new_ln;

                if new_ln == 1 {
                    let c_start = self.clause_offsets[ci] as usize;
                    let c_end = self.clause_offsets[ci + 1] as usize;
                    let mut unit_lit = 0i32;
                    let mut already_sat = false;
                    for &cl_lit in &self.clause_lits[c_start..c_end] {
                        let cv = cl_lit.unsigned_abs() as usize;
                        let av = assign[cv];
                        if av == 0 {
                            unit_lit = cl_lit;
                            break;
                        } else if (av == 1 && cl_lit > 0) || (av == 2 && cl_lit < 0) {
                            already_sat = true;
                            break;
                        }
                    }
                    if already_sat {
                        rem_len[ci] = u16::MAX;
                        continue;
                    }
                    if unit_lit == 0 {
                        conflict = true;
                        break;
                    }
                    let uv = unit_lit.unsigned_abs() as usize;
                    assign[uv] = if unit_lit > 0 { 1u8 } else { 2u8 };
                    total_prop_count += 1;
                    if uv <= self.base_n_vars {
                        base_prop_count += 1;
                    }
                    queue.push(unit_lit);
                } else if new_ln == 0 {
                    conflict = true;
                    break;
                }
            }
        }

        Ok((conflict, base_prop_count, total_prop_count))
    }

    #[allow(clippy::too_many_arguments)]
    fn pick_best_factor_var(
        &self,
        assign: &[u8],
        rem_len: &[u16],
        factor_vars: &[usize],
        tmp_assign: &mut [u8],
        tmp_rem_len: &mut [u16],
        queue: &mut Vec<i32>,
    ) -> Option<(i32, bool, bool, bool)> {
        let mut best_v = 0i32;
        let mut best_sc = -1.0f64;
        let mut best_cp = false;
        let mut best_cn = false;
        let mut best_nontrivial = false;

        for &v in factor_vars {
            if v == 0 || v > self.base_n_vars || assign[v] != 0 {
                continue;
            }
            let vi = v as i32;

            tmp_assign.copy_from_slice(assign);
            tmp_rem_len.copy_from_slice(rem_len);
            let (cp, pp, _) = self
                .propagate_inplace(tmp_assign, tmp_rem_len, &[vi], queue)
                .expect("validated factor variable literal");

            tmp_assign.copy_from_slice(assign);
            tmp_rem_len.copy_from_slice(rem_len);
            let (cn, pn, _) = self
                .propagate_inplace(tmp_assign, tmp_rem_len, &[-vi], queue)
                .expect("validated factor variable literal");

            let nontrivial = cp || cn || pp > 1 || pn > 1;
            let sc = ((pp + 1) as f64) * ((pn + 1) as f64)
                + if cp || cn { 500.0 } else { 0.0 }
                + if cp && cn { 1000.0 } else { 0.0 };

            if sc > best_sc {
                best_sc = sc;
                best_v = vi;
                best_cp = cp;
                best_cn = cn;
                best_nontrivial = nontrivial;
                if cp && cn {
                    break;
                }
            }
        }

        if best_v > 0 {
            Some((best_v, best_cp, best_cn, best_nontrivial))
        } else {
            None
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn recurse_factor_cube(
        &self,
        assign: &[u8],
        rem_len: &[u16],
        factor_vars: &[usize],
        depth_left: usize,
        cur_path: &mut Vec<i32>,
        tmp_assign: &mut [u8],
        tmp_rem_len: &mut [u16],
        queue: &mut Vec<i32>,
        out_cubes: &mut Vec<Vec<i32>>,
        any_nontrivial: &mut bool,
    ) {
        if depth_left == 0 || out_cubes.len() >= 16 {
            if !cur_path.is_empty() && out_cubes.len() < 16 {
                out_cubes.push(cur_path.clone());
            }
            return;
        }

        let Some((v, cp, cn, nontrivial)) =
            self.pick_best_factor_var(assign, rem_len, factor_vars, tmp_assign, tmp_rem_len, queue)
        else {
            if !cur_path.is_empty() && out_cubes.len() < 16 {
                out_cubes.push(cur_path.clone());
            }
            return;
        };
        if nontrivial {
            *any_nontrivial = true;
        }

        for (branch_lit, branch_conf) in [(-v, cn), (v, cp)] {
            cur_path.push(branch_lit);
            if branch_conf || depth_left == 1 {
                if out_cubes.len() < 16 {
                    out_cubes.push(cur_path.clone());
                }
            } else {
                let mut child_assign = assign.to_vec();
                let mut child_rem_len = rem_len.to_vec();
                let (cc, _, _) = self
                    .propagate_inplace(&mut child_assign, &mut child_rem_len, &[branch_lit], queue)
                    .expect("validated factor branch literal");
                if cc {
                    if out_cubes.len() < 16 {
                        out_cubes.push(cur_path.clone());
                    }
                } else {
                    self.recurse_factor_cube(
                        &child_assign,
                        &child_rem_len,
                        factor_vars,
                        depth_left - 1,
                        cur_path,
                        tmp_assign,
                        tmp_rem_len,
                        queue,
                        out_cubes,
                        any_nontrivial,
                    );
                }
            }
            cur_path.pop();
        }
    }

    /// Native CSR BCP lookahead cuber restricted strictly to primary factor variables (A, B, C).
    /// Matches the winning Phase 2 `S2_only` algorithm (depth 2 yields up to 4 tautological cubes,
    /// pruning failed-literal branches without recursing further).
    ///
    /// Returns `None` if `base_conflict`, `parent_lits` already derives a BCP-0 conflict,
    /// fewer than `depth.max(2)` unassigned primary factor variables remain, no non-trivial
    /// propagation occurs, or fewer than 2 cubes are produced—signaling clean fallback to `march_cu`.
    /// Checked entry point for native CSR BCP lookahead cuber. Returns `Err` if any assumption
    /// in `parent_lits` is illegal (`0`, `i32::MIN`, or outside `1..=n_vars`).
    pub fn try_factor_lookahead_cubes(
        &self,
        parent_lits: &[i32],
        factor_vars: &[usize],
        depth: usize,
    ) -> Result<Option<Vec<Vec<i32>>>, String> {
        for &lit in parent_lits {
            if lit == 0 || lit == i32::MIN || lit.unsigned_abs() as usize > self.n_vars {
                return Err(format!(
                    "Invalid lookahead assumption literal {lit} outside 1..={}",
                    self.n_vars
                ));
            }
        }
        if self.base_conflict || factor_vars.is_empty() {
            return Ok(None);
        }
        let eff_depth = depth.clamp(1, 4);
        let mut assign = self.base_assign.clone();
        let mut rem_len = self.base_lens.clone();
        let mut queue: Vec<i32> = Vec::with_capacity(128);

        let (conf0, _, _) =
            self.propagate_inplace(&mut assign, &mut rem_len, parent_lits, &mut queue)?;
        if conf0 {
            return Ok(None);
        }

        let unassigned_factors = factor_vars
            .iter()
            .filter(|&&v| v > 0 && v <= self.base_n_vars && assign[v] == 0)
            .count();
        if unassigned_factors < eff_depth.max(2) {
            return Ok(None);
        }

        let mut tmp_assign = vec![0u8; self.n_vars + 1];
        let mut tmp_rem_len = vec![0u16; self.n_base_clauses];
        let mut cur_path: Vec<i32> = Vec::with_capacity(eff_depth);
        let mut out_cubes: Vec<Vec<i32>> = Vec::with_capacity(1usize << eff_depth);
        let mut any_nontrivial = false;

        self.recurse_factor_cube(
            &assign,
            &rem_len,
            factor_vars,
            eff_depth,
            &mut cur_path,
            &mut tmp_assign,
            &mut tmp_rem_len,
            &mut queue,
            &mut out_cubes,
            &mut any_nontrivial,
        );

        if any_nontrivial && out_cubes.len() >= 2 {
            Ok(Some(out_cubes))
        } else {
            Ok(None)
        }
    }

    #[cfg(test)]
    pub fn factor_lookahead_cubes(
        &self,
        parent_lits: &[i32],
        factor_vars: &[usize],
        depth: usize,
    ) -> Option<Vec<Vec<i32>>> {
        self.try_factor_lookahead_cubes(parent_lits, factor_vars, depth)
            .ok()
            .flatten()
    }

    /// v1 lookahead score of a variable from its two 1-ply probes (failed literals dominate).
    fn lookahead_score(cp: bool, pp: usize, cn: bool, pn: usize) -> f64 {
        ((pp + 1) as f64) * ((pn + 1) as f64)
            + if cp || cn { 500.0 } else { 0.0 }
            + if cp && cn { 1000.0 } else { 0.0 }
    }

    /// Probe both signs of every unassigned var of `cands` from (`assign`, `rem_len`).
    /// Returns `(var, conflict_pos, props_pos, conflict_neg, props_neg)` per var.
    #[allow(clippy::type_complexity)]
    fn probe_both_signs(
        &self,
        assign: &[u8],
        rem_len: &[u16],
        cands: &[usize],
        tmp_assign: &mut [u8],
        tmp_rem_len: &mut [u16],
        queue: &mut Vec<i32>,
    ) -> Vec<(usize, bool, usize, bool, usize)> {
        let mut out = Vec::with_capacity(cands.len());
        for &v in cands {
            if v == 0 || v > self.base_n_vars || assign[v] != 0 {
                continue;
            }
            let vi = v as i32;
            tmp_assign.copy_from_slice(assign);
            tmp_rem_len.copy_from_slice(rem_len);
            let (cp, pp, _) = self
                .propagate_inplace(tmp_assign, tmp_rem_len, &[vi], queue)
                .expect("validated candidate factor literal");
            tmp_assign.copy_from_slice(assign);
            tmp_rem_len.copy_from_slice(rem_len);
            let (cn, pn, _) = self
                .propagate_inplace(tmp_assign, tmp_rem_len, &[-vi], queue)
                .expect("validated candidate factor literal");
            out.push((v, cp, pp, cn, pn));
        }
        out
    }

    /// Two-ply native CSR lookahead cuber over primary factor variables (A, B, C) only.
    ///
    /// 1. Rank unassigned factor variables by their 1-ply score `(props(x)+1) * (props(-x)+1)`
    ///    (failed literals dominate, ties broken by the propagation sum, then the lower var id)
    ///    and keep the top [`FL2_ROOT_CANDIDATES`] as root candidates.
    /// 2. For each root candidate `v`, probe `v = 0` and `v = 1`. A failed branch becomes a
    ///    closed one-literal cube (failed-literal pruning, as in v1). In each surviving branch
    ///    pick the best second-ply variable `u` among the top [`FL2_SECOND_CANDIDATES`] root-ranked
    ///    variables still unassigned there (1-ply score from the branch state), giving cubes
    ///    `[lit, -u]` and `[lit, u]`; a sign of `u` that fails is kept as a closed cube.
    /// 3. Score each candidate split by its leaves' propagation reduction from the parent state
    ///    (closed leaves count as fully reduced): maximize the minimum leaf reduction, then the
    ///    geometric mean, so a skewed split cannot leave one unreduced blow-up leaf.
    ///
    /// The cubes always partition the parent (every branch is either one literal or both signs
    /// of a second literal), so the refutation CNF `parent AND NOT(cube_1) AND ...` is a
    /// tautology refutation exactly like v1.
    ///
    /// Returns `None` (caller falls back to `march_cu`) on a base or parent BCP-0 conflict,
    /// fewer than `depth.max(2)` unassigned factor variables, no non-trivial propagation,
    /// or fewer than 2 cubes.
    /// Checked entry point for two-ply native CSR lookahead cuber. Returns `Err` if any
    /// assumption in `parent_lits` is illegal (`0`, `i32::MIN`, or outside `1..=n_vars`).
    pub fn try_factor_lookahead_2ply_cubes(
        &self,
        parent_lits: &[i32],
        factor_vars: &[usize],
        depth: usize,
    ) -> Result<Option<Vec<Vec<i32>>>, String> {
        for &lit in parent_lits {
            if lit == 0 || lit == i32::MIN || lit.unsigned_abs() as usize > self.n_vars {
                return Err(format!(
                    "Invalid lookahead assumption literal {lit} outside 1..={}",
                    self.n_vars
                ));
            }
        }
        if depth == 1 {
            return self.try_factor_lookahead_cubes(parent_lits, factor_vars, 1);
        }
        if self.base_conflict || factor_vars.is_empty() {
            return Ok(None);
        }
        let mut assign = self.base_assign.clone();
        let mut rem_len = self.base_lens.clone();
        let mut queue: Vec<i32> = Vec::with_capacity(128);
        let (conf0, _, _) =
            self.propagate_inplace(&mut assign, &mut rem_len, parent_lits, &mut queue)?;
        if conf0 {
            return Ok(None);
        }
        let free: Vec<usize> = factor_vars
            .iter()
            .copied()
            .filter(|&v| v > 0 && v <= self.base_n_vars && assign[v] == 0)
            .collect();
        if free.len() < depth.clamp(1, 4).max(2) {
            return Ok(None);
        }
        // A closed (BCP-refuted) leaf counts as reducing every still-unassigned base variable.
        let closed_reduction = assign[1..=self.base_n_vars]
            .iter()
            .filter(|&&a| a == 0)
            .count() as f64;

        let mut tmp_assign = vec![0u8; self.n_vars + 1];
        let mut tmp_rem_len = vec![0u16; self.n_base_clauses];

        // Ply 1: rank root candidates.
        let mut ranked = self.probe_both_signs(
            &assign,
            &rem_len,
            &free,
            &mut tmp_assign,
            &mut tmp_rem_len,
            &mut queue,
        );
        if let Some(&(v, ..)) = ranked.iter().find(|r| r.1 && r.3) {
            // Both signs fail: the parent itself is refuted by a failed literal (v1 does the same).
            let vi = v as i32;
            return Ok(Some(vec![vec![-vi], vec![vi]]));
        }
        let key1 = |r: &(usize, bool, usize, bool, usize)| {
            (
                Self::lookahead_score(r.1, r.2, r.3, r.4),
                (r.2 + r.4) as f64,
            )
        };
        ranked.sort_by(|a, b| {
            let (sa, ta) = key1(a);
            let (sb, tb) = key1(b);
            sb.total_cmp(&sa)
                .then(tb.total_cmp(&ta))
                .then(a.0.cmp(&b.0))
        });
        let second_pool: Vec<usize> = ranked
            .iter()
            .take(FL2_SECOND_CANDIDATES)
            .map(|r| r.0)
            .collect();

        let mut child_assign = vec![0u8; self.n_vars + 1];
        let mut child_rem = vec![0u16; self.n_base_clauses];
        // (min leaf reduction, mean log leaf reduction, cubes, nontrivial)
        let mut best: Option<(f64, f64, Vec<Vec<i32>>, bool)> = None;

        for &(v, cp, pp, cn, pn) in ranked.iter().take(FL2_ROOT_CANDIDATES) {
            let vi = v as i32;
            let mut nontrivial = cp || cn || pp > 1 || pn > 1;
            let mut cubes: Vec<Vec<i32>> = Vec::with_capacity(4);
            let mut reductions: Vec<f64> = Vec::with_capacity(4);
            for (lit, conf, props) in [(-vi, cn, pn), (vi, cp, pp)] {
                if conf {
                    cubes.push(vec![lit]);
                    reductions.push(closed_reduction);
                    continue;
                }
                child_assign.copy_from_slice(&assign);
                child_rem.copy_from_slice(&rem_len);
                let _ = self
                    .propagate_inplace(&mut child_assign, &mut child_rem, &[lit], &mut queue)?;
                let second = self.probe_both_signs(
                    &child_assign,
                    &child_rem,
                    &second_pool,
                    &mut tmp_assign,
                    &mut tmp_rem_len,
                    &mut queue,
                );
                let best_u = second.iter().copied().max_by(|a, b| {
                    let (sa, ta) = key1(a);
                    let (sb, tb) = key1(b);
                    sa.total_cmp(&sb)
                        .then(ta.total_cmp(&tb))
                        .then(b.0.cmp(&a.0))
                });
                match best_u {
                    None => {
                        cubes.push(vec![lit]);
                        reductions.push(props as f64);
                    }
                    Some((u, cup, pup, cun, pun)) => {
                        if cup || cun || pup > 1 || pun > 1 {
                            nontrivial = true;
                        }
                        let ui = u as i32;
                        for (ulit, uconf, uprops) in [(-ui, cun, pun), (ui, cup, pup)] {
                            cubes.push(vec![lit, ulit]);
                            reductions.push(if uconf {
                                closed_reduction
                            } else {
                                (props + uprops) as f64
                            });
                        }
                    }
                }
            }
            let min_red = reductions.iter().copied().fold(f64::INFINITY, f64::min);
            let geo =
                reductions.iter().map(|r| (1.0 + r).ln()).sum::<f64>() / reductions.len() as f64;
            let better = match &best {
                None => true,
                Some((bm, bg, ..)) => min_red > *bm || (min_red == *bm && geo > *bg),
            };
            if better {
                best = Some((min_red, geo, cubes, nontrivial));
            }
        }

        match best {
            Some((_, _, cubes, true)) if cubes.len() >= 2 => Ok(Some(cubes)),
            _ => Ok(None),
        }
    }

    #[cfg(test)]
    pub fn factor_lookahead_2ply_cubes(
        &self,
        parent_lits: &[i32],
        factor_vars: &[usize],
        depth: usize,
    ) -> Option<Vec<Vec<i32>>> {
        self.try_factor_lookahead_2ply_cubes(parent_lits, factor_vars, depth)
            .ok()
            .flatten()
    }
}

/// Root candidates evaluated by the two-ply factor cuber (`--cuber factor-lookahead-2ply`).
pub const FL2_ROOT_CANDIDATES: usize = 12;
/// Second-ply variables considered in each branch: the top root-ranked factor variables.
pub const FL2_SECOND_CANDIDATES: usize = 24;

pub struct BaseBranchData {
    pub meta: BaseBranchMeta,
    pub body_bytes: Vec<u8>,
    #[allow(dead_code)]
    pub body_sha256: String,
    pub var_info: Vec<VarInfo>,
    /// Sorted, deduplicated exact primary factor variable IDs (A, B, C) from `meta.layout`.
    pub primary_factor_vars: Vec<usize>,
    pub bcp0: Bcp0Engine,
}

impl BaseBranchData {
    pub fn from_parts(meta: BaseBranchMeta, body_bytes: Vec<u8>) -> Result<Self, String> {
        // Audit §1.5: enforce canonical trailing newline so concatenation in write_cnf can never
        // merge a terminator with the next clause literal.
        if !body_bytes.is_empty() && !body_bytes.ends_with(b"\n") {
            return Err("Base DIMACS body missing canonical trailing newline".into());
        }
        // Reject corrupt tokens before the fast BCP parser.
        if meta.n_vars > i32::MAX as usize
            || body_bytes
                .split(|&x| x == b'\n')
                .filter(|line| !line.is_empty())
                .count()
                != meta.n_base_clauses
        {
            return Err(format!(
                "Invalid cache dimensions for {} b{}",
                meta.target_id, meta.branch_id
            ));
        }
        let text = std::str::from_utf8(&body_bytes).map_err(|e| e.to_string())?;
        for line in text.lines() {
            let lits = if line == "0" {
                ""
            } else if let Some(rest) = line.strip_suffix(" 0") {
                rest
            } else {
                return Err("Missing DIMACS terminator".into());
            };
            let mut n_lits = 0usize;
            for token in lits.split_ascii_whitespace() {
                if token.starts_with('+') {
                    return Err("Invalid base DIMACS literal".into());
                }
                match token.parse::<i32>() {
                    Ok(lit) if lit != 0 && lit.unsigned_abs() as usize <= meta.n_vars => {
                        n_lits += 1;
                    }
                    _ => return Err("Invalid base DIMACS literal".into()),
                }
            }
            if n_lits >= u16::MAX as usize {
                return Err("Base DIMACS clause exceeds u16::MAX - 1 literals".into());
            }
        }
        let mut var_info = vec![VarInfo::default(); meta.n_vars + 1];
        let [p_lo, p_hi] = meta.layout.p_range;
        if p_lo > 0 && p_hi >= p_lo {
            for v in p_lo..=p_hi.min(meta.n_vars) {
                var_info[v] = VarInfo {
                    kind: 4,
                    col: 0,
                    is_nz: false,
                };
            }
        }
        for &[v, col, nz] in &meta.layout.a_vars {
            if v <= meta.n_vars {
                let col_u16 = u16::try_from(col)
                    .map_err(|_| format!("Layout A column {col} exceeds u16::MAX"))?;
                var_info[v] = VarInfo {
                    kind: 1,
                    col: col_u16,
                    is_nz: nz != 0,
                };
            }
        }
        for &[v, col, nz] in &meta.layout.b_vars {
            if v <= meta.n_vars {
                let col_u16 = u16::try_from(col)
                    .map_err(|_| format!("Layout B column {col} exceeds u16::MAX"))?;
                var_info[v] = VarInfo {
                    kind: 2,
                    col: col_u16,
                    is_nz: nz != 0,
                };
            }
        }
        for &[v, col, nz] in &meta.layout.c_vars {
            if v <= meta.n_vars {
                let col_u16 = u16::try_from(col)
                    .map_err(|_| format!("Layout C column {col} exceeds u16::MAX"))?;
                var_info[v] = VarInfo {
                    kind: 3,
                    col: col_u16,
                    is_nz: nz != 0,
                };
            }
        }

        let mut primary_factor_vars: Vec<usize> = Vec::with_capacity(
            meta.layout.a_vars.len() + meta.layout.b_vars.len() + meta.layout.c_vars.len(),
        );
        for v in 1..=meta.n_vars {
            let k = var_info[v].kind;
            if (1..=3).contains(&k) {
                primary_factor_vars.push(v);
            }
        }

        let mut hasher = Sha256::new();
        hasher.update(&body_bytes);
        let body_sha256 = format!("{:x}", hasher.finalize());

        let bcp0 = Bcp0Engine::try_from_dimacs_body(meta.n_vars, &body_bytes)?;
        Ok(Self {
            meta,
            body_bytes,
            body_sha256,
            var_info,
            primary_factor_vars,
            bcp0,
        })
    }

    pub fn load_from_files(body_path: &Path, meta_path: &Path) -> Result<Self, String> {
        let meta_txt = fs::read_to_string(meta_path)
            .map_err(|e| format!("Failed reading {}: {}", meta_path.display(), e))?;
        let meta: BaseBranchMeta = serde_json::from_str(&meta_txt)
            .map_err(|e| format!("Failed parsing {}: {}", meta_path.display(), e))?;
        let body_bytes = fs::read(body_path)
            .map_err(|e| format!("Failed reading {}: {}", body_path.display(), e))?;
        Self::from_parts(meta, body_bytes)
    }

    /// Write leaf or refutation CNF byte-for-byte identically to `overnight_frontier_orchestrator.py`.
    pub fn write_leaf_cnf(
        &self,
        out_path: &Path,
        cube_lits: &[i32],
        extra_clauses: &[Vec<i32>],
    ) -> std::io::Result<(usize, usize)> {
        self.write_cnf(out_path, cube_lits, extra_clauses, self.meta.n_vars)
    }

    fn write_cnf(
        &self,
        out_path: &Path,
        cube_lits: &[i32],
        extra_clauses: &[Vec<i32>],
        n_vars: usize,
    ) -> std::io::Result<(usize, usize)> {
        self.write_cnf_inner(out_path, cube_lits, extra_clauses, n_vars, false)
    }

    fn write_cnf_inner(
        &self,
        out_path: &Path,
        cube_lits: &[i32],
        extra_clauses: &[Vec<i32>],
        n_vars: usize,
        create_new: bool,
    ) -> std::io::Result<(usize, usize)> {
        if n_vars < self.meta.n_vars || n_vars > i32::MAX as usize {
            return Err(std::io::Error::other(format!(
                "Invalid CNF variable count {n_vars} (base={})",
                self.meta.n_vars
            )));
        }
        for &lit in cube_lits {
            if lit == 0 || lit == i32::MIN || lit.unsigned_abs() as usize > self.meta.n_vars {
                return Err(std::io::Error::other(format!(
                    "Invalid cube unit literal {lit} outside 1..={}",
                    self.meta.n_vars
                )));
            }
        }
        for cl in extra_clauses {
            if cl.is_empty() {
                return Err(std::io::Error::other("Empty extra clause forbidden in write_cnf"));
            }
            for &lit in cl {
                if lit == 0 || lit == i32::MIN || lit.unsigned_abs() as usize > n_vars {
                    return Err(std::io::Error::other(format!(
                        "Invalid extra clause literal {lit} outside 1..={n_vars}"
                    )));
                }
            }
        }
        let total_clauses = self
            .meta
            .n_base_clauses
            .checked_add(cube_lits.len())
            .and_then(|c| c.checked_add(extra_clauses.len()))
            .ok_or_else(|| std::io::Error::other("Total clause count overflow"))?;
        let file = if create_new {
            OpenOptions::new().write(true).create_new(true).open(out_path)?
        } else {
            fs::File::create(out_path)?
        };
        let mut w = BufWriter::with_capacity(256 * 1024, file);
        writeln!(w, "p cnf {} {}", n_vars, total_clauses)?;
        w.write_all(&self.body_bytes)?;
        for &lit in cube_lits {
            writeln!(w, "{} 0", lit)?;
        }
        for cl in extra_clauses {
            for (idx, &lit) in cl.iter().enumerate() {
                if idx > 0 {
                    w.write_all(b" ")?;
                }
                write!(w, "{}", lit)?;
            }
            w.write_all(b" 0\n")?;
        }
        w.flush()?;
        Ok((n_vars, total_clauses))
    }
}

pub const KG3_TARGET: &str = "kg3_f2_r13_m1";
pub const KG3_ENCODING: &str = "kg3-tight-v1";

pub fn tight_leaf(spec: &LeafSpec) -> bool {
    spec.target_id == KG3_TARGET && spec.assume_minimal && !spec.is_refutation
}

/// Each template starts with the 39 A literals, followed by B and C parity clauses.
/// Only the selector IDs depend on the leaf. The base cache stays reusable for splits.
pub struct Kg3Templates(Vec<Vec<Vec<i32>>>);

impl Kg3Templates {
    pub fn write_leaf(
        &self,
        base: &BaseBranchData,
        path: &Path,
        units: &[i32],
    ) -> std::io::Result<(usize, usize)> {
        let mut selectors = Vec::new();
        let mut clauses = vec![Vec::new()];
        for profile in &self.0 {
            if units.iter().any(|&lit| {
                let var = lit.unsigned_abs() as usize;
                (1..=39).contains(&var) && profile[var - 1][0] == -lit
            }) {
                continue;
            }
            let selector = (base.meta.n_vars + selectors.len() + 1) as i32;
            selectors.push(selector);
            for template in profile {
                let mut clause = Vec::with_capacity(template.len() + 1);
                clause.push(-selector);
                clause.extend_from_slice(template);
                clauses.push(clause);
            }
        }
        if selectors.is_empty() {
            // Match kg3-tight-v1's explicit contradiction for LRAT replay.
            let sentinel = (base.meta.n_vars + 1) as i32;
            return base.write_cnf(
                path,
                units,
                &[vec![sentinel], vec![-sentinel]],
                sentinel as usize,
            );
        }
        let n_vars = base.meta.n_vars + selectors.len();
        clauses[0] = selectors;
        base.write_cnf(path, units, &clauses, n_vars)
    }
}

/// Versioned, deterministic symbolic F2/F3 contraction encodings.
pub const SYMBOLIC_ENCODING: &str = "f2-contraction-tight-v1";
pub const SYMBOLIC_V2_ENCODING: &str = "f2-contraction-tight-v2";
pub const SYMBOLIC_V3_ENCODING: &str = "f2-contraction-tight-v3";
pub const SYMBOLIC_V4_ENCODING: &str = "f2-contraction-tight-v4";
pub const F3_SYMBOLIC_ENCODING: &str = "f3-contraction-tight-v1";
pub const F3_SYMBOLIC_V2_ENCODING: &str = "f3-contraction-tight-v2";
pub const AUTO_ENCODING: &str = "f2-contraction-auto-v1";

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ContractionMode {
    Off,
    Symbolic,
    Auto,
    SymbolicV2,
    SymbolicV3,
    SymbolicV4,
}

pub fn leaf_encoding(
    spec: &LeafSpec,
    q: u32,
    legacy_kg3: bool,
    mode: ContractionMode,
) -> Option<&'static str> {
    if spec.is_refutation {
        None
    } else if q == 2 && legacy_kg3 && tight_leaf(spec) {
        Some(KG3_ENCODING)
    } else if q == 2 {
        match mode {
            ContractionMode::Off => None,
            ContractionMode::Symbolic => Some(SYMBOLIC_ENCODING),
            ContractionMode::Auto => Some(AUTO_ENCODING),
            ContractionMode::SymbolicV2 => Some(SYMBOLIC_V2_ENCODING),
            ContractionMode::SymbolicV3 => Some(SYMBOLIC_V3_ENCODING),
            ContractionMode::SymbolicV4 => Some(SYMBOLIC_V4_ENCODING),
        }
    } else if q == 3 {
        match mode {
            ContractionMode::SymbolicV3 => Some(F3_SYMBOLIC_ENCODING),
            ContractionMode::SymbolicV4 => Some(F3_SYMBOLIC_V2_ENCODING),
            _ => None,
        }
    } else {
        None
    }
}

pub fn leaf_encoding_with_stab(
    spec: &LeafSpec,
    q: u32,
    legacy_kg3: bool,
    mode: ContractionMode,
    stabilizer_c0: bool,
) -> Option<String> {
    if spec.is_refutation {
        return None;
    }
    let base = leaf_encoding(spec, q, legacy_kg3, mode);
    if !stabilizer_c0 || base == Some(KG3_ENCODING) {
        return base.map(str::to_string);
    }
    match base {
        Some(b) => Some(format!("{b}+{STAB_H_V2_TAG}")),
        None => Some(STAB_H_V2_TAG.to_string()),
    }
}

/// Split an encoding string into `(contraction_encoding, use_stab_h_v2)`.
/// Explicitly rejects deprecated `stab-h-v1`.
pub fn parse_encoding_tag(enc: &str) -> Result<(Option<&str>, bool), String> {
    if enc.contains("stab-h-v1") {
        return Err(format!(
            "Encoding '{enc}' uses deprecated unsound stab-h-v1 (must use {STAB_H_V2_TAG})"
        ));
    }
    if enc == STAB_H_V2_TAG {
        return Ok((None, true));
    }
    let suffix = format!("+{STAB_H_V2_TAG}");
    let (base, use_stab) = match enc.strip_suffix(&suffix) {
        Some(b) => (b, true),
        None => (enc, false),
    };
    match base {
        SYMBOLIC_ENCODING
        | AUTO_ENCODING
        | SYMBOLIC_V2_ENCODING
        | SYMBOLIC_V3_ENCODING
        | SYMBOLIC_V4_ENCODING
        | F3_SYMBOLIC_ENCODING
        | F3_SYMBOLIC_V2_ENCODING => Ok((Some(base), use_stab)),
        _ => Err(format!("Unsupported leaf encoding '{enc}'")),
    }
}

#[derive(serde::Deserialize)]
pub struct SymbolicContraction {
    pub n_vars: usize,
    pub clauses: Vec<Vec<i32>>,
    #[serde(skip)]
    base_n_vars: usize,
    #[serde(skip)]
    bcp0: std::sync::OnceLock<Bcp0Engine>,
}

impl SymbolicContraction {
    pub fn write_leaf(
        &self,
        base: &BaseBranchData,
        path: &Path,
        units: &[i32],
    ) -> std::io::Result<(usize, usize)> {
        base.write_cnf(path, units, &self.clauses, self.n_vars)
    }

    pub fn write_leaf_exclusive(
        &self,
        base: &BaseBranchData,
        path: &Path,
        units: &[i32],
    ) -> std::io::Result<(usize, usize)> {
        base.write_cnf_inner(path, units, &self.clauses, self.n_vars, true)
    }

    pub fn bcp0(&self, base: &BaseBranchData) -> &Bcp0Engine {
        self.bcp0.get_or_init(|| {
            let bnv = if self.base_n_vars > 0 {
                self.base_n_vars
            } else {
                base.meta.n_vars
            };
            Bcp0Engine::from_base_and_extra(bnv, &base.body_bytes, &self.clauses)
        })
    }
}

pub struct BaseCnfCache {
    #[allow(dead_code)]
    repo_root: PathBuf,
    specs_cache_dir: PathBuf,
    base_cache_dir: PathBuf,
    /// When true, NEVER read or write disk caches (`specs_cache_dir` / `base_cache_dir`):
    /// every `TargetContext`, `BaseBranchData`, `VarLayout`, and `TargetAutGroup` is freshly
    /// reconstructed in memory (H3 strict isolation).
    in_memory_only: bool,
    contexts: RwLock<HashMap<String, Arc<TargetContext>>>,
    aut_groups: RwLock<HashMap<String, Arc<TargetAutGroup>>>,
    loaded: RwLock<HashMap<(String, usize, bool), Arc<BaseBranchData>>>,
    symbolic: RwLock<HashMap<(String, usize, bool, String), Arc<SymbolicContraction>>>,
}

impl BaseCnfCache {
    pub fn new(repo_root: PathBuf, specs_cache_dir: PathBuf, base_cache_dir: PathBuf) -> Self {
        let _ = fs::create_dir_all(&base_cache_dir);
        let _ = fs::create_dir_all(&specs_cache_dir);
        Self {
            repo_root,
            specs_cache_dir,
            base_cache_dir,
            in_memory_only: false,
            contexts: RwLock::new(HashMap::new()),
            aut_groups: RwLock::new(HashMap::new()),
            loaded: RwLock::new(HashMap::new()),
            symbolic: RwLock::new(HashMap::new()),
        }
    }

    /// Construct a zero-disk-cache in-memory instance for strict closure verification and
    /// isolated leaf regeneration. Never reads or writes pre-existing spec/base cache files.
    pub fn new_in_memory(repo_root: PathBuf) -> Self {
        Self {
            repo_root,
            specs_cache_dir: PathBuf::new(),
            base_cache_dir: PathBuf::new(),
            in_memory_only: true,
            contexts: RwLock::new(HashMap::new()),
            aut_groups: RwLock::new(HashMap::new()),
            loaded: RwLock::new(HashMap::new()),
            symbolic: RwLock::new(HashMap::new()),
        }
    }

    pub fn target_context(&self, target_id: &str) -> Result<Arc<TargetContext>, String> {
        {
            let g = self.contexts.read().map_err(|e| e.to_string())?;
            if let Some(ctx) = g.get(target_id) {
                return Ok(Arc::clone(ctx));
            }
        }
        let mut g = self.contexts.write().map_err(|e| e.to_string())?;
        if let Some(ctx) = g.get(target_id) {
            return Ok(Arc::clone(ctx));
        }
        let ctx = if self.in_memory_only {
            Arc::new(build_target_context_fresh(target_id)?)
        } else {
            Arc::new(load_or_build_target_context(target_id, &self.specs_cache_dir)?)
        };
        g.insert(target_id.to_string(), Arc::clone(&ctx));
        Ok(ctx)
    }

    pub fn aut_group(&self, target_id: &str) -> Result<Arc<TargetAutGroup>, String> {
        {
            let g = self.aut_groups.read().map_err(|e| e.to_string())?;
            if let Some(a) = g.get(target_id) {
                return Ok(Arc::clone(a));
            }
        }
        let mut g = self.aut_groups.write().map_err(|e| e.to_string())?;
        if let Some(a) = g.get(target_id) {
            return Ok(Arc::clone(a));
        }
        let ctx = self.target_context(target_id)?;
        let aut = Arc::new(TargetAutGroup::from_context(&ctx)?);
        g.insert(target_id.to_string(), Arc::clone(&aut));
        Ok(aut)
    }

    /// Single production writer for both the orchestrator and offline audits (100% pure Rust).
    pub fn write_job(
        &self,
        base: &BaseBranchData,
        spec: &LeafSpec,
        encoding: Option<&str>,
        templates: Option<&Kg3Templates>,
        path: &Path,
    ) -> std::io::Result<(usize, usize)> {
        self.write_job_inner(base, spec, encoding, templates, path, false)
    }

    /// Exclusive-create (`O_CREAT | O_EXCL`) variant of `write_job` for isolated strict replay.
    pub fn write_job_exclusive(
        &self,
        base: &BaseBranchData,
        spec: &LeafSpec,
        encoding: Option<&str>,
        templates: Option<&Kg3Templates>,
        path: &Path,
    ) -> std::io::Result<(usize, usize)> {
        self.write_job_inner(base, spec, encoding, templates, path, true)
    }

    fn write_job_inner(
        &self,
        base: &BaseBranchData,
        spec: &LeafSpec,
        encoding: Option<&str>,
        templates: Option<&Kg3Templates>,
        path: &Path,
        create_new: bool,
    ) -> std::io::Result<(usize, usize)> {
        if spec
            .cube_lits
            .iter()
            .chain(spec.refute_cubes.iter().flatten())
            .any(|lit| *lit == 0 || *lit == i32::MIN || lit.unsigned_abs() as usize > base.meta.n_vars)
        {
            return Err(std::io::Error::other(
                "Cube outside base CNF variable space",
            ));
        }
        match encoding {
            Some(KG3_ENCODING) if tight_leaf(spec) => templates
                .ok_or_else(|| std::io::Error::other("Missing KG3 templates"))?
                .write_leaf(base, path, &spec.cube_lits),
            Some(id) if !spec.is_refutation => {
                // Validate encoding tag (rejects deprecated stab-h-v1 or unknown tags)
                parse_encoding_tag(id).map_err(std::io::Error::other)?;
                let sym = self
                    .symbolic_contraction(base, id)
                    .map_err(std::io::Error::other)?;
                if create_new {
                    sym.write_leaf_exclusive(base, path, &spec.cube_lits)
                } else {
                    sym.write_leaf(base, path, &spec.cube_lits)
                }
            }
            Some(_) => Err(std::io::Error::other("Unsupported leaf encoding")),
            None => {
                let extra: Vec<Vec<i32>> = if spec.is_refutation {
                    spec.refute_cubes
                        .iter()
                        .map(|c| c.iter().map(|l| -l).collect())
                        .collect()
                } else {
                    Vec::new()
                };
                base.write_cnf_inner(path, &spec.cube_lits, &extra, base.meta.n_vars, create_new)
            }
        }
    }

    /// Pure-Rust symbolic contraction (+ optional `+stab-h-v2` root stabilizer) generator.
    /// Zero Python subprocesses; verifies exact base CNF identity before exporting.
    pub fn symbolic_contraction(
        &self,
        base: &BaseBranchData,
        encoding: &str,
    ) -> Result<Arc<SymbolicContraction>, String> {
        let m = &base.meta;
        let (contr_opt, use_stab) = parse_encoding_tag(encoding)?;
        if let Some(contr) = contr_opt {
            let expected_q = if matches!(contr, F3_SYMBOLIC_ENCODING | F3_SYMBOLIC_V2_ENCODING) {
                3
            } else {
                2
            };
            if m.q != expected_q {
                return Err(format!(
                    "Symbolic contraction encoding '{encoding}' requires F{expected_q}, got F{}",
                    m.q
                ));
            }
        }
        let key = (
            m.target_id.clone(),
            m.branch_id,
            m.assume_minimal,
            encoding.to_string(),
        );
        {
            let cache = self.symbolic.read().map_err(|e| e.to_string())?;
            if let Some(value) = cache.get(&key) {
                return Ok(Arc::clone(value));
            }
        }
        let mut cache = self.symbolic.write().map_err(|e| e.to_string())?;
        if let Some(value) = cache.get(&key) {
            return Ok(Arc::clone(value));
        }

        let ctx = self.target_context(&m.target_id)?;
        let enc = build_encoded_branch(&ctx, m.branch_id, m.assume_minimal)?;
        let expected_body = enc.cnf.to_dimacs_body_bytes();
        // Audit §1.5: strictly bind in-memory base bytes to freshly reconstructed obligation
        if base.body_bytes != expected_body
            || m.n_vars != enc.cnf.n_vars
            || m.n_base_clauses != enc.cnf.clauses.len()
        {
            return Err(format!(
                "Base CNF mismatch for {} b{:03} m{}",
                m.target_id, m.branch_id, u8::from(m.assume_minimal)
            ));
        }

        let mut cur_n_vars = m.n_vars;
        let mut extra_clauses: Vec<Vec<i32>> = Vec::new();

        if let Some(contr) = contr_opt {
            let sp = ctx
                .branch_specs
                .get(m.branch_id)
                .ok_or_else(|| format!("branch_id {} out of range", m.branch_id))?;
            let (nv, cls) = build_contraction_clauses(contr, &enc, &ctx.tc, sp, m.assume_minimal)?;
            cur_n_vars = nv;
            extra_clauses.extend(cls);
        }

        if use_stab {
            let aut = self.aut_group(&m.target_id)?;
            let stab = aut.build_branch_c0_clauses(m, cur_n_vars)?;
            cur_n_vars = stab.n_vars;
            extra_clauses.extend(stab.clauses);
        }

        if cur_n_vars < m.n_vars
            || cur_n_vars > i32::MAX as usize
            || extra_clauses.iter().any(|c| {
                c.is_empty()
                    || c.len() >= u16::MAX as usize
                    || c.iter()
                        .any(|l| *l == 0 || l.unsigned_abs() as usize > cur_n_vars)
            })
        {
            return Err("Invalid symbolic contraction clause layout".into());
        }

        let value = Arc::new(SymbolicContraction {
            n_vars: cur_n_vars,
            clauses: extra_clauses,
            base_n_vars: m.n_vars,
            bcp0: std::sync::OnceLock::new(),
        });
        cache.insert(key, Arc::clone(&value));
        Ok(value)
    }

    pub fn kg3_templates(&self) -> Result<Kg3Templates, String> {
        Err("Legacy Python kg3-tight-v1 templates are disabled; use pure-Rust f2-contraction-tight-v4 instead".into())
    }

    /// Generate one branch base CNF purely in Rust (in-memory only when `in_memory_only`).
    fn export_branch_native(
        &self,
        ctx: &TargetContext,
        bid: usize,
        assume_minimal: bool,
    ) -> Result<BaseBranchData, String> {
        let enc = build_encoded_branch(ctx, bid, assume_minimal)?;
        let body_bytes = enc.cnf.to_dimacs_body_bytes();
        let meta = build_branch_meta(ctx, bid, assume_minimal, &enc);

        if !self.in_memory_only {
            let am = usize::from(assume_minimal);
            let stem = format!("{}_b{:03}_m{}", ctx.target_id, bid, am);
            let body_path = self.base_cache_dir.join(format!("{stem}.body"));
            let meta_path = self.base_cache_dir.join(format!("{stem}.meta.json"));

            let tmp_body = self
                .base_cache_dir
                .join(format!("{stem}.{}.body.tmp", std::process::id()));
            fs::write(&tmp_body, &body_bytes)
                .map_err(|e| format!("Failed writing {}: {e}", tmp_body.display()))?;
            fs::rename(&tmp_body, &body_path)
                .map_err(|e| format!("Failed renaming {}: {e}", body_path.display()))?;
            atomic_write_json(&meta_path, &meta, false)
                .map_err(|e| format!("Failed writing {}: {e}", meta_path.display()))?;
        }

        BaseBranchData::from_parts(meta, body_bytes)
    }

    pub fn preload_target_branches(
        &self,
        target_id: &str,
        branch_ids: &[usize],
        assume_minimal: bool,
    ) -> Result<(), String> {
        let am = usize::from(assume_minimal);
        let mut missing: Vec<usize> = Vec::new();
        {
            let guard = self.loaded.read().map_err(|e| e.to_string())?;
            for &bid in branch_ids {
                if guard.contains_key(&(target_id.to_string(), bid, assume_minimal)) {
                    continue;
                }
                if self.in_memory_only {
                    missing.push(bid);
                } else {
                    let stem = format!("{target_id}_b{bid:03}_m{am}");
                    let body = self.base_cache_dir.join(format!("{stem}.body"));
                    let meta = self.base_cache_dir.join(format!("{stem}.meta.json"));
                    if !(body.exists() && meta.exists()) {
                        missing.push(bid);
                    }
                }
            }
        }
        if !missing.is_empty() {
            let ctx = self.target_context(target_id)?;
            // Parallel pure-Rust generation of all missing base branch CNFs across available cores!
            let built: Vec<Result<(usize, BaseBranchData), String>> = missing
                .par_iter()
                .map(|&bid| {
                    self.export_branch_native(&ctx, bid, assume_minimal)
                        .map(|bd| (bid, bd))
                })
                .collect();
            let mut guard = self.loaded.write().map_err(|e| e.to_string())?;
            for item in built {
                let (bid, bd) = item?;
                guard.insert((target_id.to_string(), bid, assume_minimal), Arc::new(bd));
            }
        }
        for &bid in branch_ids {
            let _ = self.get(target_id, bid, assume_minimal)?;
        }
        Ok(())
    }

    pub fn get(
        &self,
        target_id: &str,
        branch_id: usize,
        assume_minimal: bool,
    ) -> Result<Arc<BaseBranchData>, String> {
        let key = (target_id.to_string(), branch_id, assume_minimal);
        {
            let guard = self.loaded.read().map_err(|e| e.to_string())?;
            if let Some(d) = guard.get(&key) {
                return Ok(Arc::clone(d));
            }
        }
        let mut guard = self.loaded.write().map_err(|e| e.to_string())?;
        if let Some(d) = guard.get(&key) {
            return Ok(Arc::clone(d));
        }
        let am = usize::from(assume_minimal);
        let stem = format!("{target_id}_b{branch_id:03}_m{am}");
        let data = if self.in_memory_only {
            let ctx = self.target_context(target_id)?;
            Arc::new(self.export_branch_native(&ctx, branch_id, assume_minimal)?)
        } else {
            let body_path = self.base_cache_dir.join(format!("{stem}.body"));
            let meta_path = self.base_cache_dir.join(format!("{stem}.meta.json"));
            if body_path.exists() && meta_path.exists() {
                Arc::new(BaseBranchData::load_from_files(&body_path, &meta_path)?)
            } else {
                let ctx = self.target_context(target_id)?;
                Arc::new(self.export_branch_native(&ctx, branch_id, assume_minimal)?)
            }
        };
        if data.meta.target_id != target_id
            || data.meta.branch_id != branch_id
            || data.meta.assume_minimal != assume_minimal
        {
            return Err(format!("Wrong base cache key for {stem}"));
        }
        guard.insert(key, Arc::clone(&data));
        Ok(data)
    }
}

#[cfg(test)]
mod cache_tests {
    use super::*;
    #[test]
    fn concurrent_export_and_template_keys() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .unwrap()
            .parent()
            .unwrap();
        let private = crate::storage::Scratch::new(&std::env::temp_dir()).unwrap();
        let cache = BaseCnfCache::new(
            root.to_owned(),
            private.0.join("specs"),
            private.0.join("base"),
        );
        let tid = "ss2_f2_r6";
        std::thread::scope(|scope| {
            let jobs: Vec<_> = (0..8)
                .map(|_| {
                    scope.spawn(|| {
                        let base = cache.get(tid, 0, true).unwrap();
                        let template = cache
                            .symbolic_contraction(&base, SYMBOLIC_ENCODING)
                            .unwrap();
                        (base, template)
                    })
                })
                .collect();
            let results: Vec<_> = jobs.into_iter().map(|j| j.join().unwrap()).collect();
            let (base, template) = &results[0];
            for (b, t) in &results[1..] {
                assert!(Arc::ptr_eq(b, base) && Arc::ptr_eq(t, template));
            }
            let nonminimal = cache.get(tid, 0, false).unwrap();
            let other = cache.get(tid, 1, true).unwrap();
            let v2 = cache
                .symbolic_contraction(base, SYMBOLIC_V2_ENCODING)
                .unwrap();
            let v3 = cache
                .symbolic_contraction(base, SYMBOLIC_V3_ENCODING)
                .unwrap();
            let auto = cache.symbolic_contraction(base, AUTO_ENCODING).unwrap();
            assert!(!Arc::ptr_eq(&v2, &auto));
            assert!(!Arc::ptr_eq(&v2, &v3));
            assert!(!Arc::ptr_eq(&v3, &auto));
            // Field mismatch must fail cleanly.
            assert!(cache
                .symbolic_contraction(base, F3_SYMBOLIC_ENCODING)
                .is_err());
            for alternative in [
                auto,
                v2,
                v3,
                cache
                    .symbolic_contraction(&nonminimal, SYMBOLIC_ENCODING)
                    .unwrap(),
                cache
                    .symbolic_contraction(&other, SYMBOLIC_ENCODING)
                    .unwrap(),
            ] {
                assert!(!Arc::ptr_eq(template, &alternative));
            }
        });
    }

    #[test]
    fn fallback_and_precedence() {
        let mut spec: LeafSpec = serde_json::from_value(serde_json::json!({
            "target_id":KG3_TARGET,"branch_id":0,"branch_tag":"a"
        }))
        .unwrap();
        assert_eq!(leaf_encoding(&spec, 2, false, ContractionMode::Off), None);
        assert_eq!(
            leaf_encoding(&spec, 2, true, ContractionMode::Auto),
            Some(KG3_ENCODING)
        );
        assert_eq!(
            leaf_encoding(&spec, 2, true, ContractionMode::SymbolicV2),
            Some(KG3_ENCODING)
        );
        assert_eq!(
            leaf_encoding(&spec, 2, true, ContractionMode::SymbolicV3),
            Some(KG3_ENCODING)
        );
        assert_eq!(
            leaf_encoding(&spec, 2, true, ContractionMode::SymbolicV4),
            Some(KG3_ENCODING)
        );
        assert_eq!(leaf_encoding(&spec, 3, false, ContractionMode::Auto), None);
        assert_eq!(
            leaf_encoding(&spec, 3, false, ContractionMode::SymbolicV2),
            None
        );
        assert_eq!(
            leaf_encoding(&spec, 3, false, ContractionMode::SymbolicV3),
            Some(F3_SYMBOLIC_ENCODING)
        );
        assert_eq!(
            leaf_encoding(&spec, 3, false, ContractionMode::SymbolicV4),
            Some(F3_SYMBOLIC_V2_ENCODING)
        );
        assert_eq!(
            leaf_encoding(&spec, 4, false, ContractionMode::SymbolicV3),
            None
        );
        assert_eq!(
            leaf_encoding(&spec, 4, false, ContractionMode::SymbolicV4),
            None
        );
        spec.assume_minimal = false;
        assert_eq!(
            leaf_encoding(&spec, 2, true, ContractionMode::Symbolic),
            Some(SYMBOLIC_ENCODING)
        );
        assert_eq!(
            leaf_encoding(&spec, 2, true, ContractionMode::SymbolicV2),
            Some(SYMBOLIC_V2_ENCODING)
        );
        assert_eq!(
            leaf_encoding(&spec, 2, true, ContractionMode::SymbolicV3),
            Some(SYMBOLIC_V3_ENCODING)
        );
        assert_eq!(
            leaf_encoding(&spec, 2, true, ContractionMode::SymbolicV4),
            Some(SYMBOLIC_V4_ENCODING)
        );
        assert_eq!(
            leaf_encoding(&spec, 2, true, ContractionMode::Auto),
            Some(AUTO_ENCODING)
        );
        assert_eq!(
            leaf_encoding(&spec, 3, true, ContractionMode::SymbolicV3),
            Some(F3_SYMBOLIC_ENCODING)
        );
        assert_eq!(
            leaf_encoding(&spec, 3, true, ContractionMode::SymbolicV4),
            Some(F3_SYMBOLIC_V2_ENCODING)
        );
        spec.is_refutation = true;
        assert_eq!(leaf_encoding(&spec, 2, true, ContractionMode::Auto), None);
        assert_eq!(
            leaf_encoding(&spec, 2, true, ContractionMode::SymbolicV2),
            None
        );
        assert_eq!(
            leaf_encoding(&spec, 2, true, ContractionMode::SymbolicV3),
            None
        );
        assert_eq!(
            leaf_encoding(&spec, 2, true, ContractionMode::SymbolicV4),
            None
        );
        assert_eq!(
            leaf_encoding(&spec, 3, false, ContractionMode::SymbolicV3),
            None
        );
        assert_eq!(
            leaf_encoding(&spec, 3, false, ContractionMode::SymbolicV4),
            None
        );
    }

    #[test]
    fn bcp0_from_base_and_extra_propagates_contraction_clauses() {
        // Base CNF has two unrelated clauses over vars 1..=3.
        let base_body = b"1 2 0\n2 3 0\n";
        let base_only = Bcp0Engine::from_dimacs_body(3, base_body);
        let st_base = base_only.probe(&[1]);
        assert_eq!(st_base.conflict, 0.0);
        assert_eq!(st_base.propagated_count, 1.0);

        // Extra contraction clauses introduce a chain (-1 v 4) and (-4 v -2) and (-2 v 5)
        // including auxiliary variables 4, 5 > base n_vars (3).
        let extra = vec![vec![-1, 4], vec![-4, -2], vec![-2, 5]];
        let with_extra = Bcp0Engine::from_base_and_extra(3, base_body, &extra);
        assert_eq!(with_extra.n_vars, 5);
        assert_eq!(with_extra.base_n_vars, 3);
        // Probing [1] propagates 1 -> 4 -> -2 -> 3 (from base clause 2 3 0)!
        // base_prop_count counts only vars <= 3 (i.e. {1, 2, 3} -> 3.0), while aux vars 4, 5 are excluded.
        let st_extra = with_extra.probe(&[1]);
        assert_eq!(st_extra.conflict, 0.0);
        assert_eq!(st_extra.propagated_count, 3.0);
        assert_eq!(st_extra.vars_left, 0.0);
        // Contradictory extra unit clause (-1 v -3) combined with base cascade causes conflict.
        let with_conflict = Bcp0Engine::from_base_and_extra(
            3,
            base_body,
            &[vec![-1, 4], vec![-4, -2], vec![-1, -3]],
        );
        assert_eq!(with_conflict.probe(&[1]).conflict, 1.0);
    }

    #[test]
    fn symbolic_contraction_bcp0_detects_conflict_and_factor_lookahead_stays_in_base_vars() {
        let base_body = b"1 2 0\n2 3 0\n";
        let meta: BaseBranchMeta = serde_json::from_value(serde_json::json!({
            "target_id": "syn",
            "branch_id": 0,
            "assume_minimal": true,
            "q": 2,
            "core_rank": 1,
            "peel_cost": 0,
            "implied_full_lb_if_unsat": 2,
            "n_vars": 3,
            "n_base_clauses": 2,
            "n_total_branches": 1,
            "layout": {
                "dims_abc": [2, 1, 1],
                "a_vars": [[1, 0, 1], [2, 0, 1]],
                "b_vars": [[3, 0, 1]],
                "c_vars": [],
                "p_range": [0, 0],
                "fallback_cand_vars": [1, 2, 3]
            }
        }))
        .unwrap();
        let bd = BaseBranchData {
            meta,
            body_bytes: base_body.to_vec(),
            body_sha256: String::new(),
            var_info: vec![VarInfo::default(); 4],
            primary_factor_vars: vec![1, 2, 3],
            bcp0: Bcp0Engine::from_dimacs_body(3, base_body),
        };
        let sym = SymbolicContraction {
            n_vars: 5,
            clauses: vec![vec![-1, 4], vec![-4, -2], vec![-1, 5], vec![-5, -3]],
            base_n_vars: 3,
            bcp0: std::sync::OnceLock::new(),
        };
        let tight_bcp0 = sym.bcp0(&bd);
        assert_eq!(tight_bcp0.base_n_vars, 3);
        assert_eq!(tight_bcp0.n_vars, 5);
        // Base alone sees no conflict on [1]; tight contraction sees 1 -> 4 -> -2 -> 3 & 1 -> 5 -> -3!
        assert_eq!(bd.bcp0.probe(&[1]).conflict, 0.0);
        assert_eq!(tight_bcp0.probe(&[1]).conflict, 1.0);
        // Lookahead cubes on tight engine strictly use primary_factor_vars <= base_n_vars
        // and form a valid tautological partition (every assignment hits exactly 1 cube).
        let cubes = tight_bcp0
            .factor_lookahead_cubes(&[], &bd.primary_factor_vars, 2)
            .expect("expected contraction-induced lookahead split");
        assert!(cubes.len() >= 2 && cubes.len() <= 4, "{cubes:?}");
        for c in &cubes {
            for &lit in c {
                let v = lit.unsigned_abs() as usize;
                assert!(v <= bd.meta.n_vars && bd.primary_factor_vars.contains(&v));
            }
        }
        // Check exact partition over vars 1..=3.
        for mask in 0u32..8u32 {
            let val = |v: i32| ((mask >> (v - 1)) & 1) == 1;
            let hits = cubes
                .iter()
                .filter(|c| c.iter().all(|&l| val(l.abs()) == (l > 0)))
                .count();
            assert_eq!(hits, 1, "cubes {cubes:?} not a partition for mask {mask:03b}");
        }
    }

    /// Audit §1.5 regression test: explicit empty clause (`0\n` or ` 0\n`) must immediately set
    /// `base_conflict = true` instead of being silently dropped.
    #[test]
    fn bcp0_detects_explicit_empty_clause() {
        let e1 = Bcp0Engine::from_dimacs_body(3, b"0\n");
        assert!(e1.base_conflict, "Bare empty clause '0\\n' must conflict");
        let e2 = Bcp0Engine::from_dimacs_body(3, b"1 2 0\n 0\n2 3 0\n");
        assert!(e2.base_conflict, "Embedded empty clause ' 0\\n' must conflict");
        assert_eq!(e2.probe(&[1]).conflict, 1.0);
    }

    /// Audit §1.5 / H6 regression test: clause of length 65536 (or 65535) returns Err instead
    /// of silently truncating to u16 (which wrapped 65536 -> 0 and 65535 -> SAT sentinel).
    #[test]
    fn bcp0_rejects_clause_len_ge_65535() {
        let big: Vec<i32> = (1..=65536).collect();
        let err = Bcp0Engine::try_from_raw_clauses(65536, 65536, vec![big])
            .err()
            .expect("Clause length >= 65535 MUST fail");
        assert!(err.contains("exceeds u16::MAX - 1"), "unexpected err: {err}");
    }

    /// Audit H6 regression test: BCP0 DIMACS parser rejects unterminated clauses and control bytes,
    /// deduplicates repeated literals, and `try_probe` rejects invalid/out-of-range assumptions.
    #[test]
    fn h6_bcp0_parser_and_probe_return_errors() {
        assert!(
            Bcp0Engine::try_from_dimacs_body(3, b"1 2").is_err(),
            "Unterminated non-empty DIMACS clause must return Err"
        );
        assert!(
            Bcp0Engine::try_from_dimacs_body(3, b"1\x012 0\n").is_err(),
            "Non-whitespace control byte must return Err"
        );
        // Duplicate literals in a clause must be deduplicated so unit detection works cleanly.
        let eng = Bcp0Engine::try_from_dimacs_body(3, b"1 1 0\n-1 2 2 0\n").unwrap();
        assert_eq!(eng.base_assign[1], 1);
        assert_eq!(eng.base_assign[2], 1);
        assert!(eng.try_probe(&[0]).is_err());
        assert!(eng.try_probe(&[i32::MIN]).is_err());
        assert!(eng.try_probe(&[4]).is_err());
        assert!(eng.try_probe(&[3]).is_ok());

        // Round-2 H6: tautology prefix must NOT skip validating trailing literals in the clause.
        assert!(
            Bcp0Engine::try_from_raw_clauses(3, 3, vec![vec![1, -1, 99]]).is_err(),
            "Out-of-range literal after tautological pair must be rejected"
        );
        assert!(
            Bcp0Engine::try_from_raw_clauses(3, 3, vec![vec![1, -1, 0]]).is_err(),
            "Zero literal after tautological pair must be rejected"
        );
        assert!(
            Bcp0Engine::try_from_raw_clauses(3, 3, vec![vec![1, -1, i32::MIN]]).is_err(),
            "i32::MIN literal after tautological pair must be rejected"
        );

        // Round-2 H6: lookahead cubers must return Err (not silently skip) on illegal assumptions.
        let eng2 = Bcp0Engine::try_from_raw_clauses(4, 4, vec![vec![1, 2], vec![-1, 3]]).unwrap();
        assert!(eng2.try_factor_lookahead_cubes(&[0], &[1, 2, 3], 2).is_err());
        assert!(eng2.try_factor_lookahead_cubes(&[i32::MIN], &[1, 2, 3], 2).is_err());
        assert!(eng2.try_factor_lookahead_cubes(&[99], &[1, 2, 3], 2).is_err());
        assert!(eng2.try_factor_lookahead_2ply_cubes(&[0], &[1, 2, 3], 2).is_err());
        assert!(eng2.try_factor_lookahead_2ply_cubes(&[99], &[1, 2, 3], 2).is_err());
    }

    /// Audit §1.5 regression test: base DIMACS body missing canonical trailing newline must be rejected.
    #[test]
    fn base_branch_rejects_missing_trailing_newline() {
        let meta: BaseBranchMeta = serde_json::from_value(serde_json::json!({
            "target_id": "syn",
            "branch_id": 0,
            "assume_minimal": true,
            "q": 2,
            "core_rank": 1,
            "peel_cost": 0,
            "implied_full_lb_if_unsat": 2,
            "n_vars": 3,
            "n_base_clauses": 1,
            "n_total_branches": 1,
            "layout": {
                "dims_abc": [1, 1, 1],
                "a_vars": [[1, 0, 1]],
                "b_vars": [[2, 0, 1]],
                "c_vars": [[3, 0, 1]],
                "p_range": [0, 0],
                "fallback_cand_vars": []
            }
        }))
        .unwrap();
        let err = BaseBranchData::from_parts(meta.clone(), b"1 2 0".to_vec())
            .err()
            .expect("Missing trailing newline MUST fail");
        assert!(err.contains("trailing newline"), "unexpected err: {err}");
        let ok = BaseBranchData::from_parts(meta, b"1 2 0\n".to_vec());
        assert!(ok.is_ok());
    }
}
