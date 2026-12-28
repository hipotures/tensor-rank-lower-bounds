//! Pure-Rust Base Tensor-Rank SAT Encoders (`F_2` and `F_3`), Verified Quine-McCluskey
//! Ternary Gate Tables, and Independent SAT Witness Decoder/Verifier.
//!
//! Zero Python dependencies — exact clause-for-clause, variable-for-variable port of
//! `code/sat_tensor_rank.py` (`encode_f2_rank`, `encode_f3_rank`, `decode_factors`,
//! `verify_decomposition`).

use crate::tensor::{canonical_mode_perm, permute_tensor, IntTensor, Mat, TargetContext};
use crate::types::{atomic_write_json, BaseBranchMeta, VarLayout};
use serde_json::json;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::path::{Path, PathBuf};
use std::sync::OnceLock;

// ---------------------------------------------------------------------------
// Exact Quine-McCluskey Minimizer & Exhaustively Checked F_3 Gate Tables
// ---------------------------------------------------------------------------

pub fn decode_f3(nz: u8, neg: u8) -> Option<u8> {
    match (nz, neg) {
        (0, 0) => Some(0),
        (1, 0) => Some(1),
        (1, 1) => Some(2),
        _ => None, // illegal (0, 1)
    }
}

/// Given `n_vars <= 6` and bitmasks of forbidden assignments (bit `i` = value of var `i`),
/// compute a short exact CNF (prime-implicate cover) forbidding exactly those assignments.
/// Self-verifies across all `2^n_vars` bit patterns before returning.
pub fn quine_mccluskey_clauses(n_vars: usize, forbidden_assignments: &[u8]) -> Vec<Vec<i32>> {
    assert!(n_vars <= 6);
    let mut current: BTreeSet<(u8, u8)> = forbidden_assignments.iter().map(|&m| (m, 0u8)).collect();
    let mut primes: BTreeSet<(u8, u8)> = BTreeSet::new();

    while !current.is_empty() {
        let mut used: BTreeSet<(u8, u8)> = BTreeSet::new();
        let mut nxt: BTreeSet<(u8, u8)> = BTreeSet::new();
        let mut by_dc: BTreeMap<u8, Vec<u8>> = BTreeMap::new();
        for &(v, dc) in &current {
            by_dc.entry(dc).or_default().push(v);
        }
        for (dc, vals) in &by_dc {
            let val_set: BTreeSet<u8> = vals.iter().copied().collect();
            for &v in vals {
                for bit in 0..n_vars {
                    let mask = 1u8 << bit;
                    if (dc & mask) != 0 {
                        continue;
                    }
                    let v2 = v ^ mask;
                    if val_set.contains(&v2) {
                        used.insert((v, *dc));
                        used.insert((v2, *dc));
                        nxt.insert((v & !mask, dc | mask));
                    }
                }
            }
        }
        for item in &current {
            if !used.contains(item) {
                primes.insert(*item);
            }
        }
        current = nxt;
    }

    let mut uncovered: BTreeSet<u8> = forbidden_assignments.iter().copied().collect();
    let mut sorted_primes: Vec<(u8, u8)> = primes.into_iter().collect();
    sorted_primes.sort_by(|a, b| {
        b.1.count_ones()
            .cmp(&a.1.count_ones())
            .then_with(|| a.0.cmp(&b.0))
            .then_with(|| a.1.cmp(&b.1))
    });

    let mut prime_list: Vec<(u8, u8, BTreeSet<u8>)> = Vec::new();
    for (v, dc) in sorted_primes {
        let cov: BTreeSet<u8> = uncovered
            .iter()
            .copied()
            .filter(|&m| (m & !dc) == (v & !dc))
            .collect();
        if !cov.is_empty() {
            prime_list.push((v, dc, cov));
        }
    }

    let mut chosen: Vec<(u8, u8)> = Vec::new();
    while !uncovered.is_empty() {
        // Match Python max() tie-breaking (first maximum in `prime_list`)
        let mut best_idx = 0usize;
        let mut best_gain = 0usize;
        for (idx, (_, _, cov)) in prime_list.iter().enumerate() {
            let gain = cov.intersection(&uncovered).count();
            if gain > best_gain {
                best_gain = gain;
                best_idx = idx;
            }
        }
        let (v, dc, ref cov) = prime_list[best_idx];
        chosen.push((v, dc));
        for m in cov {
            uncovered.remove(m);
        }
    }

    let mut clauses: Vec<Vec<i32>> = Vec::with_capacity(chosen.len());
    for (v, dc) in chosen {
        let mut cl = Vec::with_capacity(n_vars);
        for i in 0..n_vars {
            if (dc & (1u8 << i)) != 0 {
                continue;
            }
            let lit = (i + 1) as i32;
            cl.push(if (v & (1u8 << i)) != 0 { -lit } else { lit });
        }
        clauses.push(cl);
    }

    // Zero-trust self-verification over all 2^n_vars assignments
    let forb_set: BTreeSet<u8> = forbidden_assignments.iter().copied().collect();
    for m in 0u8..(1u8 << n_vars) {
        let sat = clauses.iter().all(|cl| {
            cl.iter().any(|&lit| {
                let idx = (lit.unsigned_abs() - 1) as usize;
                let bit = (m >> idx) & 1;
                (lit > 0 && bit == 1) || (lit < 0 && bit == 0)
            })
        });
        assert_eq!(
            sat,
            !forb_set.contains(&m),
            "QM self-verification failed at mask {m}"
        );
    }
    clauses
}

pub struct F3GateTables {
    pub add2: Vec<Vec<i32>>,
    pub sub2: Vec<Vec<i32>>,
    pub eq2: [Vec<Vec<i32>>; 3],
    pub eq3: [Vec<Vec<i32>>; 3],
    pub nz2_add: Vec<Vec<i32>>,
    pub nz2_sub: Vec<Vec<i32>>,
    pub mul_eq: Vec<Vec<i32>>,
}

static F3_GATE_TABLES: OnceLock<F3GateTables> = OnceLock::new();

pub fn f3_gate_tables() -> &'static F3GateTables {
    F3_GATE_TABLES.get_or_init(|| {
        let build_bin_op = |is_sub: bool| -> Vec<Vec<i32>> {
            let mut forb = Vec::new();
            for m in 0u8..64 {
                let (Some(vx), Some(vy)) = (
                    decode_f3((m >> 0) & 1, (m >> 1) & 1),
                    decode_f3((m >> 2) & 1, (m >> 3) & 1),
                ) else {
                    continue;
                };
                let vs = decode_f3((m >> 4) & 1, (m >> 5) & 1);
                let want = if is_sub {
                    (vx + 3 - vy) % 3
                } else {
                    (vx + vy) % 3
                };
                if vs != Some(want) {
                    forb.push(m);
                }
            }
            quine_mccluskey_clauses(6, &forb)
        };

        let build_eq2 = |target: u8| -> Vec<Vec<i32>> {
            let mut forb = Vec::new();
            for m in 0u8..16 {
                let (Some(vx), Some(vy)) = (
                    decode_f3((m >> 0) & 1, (m >> 1) & 1),
                    decode_f3((m >> 2) & 1, (m >> 3) & 1),
                ) else {
                    continue;
                };
                if (vx + vy) % 3 != target {
                    forb.push(m);
                }
            }
            quine_mccluskey_clauses(4, &forb)
        };

        let build_eq3 = |target: u8| -> Vec<Vec<i32>> {
            let mut forb = Vec::new();
            for m in 0u8..64 {
                let (Some(vx), Some(vy), Some(vz)) = (
                    decode_f3((m >> 0) & 1, (m >> 1) & 1),
                    decode_f3((m >> 2) & 1, (m >> 3) & 1),
                    decode_f3((m >> 4) & 1, (m >> 5) & 1),
                ) else {
                    continue;
                };
                if (vx + vy + vz) % 3 != target {
                    forb.push(m);
                }
            }
            quine_mccluskey_clauses(6, &forb)
        };

        let build_nz2 = |is_sub: bool| -> Vec<Vec<i32>> {
            let mut forb = Vec::new();
            for m in 0u8..32 {
                let (Some(vx), Some(vy)) = (
                    decode_f3((m >> 0) & 1, (m >> 1) & 1),
                    decode_f3((m >> 2) & 1, (m >> 3) & 1),
                ) else {
                    continue;
                };
                let vz = (m >> 4) & 1;
                let res = if is_sub {
                    (vx + 3 - vy) % 3
                } else {
                    (vx + vy) % 3
                };
                if vz != u8::from(res != 0) {
                    forb.push(m);
                }
            }
            quine_mccluskey_clauses(5, &forb)
        };

        let mut forb_mul = Vec::new();
        for m in 0u8..64 {
            let (Some(vf), Some(vv)) = (
                decode_f3((m >> 0) & 1, (m >> 1) & 1),
                decode_f3((m >> 2) & 1, (m >> 3) & 1),
            ) else {
                continue;
            };
            let vp = decode_f3((m >> 4) & 1, (m >> 5) & 1);
            if vp != Some((vf * vv) % 3) {
                forb_mul.push(m);
            }
        }
        let mul_eq = quine_mccluskey_clauses(6, &forb_mul);

        F3GateTables {
            add2: build_bin_op(false),
            sub2: build_bin_op(true),
            eq2: [build_eq2(0), build_eq2(1), build_eq2(2)],
            eq3: [build_eq3(0), build_eq3(1), build_eq3(2)],
            nz2_add: build_nz2(false),
            nz2_sub: build_nz2(true),
            mul_eq,
        }
    })
}

// ---------------------------------------------------------------------------
// CNF Builder & Base F_2 / F_3 Tensor-Rank Encoders
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
pub struct CnfBuilder {
    pub n_vars: usize,
    pub clauses: Vec<Vec<i32>>,
}

impl CnfBuilder {
    pub fn new() -> Self {
        Self {
            n_vars: 0,
            clauses: Vec::new(),
        }
    }

    pub fn with_start_vars(n_vars: usize) -> Self {
        Self {
            n_vars,
            clauses: Vec::new(),
        }
    }

    #[inline]
    pub fn try_new_var(&mut self) -> Result<i32, String> {
        let next = self
            .n_vars
            .checked_add(1)
            .ok_or_else(|| "CNF variable count overflow".to_string())?;
        let id = i32::try_from(next)
            .map_err(|_| format!("CNF variable ID {next} exceeds i32::MAX"))?;
        self.n_vars = next;
        Ok(id)
    }

    #[inline]
    pub fn new_var(&mut self) -> i32 {
        self.try_new_var().expect("CNF variable ID overflow")
    }

    #[inline]
    pub fn add(&mut self, cl: Vec<i32>) {
        self.clauses.push(cl);
    }

    pub fn add_and(&mut self, y: i32, x1: i32, x2: i32) {
        self.clauses.push(vec![-y, x1]);
        self.clauses.push(vec![-y, x2]);
        self.clauses.push(vec![y, -x1, -x2]);
    }

    pub fn try_add_xor_const(&mut self, lits: &[i32], target: u8) -> Result<(), String> {
        let mut cur = lits.to_vec();
        let target = target & 1;
        while cur.len() > 4 {
            let mut nxt = Vec::with_capacity((cur.len() + 2) / 3);
            let mut i = 0;
            while i + 3 <= cur.len() {
                let y = self.try_new_var()?;
                self.add_small_xor(&[cur[i], cur[i + 1], cur[i + 2], y], 0);
                nxt.push(y);
                i += 3;
            }
            while i < cur.len() {
                nxt.push(cur[i]);
                i += 1;
            }
            cur = nxt;
        }
        self.add_small_xor(&cur, target);
        Ok(())
    }

    fn add_small_xor(&mut self, lits: &[i32], target: u8) {
        let k = lits.len();
        if k == 0 {
            if target == 1 {
                self.clauses.push(Vec::new());
            }
            return;
        }
        for mask in 0usize..(1usize << k) {
            if ((mask.count_ones() as u8) & 1) != target {
                let cl: Vec<i32> = (0..k)
                    .map(|i| if (mask & (1 << i)) != 0 { -lits[i] } else { lits[i] })
                    .collect();
                self.clauses.push(cl);
            }
        }
    }

    pub fn try_add_lex(&mut self, xs: &[i32], ys: &[i32], strict: bool) -> Result<(), String> {
        let k = xs.len();
        if ys.len() != k || k == 0 {
            return Err(format!(
                "Invalid lex comparison lengths: xs={}, ys={}",
                xs.len(),
                ys.len()
            ));
        }
        if k == 1 {
            if strict {
                self.add(vec![-xs[0]]);
                self.add(vec![ys[0]]);
            } else {
                self.add(vec![-xs[0], ys[0]]);
            }
            return Ok(());
        }
        self.add(vec![-xs[0], ys[0]]);
        let mut prev_eq = self.try_new_var()?;
        self.add(vec![-xs[0], -ys[0], prev_eq]);
        self.add(vec![xs[0], ys[0], prev_eq]);
        for i in 1..(k - 1) {
            self.add(vec![-prev_eq, -xs[i], ys[i]]);
            let nxt_eq = self.try_new_var()?;
            self.add(vec![-prev_eq, -xs[i], -ys[i], nxt_eq]);
            self.add(vec![-prev_eq, xs[i], ys[i], nxt_eq]);
            prev_eq = nxt_eq;
        }
        if strict {
            self.add(vec![-prev_eq, -xs[k - 1]]);
            self.add(vec![-prev_eq, ys[k - 1]]);
        } else {
            self.add(vec![-prev_eq, -xs[k - 1], ys[k - 1]]);
        }
        Ok(())
    }

    pub fn add_table(&mut self, vars_list: &[i32], table: &[Vec<i32>]) {
        for cl in table {
            let mapped: Vec<i32> = cl
                .iter()
                .map(|&lit| {
                    if lit > 0 {
                        vars_list[(lit - 1) as usize]
                    } else {
                        -vars_list[(-lit - 1) as usize]
                    }
                })
                .collect();
            self.clauses.push(mapped);
        }
    }

    pub fn to_dimacs_body_bytes(&self) -> Vec<u8> {
        use std::fmt::Write as _;
        let mut out = String::with_capacity(self.clauses.len() * 20);
        for cl in &self.clauses {
            for (i, &lit) in cl.iter().enumerate() {
                if i > 0 {
                    out.push(' ');
                }
                let _ = write!(out, "{lit}");
            }
            if !cl.is_empty() {
                out.push(' ');
            }
            out.push_str("0\n");
        }
        out.into_bytes()
    }
}

#[derive(Debug, Clone)]
pub enum FactorVars {
    F2 {
        a: Vec<Vec<i32>>,
        b: Vec<Vec<i32>>,
        c: Vec<Vec<i32>>,
    },
    F3 {
        a: Vec<Vec<(i32, i32)>>,
        b: Vec<Vec<(i32, i32)>>,
        c: Vec<Vec<(i32, i32)>>,
    },
}

#[derive(Debug, Clone)]
pub struct EncodedInstance {
    pub q: u32,
    pub rank: usize,
    pub perm: [usize; 3],
    pub dims_abc: [usize; 3],
    pub cnf: CnfBuilder,
    pub vars: FactorVars,
    pub f2_order: Option<(bool, usize, Option<Vec<i64>>)>,
}

pub fn try_encode_f2_rank(
    tc: &IntTensor,
    rank: usize,
    assume_minimal: bool,
    fixed_a0: Option<&[i64]>,
    fixed_b0: Option<&[i64]>,
    forbidden_a_vecs: &[Vec<i64>],
    forbidden_b_vecs: &[Vec<i64>],
    lex_start_col: usize,
    mode_perm: Option<[usize; 3]>,
) -> Result<EncodedInstance, String> {
    let perm = mode_perm.unwrap_or_else(|| canonical_mode_perm(tc.dims));
    let tp = permute_tensor(tc, perm);
    let [d_a, d_b, d_c] = tp.dims;
    check_encoded_var_budget(2, [d_a, d_b, d_c], rank, lex_start_col)?;
    let mut cnf = CnfBuilder::new();

    let mut a_vars = Vec::with_capacity(d_a);
    for _ in 0..d_a {
        let mut row = Vec::with_capacity(rank);
        for _ in 0..rank {
            row.push(cnf.try_new_var()?);
        }
        a_vars.push(row);
    }
    let mut b_vars = Vec::with_capacity(d_b);
    for _ in 0..d_b {
        let mut row = Vec::with_capacity(rank);
        for _ in 0..rank {
            row.push(cnf.try_new_var()?);
        }
        b_vars.push(row);
    }
    let mut c_vars = Vec::with_capacity(d_c);
    for _ in 0..d_c {
        let mut row = Vec::with_capacity(rank);
        for _ in 0..rank {
            row.push(cnf.try_new_var()?);
        }
        c_vars.push(row);
    }

    let mut p_vars = vec![vec![vec![0i32; rank]; d_b]; d_a];
    for a in 0..d_a {
        for b in 0..d_b {
            for m in 0..rank {
                p_vars[a][b][m] = cnf.try_new_var()?;
            }
        }
    }
    for a in 0..d_a {
        for b in 0..d_b {
            for m in 0..rank {
                cnf.add_and(p_vars[a][b][m], a_vars[a][m], b_vars[b][m]);
            }
        }
    }

    for a in 0..d_a {
        for b in 0..d_b {
            for c in 0..d_c {
                let target = (tp.entries.get(&(a, b, c)).copied().unwrap_or(0) & 1) as u8;
                let mut zs = Vec::with_capacity(rank);
                for m in 0..rank {
                    let z = cnf.try_new_var()?;
                    cnf.add_and(z, p_vars[a][b][m], c_vars[c][m]);
                    zs.push(z);
                }
                cnf.try_add_xor_const(&zs, target)?;
            }
        }
    }

    if assume_minimal {
        for m in 0..rank {
            cnf.add((0..d_a).map(|a| a_vars[a][m]).collect());
            cnf.add((0..d_b).map(|b| b_vars[b][m]).collect());
            cnf.add((0..d_c).map(|c| c_vars[c][m]).collect());
        }
    }

    if let Some(fa0) = fixed_a0 {
        if fa0.len() != d_a || lex_start_col < 1 {
            return Err("Invalid fixed_a0 dimensions or lex_start_col for F2 encoding".into());
        }
        for (a, &val) in fa0.iter().enumerate() {
            cnf.add(vec![if (val & 1) != 0 {
                a_vars[a][0]
            } else {
                -a_vars[a][0]
            }]);
        }
    }
    if let Some(fb0) = fixed_b0 {
        if fb0.len() != d_b || lex_start_col < 1 {
            return Err("Invalid fixed_b0 dimensions or lex_start_col for F2 encoding".into());
        }
        for (b, &val) in fb0.iter().enumerate() {
            cnf.add(vec![if (val & 1) != 0 {
                b_vars[b][0]
            } else {
                -b_vars[b][0]
            }]);
        }
    }
    for vec in forbidden_a_vecs {
        if vec.len() != d_a {
            return Err("Invalid forbidden_a_vec length for F2 encoding".into());
        }
        for m in 1..rank {
            cnf.add(
                (0..d_a)
                    .map(|a| if (vec[a] & 1) != 0 { -a_vars[a][m] } else { a_vars[a][m] })
                    .collect(),
            );
        }
    }
    for vec in forbidden_b_vecs {
        if vec.len() != d_b {
            return Err("Invalid forbidden_b_vec length for F2 encoding".into());
        }
        for m in 0..rank {
            cnf.add(
                (0..d_b)
                    .map(|b| if (vec[b] & 1) != 0 { -b_vars[b][m] } else { b_vars[b][m] })
                    .collect(),
            );
        }
    }

    for m in lex_start_col..rank.saturating_sub(1) {
        let mut xs = Vec::with_capacity(d_a + d_b);
        let mut ys = Vec::with_capacity(d_a + d_b);
        for a in 0..d_a {
            xs.push(a_vars[a][m]);
            ys.push(a_vars[a][m + 1]);
        }
        for b in 0..d_b {
            xs.push(b_vars[b][m]);
            ys.push(b_vars[b][m + 1]);
        }
        cnf.try_add_lex(&xs, &ys, assume_minimal)?;
    }

    Ok(EncodedInstance {
        q: 2,
        rank,
        perm,
        dims_abc: [d_a, d_b, d_c],
        cnf,
        vars: FactorVars::F2 {
            a: a_vars,
            b: b_vars,
            c: c_vars,
        },
        f2_order: Some((assume_minimal, lex_start_col, fixed_a0.map(|v| v.to_vec()))),
    })
}

#[cfg(test)]
pub fn encode_f2_rank(
    tc: &IntTensor,
    rank: usize,
    assume_minimal: bool,
    fixed_a0: Option<&[i64]>,
    fixed_b0: Option<&[i64]>,
    forbidden_a_vecs: &[Vec<i64>],
    forbidden_b_vecs: &[Vec<i64>],
    lex_start_col: usize,
    mode_perm: Option<[usize; 3]>,
) -> EncodedInstance {
    try_encode_f2_rank(
        tc,
        rank,
        assume_minimal,
        fixed_a0,
        fixed_b0,
        forbidden_a_vecs,
        forbidden_b_vecs,
        lex_start_col,
        mode_perm,
    )
    .expect("encode_f2_rank failed")
}

pub fn try_encode_f3_rank(
    tc: &IntTensor,
    rank: usize,
    assume_minimal: bool,
    fixed_a0: Option<&[i64]>,
    fixed_b0: Option<&[i64]>,
    forbidden_a_vecs: &[Vec<i64>],
    forbidden_b_vecs: &[Vec<i64>],
    lex_start_col: usize,
    mode_perm: Option<[usize; 3]>,
) -> Result<EncodedInstance, String> {
    let perm = mode_perm.unwrap_or_else(|| canonical_mode_perm(tc.dims));
    let tp = permute_tensor(tc, perm);
    let [d_a, d_b, d_c] = tp.dims;
    check_encoded_var_budget(3, [d_a, d_b, d_c], rank, lex_start_col)?;
    let gates = f3_gate_tables();
    let mut cnf = CnfBuilder::new();

    let new_f3_var = |cnf: &mut CnfBuilder| -> Result<(i32, i32), String> {
        let nz = cnf.try_new_var()?;
        let neg = cnf.try_new_var()?;
        cnf.add(vec![nz, -neg]);
        Ok((nz, neg))
    };

    let add_f3_mul =
        |cnf: &mut CnfBuilder, x: (i32, i32), y: (i32, i32)| -> Result<(i32, i32), String> {
            let (x_nz, x_neg) = x;
            let (y_nz, y_neg) = y;
            let p_nz = cnf.try_new_var()?;
            let p_neg = cnf.try_new_var()?;
            cnf.add_and(p_nz, x_nz, y_nz);
            cnf.add(vec![-p_neg, p_nz]);
            cnf.add(vec![-p_nz, -x_neg, -y_neg, -p_neg]);
            cnf.add(vec![-p_nz, x_neg, y_neg, -p_neg]);
            cnf.add(vec![-p_nz, -x_neg, y_neg, p_neg]);
            cnf.add(vec![-p_nz, x_neg, -y_neg, p_neg]);
            Ok((p_nz, p_neg))
        };

    let add_f3_sum_const =
        |cnf: &mut CnfBuilder, terms: &[(i32, i32)], target: usize| -> Result<(), String> {
            let target = target % 3;
            let mut cur = terms.to_vec();
            while cur.len() > 3 {
                let mut nxt = Vec::with_capacity((cur.len() + 1) / 2);
                let mut i = 0;
                while i + 2 <= cur.len() {
                    let x = cur[i];
                    let y = cur[i + 1];
                    let s_nz = cnf.try_new_var()?;
                    let s_neg = cnf.try_new_var()?;
                    cnf.add_table(&[x.0, x.1, y.0, y.1, s_nz, s_neg], &gates.add2);
                    nxt.push((s_nz, s_neg));
                    i += 2;
                }
                if i < cur.len() {
                    nxt.push(cur[i]);
                }
                cur = nxt;
            }
            match cur.len() {
                1 => {
                    let (nz, neg) = cur[0];
                    if target == 0 {
                        cnf.add(vec![-nz]);
                        cnf.add(vec![-neg]);
                    } else if target == 1 {
                        cnf.add(vec![nz]);
                        cnf.add(vec![-neg]);
                    } else {
                        cnf.add(vec![nz]);
                        cnf.add(vec![neg]);
                    }
                }
                2 => {
                    let (x, y) = (cur[0], cur[1]);
                    cnf.add_table(&[x.0, x.1, y.0, y.1], &gates.eq2[target]);
                }
                3 => {
                    let (x, y, z) = (cur[0], cur[1], cur[2]);
                    cnf.add_table(&[x.0, x.1, y.0, y.1, z.0, z.1], &gates.eq3[target]);
                }
                _ => {}
            }
            Ok(())
        };

    let add_proj_norm = |cnf: &mut CnfBuilder, vec: &[(i32, i32)]| -> Result<(), String> {
        let d = vec.len();
        if d == 0 {
            return Ok(());
        }
        cnf.add(vec![-vec[0].1]);
        if d == 1 {
            return Ok(());
        }
        let mut prev_z = -vec[0].0;
        for i in 1..d {
            cnf.add(vec![-prev_z, -vec[i].1]);
            if i < d - 1 {
                let nxt_z = cnf.try_new_var()?;
                cnf.add(vec![-prev_z, vec[i].0, nxt_z]);
                prev_z = nxt_z;
            }
        }
        Ok(())
    };

    let mut a_vars = Vec::with_capacity(d_a);
    for _ in 0..d_a {
        let mut row = Vec::with_capacity(rank);
        for _ in 0..rank {
            row.push(new_f3_var(&mut cnf)?);
        }
        a_vars.push(row);
    }
    let mut b_vars = Vec::with_capacity(d_b);
    for _ in 0..d_b {
        let mut row = Vec::with_capacity(rank);
        for _ in 0..rank {
            row.push(new_f3_var(&mut cnf)?);
        }
        b_vars.push(row);
    }
    let mut c_vars = Vec::with_capacity(d_c);
    for _ in 0..d_c {
        let mut row = Vec::with_capacity(rank);
        for _ in 0..rank {
            row.push(new_f3_var(&mut cnf)?);
        }
        c_vars.push(row);
    }

    for m in 0..rank {
        let col_a: Vec<(i32, i32)> = (0..d_a).map(|a| a_vars[a][m]).collect();
        let col_b: Vec<(i32, i32)> = (0..d_b).map(|b| b_vars[b][m]).collect();
        add_proj_norm(&mut cnf, &col_a)?;
        add_proj_norm(&mut cnf, &col_b)?;
    }

    let mut p_vars = vec![vec![vec![(0i32, 0i32); rank]; d_b]; d_a];
    for a in 0..d_a {
        for b in 0..d_b {
            for m in 0..rank {
                p_vars[a][b][m] = add_f3_mul(&mut cnf, a_vars[a][m], b_vars[b][m])?;
            }
        }
    }

    for a in 0..d_a {
        for b in 0..d_b {
            for c in 0..d_c {
                let target = tp
                    .entries
                    .get(&(a, b, c))
                    .copied()
                    .unwrap_or(0)
                    .rem_euclid(3) as usize;
                let mut zs = Vec::with_capacity(rank);
                for m in 0..rank {
                    zs.push(add_f3_mul(&mut cnf, p_vars[a][b][m], c_vars[c][m])?);
                }
                add_f3_sum_const(&mut cnf, &zs, target)?;
            }
        }
    }

    if assume_minimal {
        for m in 0..rank {
            cnf.add((0..d_a).map(|a| a_vars[a][m].0).collect());
            cnf.add((0..d_b).map(|b| b_vars[b][m].0).collect());
            cnf.add((0..d_c).map(|c| c_vars[c][m].0).collect());
        }
    }

    let fix_f3_vec = |cnf: &mut CnfBuilder, col_vars: &[(i32, i32)], vec: &[i64]| {
        for (&(nz, neg), &val) in col_vars.iter().zip(vec.iter()) {
            match val.rem_euclid(3) {
                0 => {
                    cnf.add(vec![-nz]);
                    cnf.add(vec![-neg]);
                }
                1 => {
                    cnf.add(vec![nz]);
                    cnf.add(vec![-neg]);
                }
                _ => {
                    cnf.add(vec![nz]);
                    cnf.add(vec![neg]);
                }
            }
        }
    };

    let forbid_f3_vec = |cnf: &mut CnfBuilder, col_vars: &[(i32, i32)], vec: &[i64]| {
        let mut cl = Vec::with_capacity(col_vars.len() * 2);
        for (&(nz, neg), &val) in col_vars.iter().zip(vec.iter()) {
            match val.rem_euclid(3) {
                0 => cl.push(nz),
                1 => {
                    cl.push(-nz);
                    cl.push(neg);
                }
                _ => {
                    cl.push(-nz);
                    cl.push(-neg);
                }
            }
        }
        cnf.add(cl);
    };

    if let Some(fa0) = fixed_a0 {
        if fa0.len() != d_a || lex_start_col < 1 {
            return Err("Invalid fixed_a0 dimensions or lex_start_col for F3 encoding".into());
        }
        let col_a: Vec<(i32, i32)> = (0..d_a).map(|a| a_vars[a][0]).collect();
        fix_f3_vec(&mut cnf, &col_a, fa0);
    }
    if let Some(fb0) = fixed_b0 {
        if fb0.len() != d_b || lex_start_col < 1 {
            return Err("Invalid fixed_b0 dimensions or lex_start_col for F3 encoding".into());
        }
        let col_b: Vec<(i32, i32)> = (0..d_b).map(|b| b_vars[b][0]).collect();
        fix_f3_vec(&mut cnf, &col_b, fb0);
    }
    for vec in forbidden_a_vecs {
        if vec.len() != d_a {
            return Err("Invalid forbidden_a_vec length for F3 encoding".into());
        }
        for m in 1..rank {
            let col_a: Vec<(i32, i32)> = (0..d_a).map(|a| a_vars[a][m]).collect();
            forbid_f3_vec(&mut cnf, &col_a, vec);
        }
    }
    for vec in forbidden_b_vecs {
        if vec.len() != d_b {
            return Err("Invalid forbidden_b_vec length for F3 encoding".into());
        }
        for m in 0..rank {
            let col_b: Vec<(i32, i32)> = (0..d_b).map(|b| b_vars[b][m]).collect();
            forbid_f3_vec(&mut cnf, &col_b, vec);
        }
    }

    for m in lex_start_col..rank.saturating_sub(1) {
        let mut xs = Vec::with_capacity(2 * (d_a + d_b));
        let mut ys = Vec::with_capacity(2 * (d_a + d_b));
        for a in 0..d_a {
            xs.push(a_vars[a][m].0);
            xs.push(a_vars[a][m].1);
            ys.push(a_vars[a][m + 1].0);
            ys.push(a_vars[a][m + 1].1);
        }
        for b in 0..d_b {
            xs.push(b_vars[b][m].0);
            xs.push(b_vars[b][m].1);
            ys.push(b_vars[b][m + 1].0);
            ys.push(b_vars[b][m + 1].1);
        }
        cnf.try_add_lex(&xs, &ys, assume_minimal)?;
    }

    Ok(EncodedInstance {
        q: 3,
        rank,
        perm,
        dims_abc: [d_a, d_b, d_c],
        cnf,
        vars: FactorVars::F3 {
            a: a_vars,
            b: b_vars,
            c: c_vars,
        },
        f2_order: None,
    })
}

#[cfg(test)]
pub fn encode_f3_rank(
    tc: &IntTensor,
    rank: usize,
    assume_minimal: bool,
    fixed_a0: Option<&[i64]>,
    fixed_b0: Option<&[i64]>,
    forbidden_a_vecs: &[Vec<i64>],
    forbidden_b_vecs: &[Vec<i64>],
    lex_start_col: usize,
    mode_perm: Option<[usize; 3]>,
) -> EncodedInstance {
    try_encode_f3_rank(
        tc,
        rank,
        assume_minimal,
        fixed_a0,
        fixed_b0,
        forbidden_a_vecs,
        forbidden_b_vecs,
        lex_start_col,
        mode_perm,
    )
    .expect("encode_f3_rank failed")
}

/// Exact variable-count preflight check including factor, pair, triple, projective-norm,
/// sum/XOR-reduction tree, and lexicographic symmetry-breaking auxiliaries (H6).
/// Ensures pathological ranks like `rect1x1x1_f3_r150000000_m0` fail fast with an explicit
/// `Err` before allocating memory or overflowing `i32::MAX`.
fn check_encoded_var_budget(
    q: u32,
    dims: [usize; 3],
    rank: usize,
    lex_start_col: usize,
) -> Result<usize, String> {
    let [d0, d1, d2] = dims;
    let sum_d = d0
        .checked_add(d1)
        .and_then(|s| s.checked_add(d2))
        .ok_or_else(|| "Encoded tensor dimension sum overflow".to_string())?;
    let prod_ab = d0
        .checked_mul(d1)
        .ok_or_else(|| "Encoded tensor d_a * d_b overflow".to_string())?;
    let prod_abc = prod_ab
        .checked_mul(d2)
        .ok_or_else(|| "Encoded tensor d_a * d_b * d_c overflow".to_string())?;
    let sum_ab = d0
        .checked_add(d1)
        .ok_or_else(|| "Encoded tensor d_a + d_b overflow".to_string())?;
    let n_lex_pairs = rank.saturating_sub(1).saturating_sub(lex_start_col);

    let total = match q {
        2 => {
            let factor_vars = sum_d
                .checked_mul(rank)
                .ok_or_else(|| "Encoded F2 factor variable count overflow".to_string())?;
            let pair_vars = prod_ab
                .checked_mul(rank)
                .ok_or_else(|| "Encoded F2 pair variable count overflow".to_string())?;
            let z_vars = prod_abc
                .checked_mul(rank)
                .ok_or_else(|| "Encoded F2 triple variable count overflow".to_string())?;
            // Exact XOR reduction tree auxiliaries per output entry (`while cur.len() > 4`).
            let mut n = rank;
            let mut xor_per_entry = 0usize;
            while n > 4 {
                let groups = n / 3;
                xor_per_entry = xor_per_entry
                    .checked_add(groups)
                    .ok_or_else(|| "Encoded F2 XOR auxiliary overflow".to_string())?;
                n = groups + (n % 3);
            }
            let xor_aux = prod_abc
                .checked_mul(xor_per_entry)
                .ok_or_else(|| "Encoded F2 XOR total auxiliary overflow".to_string())?;
            let lex_aux = n_lex_pairs
                .checked_mul(sum_ab.saturating_sub(1))
                .ok_or_else(|| "Encoded F2 lex auxiliary overflow".to_string())?;
            factor_vars
                .checked_add(pair_vars)
                .and_then(|v| v.checked_add(z_vars))
                .and_then(|v| v.checked_add(xor_aux))
                .and_then(|v| v.checked_add(lex_aux))
                .ok_or_else(|| "Encoded F2 CNF variable count overflow".to_string())?
        }
        3 => {
            let factor_vars = sum_d
                .checked_mul(rank)
                .and_then(|v| v.checked_mul(2))
                .ok_or_else(|| "Encoded F3 factor variable count overflow".to_string())?;
            let proj_per_col = d0.saturating_sub(2).saturating_add(d1.saturating_sub(2));
            let proj_aux = proj_per_col
                .checked_mul(rank)
                .ok_or_else(|| "Encoded F3 projective-norm auxiliary overflow".to_string())?;
            let pair_vars = prod_ab
                .checked_mul(rank)
                .and_then(|v| v.checked_mul(2))
                .ok_or_else(|| "Encoded F3 pair variable count overflow".to_string())?;
            let z_vars = prod_abc
                .checked_mul(rank)
                .and_then(|v| v.checked_mul(2))
                .ok_or_else(|| "Encoded F3 triple variable count overflow".to_string())?;
            // Exact F3 sum reduction tree auxiliaries per output entry (`while cur.len() > 3`,
            // 2 variables per `add2` gate; >= 2*(rank - 3) for rank > 3).
            let mut n = rank;
            let mut sum_gates_per_entry = 0usize;
            while n > 3 {
                let groups = n / 2;
                sum_gates_per_entry = sum_gates_per_entry
                    .checked_add(groups)
                    .ok_or_else(|| "Encoded F3 sum auxiliary overflow".to_string())?;
                n = groups + (n % 2);
            }
            let sum_aux = prod_abc
                .checked_mul(sum_gates_per_entry)
                .and_then(|v| v.checked_mul(2))
                .ok_or_else(|| "Encoded F3 sum total auxiliary overflow".to_string())?;
            let lex_width = sum_ab
                .checked_mul(2)
                .ok_or_else(|| "Encoded F3 lex width overflow".to_string())?;
            let lex_aux = n_lex_pairs
                .checked_mul(lex_width.saturating_sub(1))
                .ok_or_else(|| "Encoded F3 lex auxiliary overflow".to_string())?;
            factor_vars
                .checked_add(proj_aux)
                .and_then(|v| v.checked_add(pair_vars))
                .and_then(|v| v.checked_add(z_vars))
                .and_then(|v| v.checked_add(sum_aux))
                .and_then(|v| v.checked_add(lex_aux))
                .ok_or_else(|| "Encoded F3 CNF variable count overflow".to_string())?
        }
        other => return Err(format!("Unsupported field q={other}")),
    };
    if total > i32::MAX as usize {
        return Err(format!(
            "Encoded CNF variable count {total} exceeds i32::MAX for dims={dims:?}, rank={rank}, q={q}"
        ));
    }
    Ok(total)
}

pub fn build_encoded_branch(
    ctx: &TargetContext,
    branch_id: usize,
    assume_minimal: bool,
) -> Result<EncodedInstance, String> {
    let sp = ctx
        .branch_specs
        .get(branch_id)
        .ok_or_else(|| format!("branch_id {branch_id} out of range for {}", ctx.target_id))?;
    let dims_abc = [
        ctx.tc.dims[ctx.mode_perm[0]],
        ctx.tc.dims[ctx.mode_perm[1]],
        ctx.tc.dims[ctx.mode_perm[2]],
    ];
    let lex_start = if sp.fixed_a0.is_some() || sp.fixed_b0.is_some() {
        1
    } else {
        0
    };
    check_encoded_var_budget(ctx.q, dims_abc, ctx.core_rank, lex_start)?;
    if ctx.q == 2 {
        try_encode_f2_rank(
            &ctx.tc,
            ctx.core_rank,
            assume_minimal,
            sp.fixed_a0.as_deref(),
            sp.fixed_b0.as_deref(),
            &sp.forbidden_a_vecs,
            &sp.forbidden_b_vecs,
            lex_start,
            Some(ctx.mode_perm),
        )
    } else if ctx.q == 3 {
        try_encode_f3_rank(
            &ctx.tc,
            ctx.core_rank,
            assume_minimal,
            sp.fixed_a0.as_deref(),
            sp.fixed_b0.as_deref(),
            &sp.forbidden_a_vecs,
            &sp.forbidden_b_vecs,
            lex_start,
            Some(ctx.mode_perm),
        )
    } else {
        Err(format!("Unsupported field q={}", ctx.q))
    }
}

pub fn extract_var_layout(enc: &EncodedInstance) -> VarLayout {
    let [d_a, d_b, d_c] = enc.dims_abc;
    let r = enc.rank;
    let mut a_vars = Vec::new();
    let mut b_vars = Vec::new();
    let mut c_vars = Vec::new();
    let mut fallback_cand_vars = Vec::new();
    let p_range;

    match &enc.vars {
        FactorVars::F2 { a, b, c } => {
            for i in 0..d_a {
                for m in 0..r {
                    a_vars.push([a[i][m] as usize, m, 1]);
                }
            }
            for i in 0..d_b {
                for m in 0..r {
                    b_vars.push([b[i][m] as usize, m, 1]);
                }
            }
            for i in 0..d_c {
                for m in 0..r {
                    c_vars.push([c[i][m] as usize, m, 1]);
                }
            }
            for m in 1..r {
                for i in 0..d_a {
                    fallback_cand_vars.push(a[i][m]);
                }
            }
            for m in 1..r {
                for i in 0..d_b {
                    fallback_cand_vars.push(b[i][m]);
                }
            }
            let max_abc = (d_a + d_b + d_c) * r;
            p_range = [max_abc + 1, max_abc + d_a * d_b * r];
        }
        FactorVars::F3 { a, b, c } => {
            for i in 0..d_a {
                for m in 0..r {
                    a_vars.push([a[i][m].0 as usize, m, 1]);
                    a_vars.push([a[i][m].1 as usize, m, 0]);
                }
            }
            for i in 0..d_b {
                for m in 0..r {
                    b_vars.push([b[i][m].0 as usize, m, 1]);
                    b_vars.push([b[i][m].1 as usize, m, 0]);
                }
            }
            for i in 0..d_c {
                for m in 0..r {
                    c_vars.push([c[i][m].0 as usize, m, 1]);
                    c_vars.push([c[i][m].1 as usize, m, 0]);
                }
            }
            for m in 1..r {
                for i in 0..d_a {
                    fallback_cand_vars.push(a[i][m].0);
                }
            }
            for m in 1..r {
                for i in 0..d_b {
                    fallback_cand_vars.push(b[i][m].0);
                }
            }
            p_range = [0, 0];
        }
    }

    VarLayout {
        dims_abc: enc.dims_abc,
        a_vars,
        b_vars,
        c_vars,
        p_range,
        fallback_cand_vars,
    }
}

pub fn build_branch_meta(
    ctx: &TargetContext,
    branch_id: usize,
    assume_minimal: bool,
    enc: &EncodedInstance,
) -> BaseBranchMeta {
    BaseBranchMeta {
        target_id: ctx.target_id.clone(),
        branch_id,
        assume_minimal,
        q: ctx.q,
        core_rank: ctx.core_rank,
        peel_cost: ctx.peel_cost,
        implied_full_lb_if_unsat: ctx.implied_full_lb_if_unsat,
        n_vars: enc.cnf.n_vars,
        n_base_clauses: enc.cnf.clauses.len(),
        n_total_branches: ctx.branch_specs.len(),
        layout: extract_var_layout(enc),
    }
}

// ---------------------------------------------------------------------------
// Zero-Trust Pure-Rust SAT Witness Decoding & Verification
// ---------------------------------------------------------------------------

pub fn parse_sat_model_text(raw: &str) -> Result<HashMap<i32, bool>, String> {
    let trimmed = raw.trim_start();
    if trimmed.starts_with('{') {
        struct UniqueModelVisitor;
        impl<'de> serde::de::Visitor<'de> for UniqueModelVisitor {
            type Value = HashMap<i32, bool>;

            fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                f.write_str("a JSON object mapping positive integer variable IDs to booleans without duplicate keys")
            }

            fn visit_map<A>(self, mut map: A) -> Result<Self::Value, A::Error>
            where
                A: serde::de::MapAccess<'de>,
            {
                let mut out = HashMap::new();
                while let Some((k, v)) = map.next_entry::<String, bool>()? {
                    let var = k.parse::<i32>().map_err(|e| {
                        serde::de::Error::custom(format!("Invalid var key '{k}': {e}"))
                    })?;
                    if var <= 0 {
                        return Err(serde::de::Error::custom(format!(
                            "Invalid non-positive JSON var key '{k}'"
                        )));
                    }
                    if out.insert(var, v).is_some() {
                        return Err(serde::de::Error::custom(format!(
                            "Duplicate JSON model key for var {var}"
                        )));
                    }
                }
                Ok(out)
            }
        }
        let mut de = serde_json::Deserializer::from_str(trimmed);
        let out = serde::Deserializer::deserialize_map(&mut de, UniqueModelVisitor)
            .map_err(|e| format!("Invalid JSON model: {e}"))?;
        de.end()
            .map_err(|e| format!("Trailing data after JSON model: {e}"))?;
        return Ok(out);
    }
    let mut model = HashMap::new();
    for (line_no, line) in raw.lines().enumerate() {
        let s = line.trim();
        if let Some(rest) = s.strip_prefix('v') {
            if !rest.is_empty() && !rest.starts_with(char::is_whitespace) {
                continue;
            }
            for tok in rest.split_ascii_whitespace() {
                let lit = tok.parse::<i32>().map_err(|_| {
                    format!(
                        "Malformed literal token '{tok}' on SAT model line {}",
                        line_no + 1
                    )
                })?;
                if lit == i32::MIN {
                    return Err(format!(
                        "Out-of-range literal i32::MIN on SAT model line {}",
                        line_no + 1
                    ));
                }
                if lit == 0 {
                    continue;
                }
                let var = lit.abs();
                let val = lit > 0;
                if let Some(&prev) = model.get(&var) {
                    if prev != val {
                        return Err(format!(
                            "Contradictory SAT model assignment for var {var} on line {}",
                            line_no + 1
                        ));
                    }
                }
                model.insert(var, val);
            }
        }
    }
    Ok(model)
}

pub fn decode_factors(
    enc: &EncodedInstance,
    model: &HashMap<i32, bool>,
) -> Result<(Mat, Mat, Mat), String> {
    let [d_a, d_b, d_c] = enc.dims_abc;
    let r = enc.rank;
    let (ma, mb, mc) = match &enc.vars {
        FactorVars::F2 { a, b, c } => {
            let read = |vmat: &[Vec<i32>], d: usize| -> Mat {
                (0..d)
                    .map(|i| {
                        (0..r)
                            .map(|m| u8::from(*model.get(&vmat[i][m]).unwrap_or(&false)))
                            .collect()
                    })
                    .collect()
            };
            (read(a, d_a), read(b, d_b), read(c, d_c))
        }
        FactorVars::F3 { a, b, c } => {
            let read = |vmat: &[Vec<(i32, i32)>], d: usize| -> Result<Mat, String> {
                let mut out = vec![vec![0u8; r]; d];
                for i in 0..d {
                    for m in 0..r {
                        let (nz_v, neg_v) = vmat[i][m];
                        let nz = u8::from(*model.get(&nz_v).unwrap_or(&false));
                        let neg = u8::from(*model.get(&neg_v).unwrap_or(&false));
                        out[i][m] = decode_f3(nz, neg)
                            .ok_or_else(|| format!("Invalid F_3 state (0,1) at var ({nz_v},{neg_v})"))?;
                    }
                }
                Ok(out)
            };
            (read(a, d_a)?, read(b, d_b)?, read(c, d_c)?)
        }
    };

    let abc = [ma, mb, mc];
    let mut mats: [Option<Mat>; 3] = [None, None, None];
    for (k, &orig_mode) in enc.perm.iter().enumerate() {
        mats[orig_mode] = Some(abc[k].clone());
    }
    Ok((
        mats[0].take().unwrap(),
        mats[1].take().unwrap(),
        mats[2].take().unwrap(),
    ))
}

pub fn lift_factors(factors_c: &[Mat; 3], lifts: &[Mat; 3], q: u8) -> [Mat; 3] {
    let qu = q as u32;
    let lift_one = |m_mat: &Mat, l_mat: &Mat| -> Mat {
        let d_orig = l_mat.len();
        let r_c = m_mat.len();
        let rank = if r_c > 0 { m_mat[0].len() } else { 0 };
        let mut res = vec![vec![0u8; rank]; d_orig];
        for i in 0..d_orig {
            for m in 0..rank {
                let mut s = 0u32;
                for j in 0..r_c {
                    let prod = ((l_mat[i][j] as u32) * (m_mat[j][m] as u32)) % qu;
                    s = (s + prod) % qu;
                }
                res[i][m] = s as u8;
            }
        }
        res
    };
    [
        lift_one(&factors_c[0], &lifts[0]),
        lift_one(&factors_c[1], &lifts[1]),
        lift_one(&factors_c[2], &lifts[2]),
    ]
}

/// Strictly verify a rank-`expected_rank` decomposition `(U, V, W)` of `t` over `F_q`.
/// Never infers rank from `u[0].len()`: validates exact row counts, exact row widths on EVERY
/// row of `U`, `V`, `W`, and entry range `< q` before indexing (Audit C3).
pub fn verify_decomposition(
    t: &IntTensor,
    factors: &[Mat; 3],
    expected_rank: usize,
    q: u32,
) -> bool {
    if q < 2 {
        return false;
    }
    let [u, v, w] = factors;
    let [d0, d1, d2] = t.dims;
    if u.len() != d0 || v.len() != d1 || w.len() != d2 {
        return false;
    }
    let rows_valid = |m: &Mat| -> bool {
        m.iter()
            .all(|row| row.len() == expected_rank && row.iter().all(|&x| (x as u32) < q))
    };
    if !rows_valid(u) || !rows_valid(v) || !rows_valid(w) {
        return false;
    }
    let tm = t.mod_q(q);
    for a in 0..d0 {
        for b in 0..d1 {
            for c in 0..d2 {
                let mut s = 0u32;
                for m in 0..expected_rank {
                    let prod = (((u[a][m] as u32) * (v[b][m] as u32)) % q * (w[c][m] as u32)) % q;
                    s = (s + prod) % q;
                }
                let want = tm.entries.get(&(a, b, c)).copied().unwrap_or(0) as u32;
                if s != want {
                    return false;
                }
            }
        }
    }
    true
}

pub fn verify_sat_model_native(
    repo_root: &Path,
    target_id: &str,
    branch_id: usize,
    assume_minimal: bool,
    _specs_cache_dir: &Path,
    model_file: &Path,
    branch_tag: &str,
    witness_dir: &Path,
) -> Result<String, String> {
    let raw = std::fs::read_to_string(model_file)
        .map_err(|e| format!("Failed reading SAT model {}: {e}", model_file.display()))?;
    let model = parse_sat_model_text(&raw)?;
    let ctx = crate::tensor::build_target_context_fresh(target_id)?;
    let enc = build_encoded_branch(&ctx, branch_id, assume_minimal)?;
    let (u, v, w) = decode_factors(&enc, &model)?;
    let factors_c = [u, v, w];
    if !verify_decomposition(&ctx.tc, &factors_c, ctx.core_rank, ctx.q) {
        return Err(format!(
            "SAT witness verification FAILED on {target_id}:{branch_tag}!"
        ));
    }

    std::fs::create_dir_all(witness_dir).map_err(|e| e.to_string())?;
    let out_path: PathBuf = witness_dir.join(format!("witness_{target_id}.json"));

    let mut payload = json!({
        "target_id": ctx.target_id,
        "q": ctx.q,
        "core_rank": ctx.core_rank,
        "peel_cost": ctx.peel_cost,
        "core_dims": ctx.tc.dims,
        "branch_tag": branch_tag,
        "verified_on_core": true,
        "factors_c": [&factors_c[0], &factors_c[1], &factors_c[2]],
    });

    if ctx.peel_cost == 0 {
        if let Some(ref lifts) = ctx.lifts {
            let lifted = lift_factors(&factors_c, lifts, ctx.q as u8);
            payload["factors_orig"] = json!([&lifted[0], &lifted[1], &lifted[2]]);
        }
    }

    atomic_write_json(&out_path, &payload, false)
        .map_err(|e| format!("Failed writing witness {}: {e}", out_path.display()))?;

    let rel = out_path
        .strip_prefix(repo_root)
        .map(|p| p.display().to_string())
        .unwrap_or_else(|_| out_path.display().to_string());
    Ok(rel)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn eval_table(table: &[Vec<i32>], assign_bits: u8) -> bool {
        table.iter().all(|cl| {
            cl.iter().any(|&lit| {
                let idx = (lit.unsigned_abs() - 1) as usize;
                let bit = (assign_bits >> idx) & 1;
                (lit > 0 && bit == 1) || (lit < 0 && bit == 0)
            })
        })
    }

    /// Exhaustively verifies EVERY ternary gate table (`add2`, `sub2`, `eq2_{0,1,2}`,
    /// `eq3_{0,1,2}`, `nz2_add`, `nz2_sub`, `mul_eq`) on ALL legal inputs and ALL output bit
    /// patterns (including illegal `(0, 1)`), plus signed literal substitution (Astra §1.3 gap).
    #[test]
    fn f3_gate_tables_exhaustive_all_legal_inputs_and_all_output_bit_patterns() {
        let g = f3_gate_tables();
        let legal_pairs = [(0u8, 0u8), (1u8, 0u8), (1u8, 1u8)]; // values 0, 1, 2
        let all_pairs = [(0u8, 0u8), (1u8, 0u8), (0u8, 1u8), (1u8, 1u8)];

        // 1. add2 & sub2: 9 legal inputs x 4 output bit patterns = 36 states each
        for (name, tbl, is_sub) in [("add2", &g.add2, false), ("sub2", &g.sub2, true)] {
            for (vx, &(x0, x1)) in legal_pairs.iter().enumerate() {
                for (vy, &(y0, y1)) in legal_pairs.iter().enumerate() {
                    let want = if is_sub {
                        ((vx + 3 - vy) % 3) as u8
                    } else {
                        ((vx + vy) % 3) as u8
                    };
                    for &(o0, o1) in &all_pairs {
                        let mask = x0 | (x1 << 1) | (y0 << 2) | (y1 << 3) | (o0 << 4) | (o1 << 5);
                        let sat = eval_table(tbl, mask);
                        let expected = decode_f3(o0, o1) == Some(want);
                        assert_eq!(sat, expected, "{name} vx={vx} vy={vy} out=({o0},{o1})");
                    }
                }
            }
        }

        // 2. mul_eq: 9 legal inputs x 4 output bit patterns = 36 states
        for (vf, &(f0, f1)) in legal_pairs.iter().enumerate() {
            for (vv, &(v0, v1)) in legal_pairs.iter().enumerate() {
                let want = ((vf * vv) % 3) as u8;
                for &(o0, o1) in &all_pairs {
                    let mask = f0 | (f1 << 1) | (v0 << 2) | (v1 << 3) | (o0 << 4) | (o1 << 5);
                    let sat = eval_table(&g.mul_eq, mask);
                    let expected = decode_f3(o0, o1) == Some(want);
                    assert_eq!(sat, expected, "mul_eq vf={vf} vv={vv} out=({o0},{o1})");
                }
            }
        }

        // 3. nz2_add & nz2_sub: 9 legal inputs x 2 boolean outputs = 18 states each
        for (name, tbl, is_sub) in [("nz2_add", &g.nz2_add, false), ("nz2_sub", &g.nz2_sub, true)] {
            for (vx, &(x0, x1)) in legal_pairs.iter().enumerate() {
                for (vy, &(y0, y1)) in legal_pairs.iter().enumerate() {
                    let res = if is_sub {
                        (vx + 3 - vy) % 3
                    } else {
                        (vx + vy) % 3
                    };
                    for z in 0u8..=1 {
                        let mask = x0 | (x1 << 1) | (y0 << 2) | (y1 << 3) | (z << 4);
                        let sat = eval_table(tbl, mask);
                        assert_eq!(sat, z == u8::from(res != 0), "{name} vx={vx} vy={vy} z={z}");
                    }
                }
            }
        }

        // 4. eq2_{0,1,2} (9 legal inputs) & eq3_{0,1,2} (27 legal inputs)
        for target in 0usize..3 {
            for (vx, &(x0, x1)) in legal_pairs.iter().enumerate() {
                for (vy, &(y0, y1)) in legal_pairs.iter().enumerate() {
                    let m2 = x0 | (x1 << 1) | (y0 << 2) | (y1 << 3);
                    assert_eq!(
                        eval_table(&g.eq2[target], m2),
                        (vx + vy) % 3 == target,
                        "eq2_{target} vx={vx} vy={vy}"
                    );
                    for (vz, &(z0, z1)) in legal_pairs.iter().enumerate() {
                        let m3 = m2 | (z0 << 4) | (z1 << 5);
                        assert_eq!(
                            eval_table(&g.eq3[target], m3),
                            (vx + vy + vz) % 3 == target,
                            "eq3_{target} vx={vx} vy={vy} vz={vz}"
                        );
                    }
                }
            }
        }

        // 5. Verify signed literal substitution preserves exact gate semantics (CnfBuilder::add_table)
        let mut cnf = CnfBuilder::with_start_vars(6);
        let mapped_vars = [6i32, -5, 4, -3, 2, -1];
        cnf.add_table(&mapped_vars, &g.mul_eq);
        for (vf, &(f0, f1)) in legal_pairs.iter().enumerate() {
            for (vv, &(v0, v1)) in legal_pairs.iter().enumerate() {
                let want = ((vf * vv) % 3) as u8;
                for &(o0, o1) in &all_pairs {
                    let vals = [f0, f1, v0, v1, o0, o1];
                    let mut var_val = [false; 7];
                    for (k, &mlit) in mapped_vars.iter().enumerate() {
                        let b = vals[k] != 0;
                        if mlit > 0 {
                            var_val[mlit as usize] = b;
                        } else {
                            var_val[(-mlit) as usize] = !b;
                        }
                    }
                    let sat = cnf.clauses.iter().all(|cl| {
                        cl.iter().any(|&lit| {
                            let v = var_val[lit.unsigned_abs() as usize];
                            if lit > 0 { v } else { !v }
                        })
                    });
                    assert_eq!(sat, decode_f3(o0, o1) == Some(want));
                }
            }
        }
    }

    #[test]
    fn h6_parse_sat_model_rejects_malformed_min_and_contradictions() {
        assert!(parse_sat_model_text("v 1 -2 0\n").is_ok());
        assert!(parse_sat_model_text("v 1 oops 0\n").is_err());
        assert!(parse_sat_model_text("v -2147483648 0\n").is_err());
        assert!(parse_sat_model_text("v 1 -1 0\n").is_err());
        assert!(parse_sat_model_text(r#"{"0": true}"#).is_err());
        assert!(parse_sat_model_text(r#"{"-1": true}"#).is_err());
        // Round-2 H6: duplicate JSON keys (contradictory or identical) must be rejected.
        assert!(parse_sat_model_text(r#"{"1": true, "1": false}"#).is_err());
        assert!(parse_sat_model_text(r#"{"1": true, "1": true}"#).is_err());
        assert!(parse_sat_model_text(r#"{"1": true, "2": false}"#).is_ok());
        // Round-2/3 H6: variable ID overflow returns Err cleanly instead of panicking.
        let mut cnf = CnfBuilder::with_start_vars(i32::MAX as usize);
        assert!(cnf.try_new_var().is_err());
        assert!(cnf.try_add_lex(&[1, 2], &[3, 4], false).is_err());
        assert!(cnf.try_add_xor_const(&[1, 2, 3, 4, 5], 0).is_err());
        assert!(check_encoded_var_budget(2, [10_000, 10_000, 10_000], 10, 0).is_err());

        // Round-3 H6 (Astra's exact counterexample): `rect1x1x1_f3_r150000000_m0` exceeds i32::MAX
        // once sum-reduction auxiliaries (>= 2*(r-3)) and lex auxiliaries (>= 3*(r-2)) are counted.
        let ctx_big = crate::tensor::build_target_context_fresh("rect1x1x1_f3_r150000000_m0")
            .expect("rect1x1x1_f3_r150000000_m0 target context should construct cleanly");
        let err = build_encoded_branch(&ctx_big, 0, false)
            .expect_err("rect1x1x1_f3_r150000000_m0 MUST fail cleanly with Err instead of panicking");
        assert!(
            err.contains("exceeds i32::MAX"),
            "Expected i32::MAX overflow error, got: {err}"
        );

        // Round-3 C3: verify_decomposition rejects oversized ranks and jagged/short rows without panicking.
        let mut entries = std::collections::BTreeMap::new();
        entries.insert((0usize, 0usize, 0usize), 1i64);
        let t1 = IntTensor {
            name: "t1".into(),
            dims: [1, 1, 1],
            entries,
        };
        assert!(verify_decomposition(&t1, &[vec![vec![1]], vec![vec![1]], vec![vec![1]]], 1, 2));
        // Oversized rank-2 decomposition of scalar 1 must fail when expected_rank == 1!
        assert!(!verify_decomposition(
            &t1,
            &[vec![vec![1, 0]], vec![vec![1, 0]], vec![vec![1, 0]]],
            1,
            2
        ));
        // Jagged/short rows must return false cleanly without panicking!
        let mut entries2 = std::collections::BTreeMap::new();
        entries2.insert((0usize, 0usize, 0usize), 1i64);
        let t2 = IntTensor {
            name: "t2".into(),
            dims: [2, 1, 1],
            entries: entries2,
        };
        assert!(!verify_decomposition(
            &t2,
            &[vec![vec![1, 0], vec![0]], vec![vec![1, 0]], vec![vec![1, 0]]],
            2,
            2
        ));
    }
}
