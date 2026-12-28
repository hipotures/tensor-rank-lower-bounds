//! Pure-Rust Root-Level Stabilizer `H` Canonicalization on `C[:, 0]`.
//!
//! For any root orbit branch (`rec_level == 0`, `!is_refutation`) fixing `A[:, 0]`
//! and/or `B[:, 0]` (so `lex_start_col >= 1`), computes the exact finite stabilizer
//! subgroup
//!
//!   H = { (M_A, M_B, M_C) in Aut(T_p) :
//!           M_A * a0 = lA * a0,
//!           M_B * b0 = lB * b0,
//!           M_A(forb_A) = forb_A,
//!           M_B(forb_B) = forb_B }
//!
//! over F_q (q in {2, 3}), derives the effective linear representation
//! `H_eff = { (lA * lB) * M_C mod q : h in H } <= GL(d_C, F_q)` acting on `C[:, 0]`
//! (matching Lean 4 theorem `stabilizer_c0_canonicalization_sound`), selects a minimal
//! greedy lex-leader covering subset `S subseteq H_eff \ {I}`, and emits plain-LRAT
//! compatible clauses encoding `bits(C[:, 0]) <=_lex bits(M * C[:, 0])` for every
//! `M in S`.
//!
//! 100% pure Rust — zero Python subprocesses.

use crate::types::BaseBranchMeta;
use serde::Deserialize;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};
use std::fs;
use std::path::Path;

/// Versioned encoding suffix for root-level stabilizer `H` `C[:, 0]` canonicalization.
///
/// Version 2 (`stab-h-v2`) fixes the F_3 free-input normalization scalar bug identified in the
/// 2026-12-28 mathematical audit: over F_3, stabilizer canonicalization on C[:, 0] is strictly
/// restricted to branches where BOTH `fixed_A0` and `fixed_B0` are fixed nonzero projectively
/// normalized vectors (matching Lean 4 theorem `stabilizer_c0_canonicalization_sound`).
/// Version 1 (`stab-h-v1`) is deprecated and rejected.
pub const STAB_H_V2_TAG: &str = "stab-h-v2";

/// Maximum size of ambient group closure `G` explored by BFS.
const MAX_GROUP_CLOSURE: usize = 40_000;
/// Maximum stabilizer group closure size if `G` was truncated before closing.
const MAX_STAB_CLOSURE: usize = 4_096;
/// Maximum number of lex-leader matrices emitted per branch (keeps clause count compact).
const MAX_COVER_MATRICES: usize = 20;
/// Exact enumeration limit `q^d_C <= EXACT_ENUM_LIMIT` for greedy exact orbit cover.
const EXACT_ENUM_LIMIT: usize = 4_096;

/// Dense square matrix over `F_q` (`q in {2, 3}`), stored row-major.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct FqMat {
    pub d: usize,
    pub q: u8,
    pub data: Vec<u8>,
}

impl FqMat {
    pub fn identity(d: usize, q: u8) -> Self {
        let mut data = vec![0u8; d * d];
        for i in 0..d {
            data[i * d + i] = 1;
        }
        Self { d, q, data }
    }

    pub fn from_rows(rows: &[Vec<u8>], q: u8) -> Self {
        let d = rows.len();
        let mut data = Vec::with_capacity(d * d);
        for r in rows {
            for &x in r {
                data.push(x % q);
            }
        }
        Self { d, q, data }
    }

    #[inline(always)]
    pub fn get(&self, r: usize, c: usize) -> u8 {
        self.data[r * self.d + c]
    }

    #[inline(always)]
    pub fn set(&mut self, r: usize, c: usize, v: u8) {
        self.data[r * self.d + c] = v % self.q;
    }

    pub fn is_identity(&self) -> bool {
        for i in 0..self.d {
            for j in 0..self.d {
                let want = if i == j { 1 } else { 0 };
                if self.get(i, j) != want {
                    return false;
                }
            }
        }
        true
    }

    pub fn hamming_weight(&self) -> usize {
        self.data.iter().filter(|&&x| x != 0).count()
    }

    pub fn transpose(&self) -> Self {
        let mut out = vec![0u8; self.d * self.d];
        for i in 0..self.d {
            for j in 0..self.d {
                out[j * self.d + i] = self.get(i, j);
            }
        }
        Self {
            d: self.d,
            q: self.q,
            data: out,
        }
    }

    pub fn scale(&self, s: u8) -> Self {
        let s = s % self.q;
        let data = self.data.iter().map(|&x| (x * s) % self.q).collect();
        Self {
            d: self.d,
            q: self.q,
            data,
        }
    }

    pub fn mul(&self, other: &Self) -> Self {
        debug_assert_eq!(self.d, other.d);
        debug_assert_eq!(self.q, other.q);
        let d = self.d;
        let q = self.q as u32;
        let mut out = vec![0u8; d * d];
        for i in 0..d {
            for k in 0..d {
                let a = self.data[i * d + k] as u32;
                if a == 0 {
                    continue;
                }
                for j in 0..d {
                    let b = other.data[k * d + j] as u32;
                    if b != 0 {
                        out[i * d + j] = ((out[i * d + j] as u32 + a * b) % q) as u8;
                    }
                }
            }
        }
        Self {
            d,
            q: self.q,
            data: out,
        }
    }

    pub fn mul_vec(&self, v: &[u8]) -> Vec<u8> {
        debug_assert_eq!(self.d, v.len());
        let d = self.d;
        let q = self.q as u32;
        let mut out = vec![0u8; d];
        for i in 0..d {
            let mut acc = 0u32;
            for j in 0..d {
                let prod = ((self.data[i * d + j] as u32) * ((v[j] % self.q) as u32)) % q;
                acc = (acc + prod) % q;
            }
            out[i] = acc as u8;
        }
        out
    }

    pub fn inv(&self) -> Option<Self> {
        let n = self.d;
        let q = self.q;
        let mut a = vec![vec![0u8; 2 * n]; n];
        for i in 0..n {
            for j in 0..n {
                a[i][j] = self.get(i, j) % q;
            }
            a[i][n + i] = 1;
        }
        for col in 0..n {
            let piv = (col..n).find(|&r| a[r][col] != 0)?;
            a.swap(col, piv);
            // In F_2 and F_3, every nonzero element is its own multiplicative inverse!
            let diag = a[col][col];
            if diag != 1 {
                for j in col..(2 * n) {
                    a[col][j] = (a[col][j] * diag) % q;
                }
            }
            for r in 0..n {
                if r != col && a[r][col] != 0 {
                    let f = a[r][col];
                    for j in col..(2 * n) {
                        let sub = (f * a[col][j]) % q;
                        a[r][j] = (a[r][j] + q - sub) % q;
                    }
                }
            }
        }
        let mut data = Vec::with_capacity(n * n);
        for row in &a {
            data.extend_from_slice(&row[n..]);
        }
        Some(Self { d: n, q, data })
    }
}

/// Rectangular matrix multiplication `A (m x k) * B (k x n) mod q`.
fn rect_mul(a: &[Vec<u8>], b: &[Vec<u8>], q: u8) -> Vec<Vec<u8>> {
    let m = a.len();
    let k = b.len();
    let n = if k > 0 { b[0].len() } else { 0 };
    let qu = q as u32;
    let mut out = vec![vec![0u8; n]; m];
    for i in 0..m {
        for t in 0..k {
            let av = a[i][t] as u32;
            if av == 0 {
                continue;
            }
            for j in 0..n {
                let bv = b[t][j] as u32;
                if bv != 0 {
                    out[i][j] = ((out[i][j] as u32 + av * bv) % qu) as u8;
                }
            }
        }
    }
    out
}

/// Given full-column-rank `d x r` matrix `L` over `F_q`, return `r x d` left inverse `P` (`P * L = I_r`).
fn left_inverse_mod(l: &[Vec<u8>], q: u8) -> Option<Vec<Vec<u8>>> {
    let d = l.len();
    let r = if d > 0 { l[0].len() } else { return None };
    let mut a = vec![vec![0u8; r + d]; d];
    for i in 0..d {
        for j in 0..r {
            a[i][j] = l[i][j] % q;
        }
        a[i][r + i] = 1;
    }
    for col in 0..r {
        let piv = (col..d).find(|&i| a[i][col] != 0)?;
        a.swap(col, piv);
        let diag = a[col][col];
        if diag != 1 {
            for j in col..(r + d) {
                a[col][j] = (a[col][j] * diag) % q;
            }
        }
        for i in 0..d {
            if i != col && a[i][col] != 0 {
                let f = a[i][col];
                for j in col..(r + d) {
                    let sub = (f * a[col][j]) % q;
                    a[i][j] = (a[i][j] + q - sub) % q;
                }
            }
        }
    }
    let p: Vec<Vec<u8>> = (0..r).map(|i| a[i][r..].to_vec()).collect();
    // Verify P * L == I_r
    let prod = rect_mul(&p, l, q);
    for i in 0..r {
        for j in 0..r {
            if prod[i][j] != if i == j { 1 } else { 0 } {
                return None;
            }
        }
    }
    Some(p)
}

/// Sparse 3-tensor over `F_q` in `(A, B, C)` mode order.
#[derive(Debug, Clone)]
pub struct FqTensor {
    pub dims: [usize; 3],
    pub q: u8,
    pub entries: BTreeMap<(usize, usize, usize), u8>,
}

impl FqTensor {
    pub fn from_permuted(
        tc_dims: [usize; 3],
        entries_list: &[[i64; 4]],
        mode_perm: [usize; 3],
        q: u8,
    ) -> Self {
        let dims = [
            tc_dims[mode_perm[0]],
            tc_dims[mode_perm[1]],
            tc_dims[mode_perm[2]],
        ];
        let mut entries = BTreeMap::new();
        let qi = q as i64;
        for &[a, b, c, val] in entries_list {
            let coords = [a as usize, b as usize, c as usize];
            let vm = val.rem_euclid(qi) as u8;
            if vm != 0 {
                let key = (
                    coords[mode_perm[0]],
                    coords[mode_perm[1]],
                    coords[mode_perm[2]],
                );
                let e = entries.entry(key).or_insert(0u8);
                *e = (*e + vm) % q;
            }
        }
        entries.retain(|_, &mut v| v != 0);
        Self { dims, q, entries }
    }

    /// Zero-trust check: `(M_A x M_B x M_C)(T) == T (mod q)` and all three invertible.
    pub fn verify_aut(&self, ma: &FqMat, mb: &FqMat, mc: &FqMat) -> bool {
        if ma.d != self.dims[0] || mb.d != self.dims[1] || mc.d != self.dims[2] {
            return false;
        }
        if ma.inv().is_none() || mb.inv().is_none() || mc.inv().is_none() {
            return false;
        }
        let q = self.q;
        let [da, db, dc] = self.dims;
        // Contract mode 2, then mode 1, then mode 0.
        let mut t1 = vec![0u8; da * db * dc];
        for (&(a, b, c), &val) in &self.entries {
            for c2 in 0..dc {
                let v = mc.get(c2, c);
                if v != 0 {
                    let idx = (a * db + b) * dc + c2;
                    t1[idx] = (t1[idx] + val * v) % q;
                }
            }
        }
        let mut t2 = vec![0u8; da * db * dc];
        for a in 0..da {
            for b in 0..db {
                for c2 in 0..dc {
                    let val = t1[(a * db + b) * dc + c2];
                    if val == 0 {
                        continue;
                    }
                    for b2 in 0..db {
                        let v = mb.get(b2, b);
                        if v != 0 {
                            let idx = (a * db + b2) * dc + c2;
                            t2[idx] = (t2[idx] + val * v) % q;
                        }
                    }
                }
            }
        }
        let mut t3 = vec![0u8; da * db * dc];
        for a in 0..da {
            for b2 in 0..db {
                for c2 in 0..dc {
                    let val = t2[(a * db + b2) * dc + c2];
                    if val == 0 {
                        continue;
                    }
                    for a2 in 0..da {
                        let v = ma.get(a2, a);
                        if v != 0 {
                            let idx = (a2 * db + b2) * dc + c2;
                            t3[idx] = (t3[idx] + val * v) % q;
                        }
                    }
                }
            }
        }
        for a2 in 0..da {
            for b2 in 0..db {
                for c2 in 0..dc {
                    let got = t3[(a2 * db + b2) * dc + c2];
                    let want = self.entries.get(&(a2, b2, c2)).copied().unwrap_or(0);
                    if got != want {
                        return false;
                    }
                }
            }
        }
        true
    }
}

/// Automorphism triple `(M_A, M_B, M_C)` acting on `Tp`.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct AutTriple {
    pub ma: FqMat,
    pub mb: FqMat,
    pub mc: FqMat,
}

impl AutTriple {
    pub fn identity(dims: [usize; 3], q: u8) -> Self {
        Self {
            ma: FqMat::identity(dims[0], q),
            mb: FqMat::identity(dims[1], q),
            mc: FqMat::identity(dims[2], q),
        }
    }

    pub fn compose(&self, rhs: &Self) -> Self {
        Self {
            ma: self.ma.mul(&rhs.ma),
            mb: self.mb.mul(&rhs.mb),
            mc: self.mc.mul(&rhs.mc),
        }
    }
}

// ---------------------------------------------------------------------------
// Structured-Tensor Matrix-Level Automorphism Generator Builder (Pure Rust)
// ---------------------------------------------------------------------------

fn sym_pack(i: usize, j: usize, n: usize) -> usize {
    let (a, b) = if i <= j { (i, j) } else { (j, i) };
    (a * (2 * n - a - 1)) / 2 + b
}

fn skew_pack(i: usize, j: usize, n: usize) -> usize {
    let (a, b) = if i <= j { (i, j) } else { (j, i) };
    (a * (2 * n - a - 1)) / 2 + (b - a - 1)
}

fn struct_dim(s: &str, n: usize) -> Option<usize> {
    match s {
        "g" => Some(n * n),
        "u" | "l" | "s" | "w" => Some(n * (n + 1) / 2),
        "k" => Some(n * (n - 1) / 2),
        _ => None,
    }
}

fn entry_policy(s: &str, i: usize, j: usize, n: usize) -> Option<(usize, i8)> {
    match s {
        "g" => Some((i * n + j, 1)),
        "u" => (i <= j).then(|| (sym_pack(i, j, n), 1)),
        "l" => (i >= j).then(|| (sym_pack(i, j, n), 1)),
        "s" => Some((sym_pack(i, j, n), 1)),
        "k" => (i != j).then(|| (skew_pack(i, j, n), if i < j { 1 } else { -1 })),
        "w" => Some((sym_pack(i, j, n), if i <= j { 1 } else { -1 })),
        _ => None,
    }
}

fn mul_op_structs(op: &str) -> Option<(&'static str, &'static str, &'static str)> {
    match op {
        "gg" => Some(("g", "g", "g")),
        "ug" => Some(("u", "g", "g")),
        "sg" => Some(("s", "g", "g")),
        "kg" => Some(("k", "g", "g")),
        "wg" => Some(("w", "g", "g")),
        "uu" => Some(("u", "u", "u")),
        "us" => Some(("u", "s", "g")),
        "uk" => Some(("u", "k", "g")),
        "uw" => Some(("u", "w", "g")),
        "ul" => Some(("u", "l", "g")),
        "ss" => Some(("s", "s", "g")),
        "sk" => Some(("s", "k", "g")),
        "sw" => Some(("s", "w", "g")),
        "kk" => Some(("k", "k", "g")),
        "ww" => Some(("w", "w", "g")),
        _ => None,
    }
}

fn t_op_struct(op: &str) -> Option<&'static str> {
    match op {
        "gt" => Some("g"),
        "ut" => Some("u"),
        "st" => Some("s"),
        "kt" => Some("k"),
        "wt" => Some("w"),
        _ => None,
    }
}

fn induced_struct_action(s: &str, n: usize, p: &FqMat, qmat: &FqMat, q: u8) -> Option<FqMat> {
    let d = struct_dim(s, n)?;
    let qi = q as i32;
    let mut cols = vec![vec![0u8; d]; d];
    for p_idx in 0..d {
        let mut e = FqMat {
            d: n,
            q,
            data: vec![0u8; n * n],
        };
        for i in 0..n {
            for j in 0..n {
                if let Some((idx, sgn)) = entry_policy(s, i, j, n) {
                    if idx == p_idx {
                        e.set(i, j, (sgn as i32).rem_euclid(qi) as u8);
                    }
                }
            }
        }
        let y = p.mul(&e).mul(qmat);
        let mut coords = vec![0u8; d];
        let mut seen = vec![false; d];
        for i in 0..n {
            for j in 0..n {
                match entry_policy(s, i, j, n) {
                    None => {
                        if y.get(i, j) % q != 0 {
                            return None;
                        }
                    }
                    Some((idx, sgn)) => {
                        let sgn_m = (sgn as i32).rem_euclid(qi) as u8;
                        let val = (y.get(i, j) * sgn_m) % q;
                        if !seen[idx] {
                            coords[idx] = val;
                            seen[idx] = true;
                        } else if coords[idx] != val {
                            return None;
                        }
                    }
                }
            }
        }
        cols[p_idx] = coords;
    }
    let mut m = FqMat {
        d,
        q,
        data: vec![0u8; d * d],
    };
    for c in 0..d {
        for r in 0..d {
            m.set(r, c, cols[c][r]);
        }
    }
    m.inv()?;
    Some(m)
}

fn all_permutations(n: usize) -> Vec<Vec<usize>> {
    let mut cur: Vec<usize> = (0..n).collect();
    let mut out = Vec::new();
    fn heap(k: usize, a: &mut Vec<usize>, out: &mut Vec<Vec<usize>>) {
        if k == 1 {
            out.push(a.clone());
            return;
        }
        heap(k - 1, a, out);
        for i in 0..(k - 1) {
            if k % 2 == 0 {
                a.swap(i, k - 1);
            } else {
                a.swap(0, k - 1);
            }
            heap(k - 1, a, out);
        }
    }
    heap(n, &mut cur, &mut out);
    out.sort();
    out
}

fn discover_structured_auts(
    op: &str,
    n: usize,
    q: u8,
    tp: &FqTensor,
    lifts: &[Vec<Vec<u8>>; 3],
    mode_perm: [usize; 3],
) -> Vec<AutTriple> {
    if n < 2 || n > 5 {
        return Vec::new();
    }
    let Some(p0) = left_inverse_mod(&lifts[0], q) else {
        return Vec::new();
    };
    let Some(p1) = left_inverse_mod(&lifts[1], q) else {
        return Vec::new();
    };
    let Some(p2) = left_inverse_mod(&lifts[2], q) else {
        return Vec::new();
    };
    let i_n = FqMat::identity(n, q);

    let mut perms = Vec::new();
    for perm in all_permutations(n) {
        if perm.iter().enumerate().all(|(i, &p)| i == p) {
            continue;
        }
        let mut m = FqMat {
            d: n,
            q,
            data: vec![0u8; n * n],
        };
        for (r, &c) in perm.iter().enumerate() {
            m.set(r, c, 1);
        }
        perms.push(m);
    }

    let mut diags = Vec::new();
    if q == 3 {
        for i in 0..n {
            let mut m = FqMat::identity(n, q);
            m.set(i, i, 2);
            diags.push(m);
        }
    }

    let mut shears = Vec::new();
    for i in 0..n {
        for j in 0..n {
            if i != j {
                let mut m = FqMat::identity(n, q);
                m.set(i, j, 1);
                shears.push(m);
            }
        }
    }

    let mut candidates: Vec<(FqMat, FqMat, FqMat, FqMat, FqMat, FqMat)> = Vec::new();
    let (a_s, b_s, c_s) = if let Some((a, b, c)) = mul_op_structs(op) {
        for p in perms.iter().chain(&diags).chain(&shears) {
            let pinv = p.inv().unwrap();
            let pt = p.transpose();
            let pinvt = pinv.transpose();
            candidates.push((
                p.clone(),
                pinv.clone(),
                p.clone(),
                pinv.clone(),
                p.clone(),
                pinv.clone(),
            ));
            candidates.push((
                p.clone(),
                pt.clone(),
                pinvt.clone(),
                pinv.clone(),
                p.clone(),
                pinv.clone(),
            ));
            candidates.push((
                p.clone(),
                pt,
                pinvt,
                i_n.clone(),
                p.clone(),
                i_n.clone(),
            ));
        }
        for x in diags.iter().chain(&shears) {
            let xinv = x.inv().unwrap();
            candidates.push((
                x.clone(),
                i_n.clone(),
                i_n.clone(),
                i_n.clone(),
                x.clone(),
                i_n.clone(),
            ));
            candidates.push((
                i_n.clone(),
                xinv,
                x.clone(),
                i_n.clone(),
                i_n.clone(),
                i_n.clone(),
            ));
            candidates.push((
                i_n.clone(),
                i_n.clone(),
                i_n.clone(),
                x.clone(),
                i_n.clone(),
                x.clone(),
            ));
        }
        for p in &perms {
            let pinv = p.inv().unwrap();
            candidates.push((
                p.clone(),
                i_n.clone(),
                i_n.clone(),
                i_n.clone(),
                p.clone(),
                i_n.clone(),
            ));
            candidates.push((
                i_n.clone(),
                pinv,
                p.clone(),
                i_n.clone(),
                i_n.clone(),
                i_n.clone(),
            ));
            candidates.push((
                i_n.clone(),
                i_n.clone(),
                i_n.clone(),
                p.clone(),
                i_n.clone(),
                p.clone(),
            ));
        }
        (a, b, c)
    } else if let Some(s) = t_op_struct(op) {
        for p in perms.iter().chain(&diags).chain(&shears) {
            let pt = p.transpose();
            let pint = pt.inv().unwrap();
            candidates.push((
                p.clone(),
                i_n.clone(),
                p.clone(),
                i_n.clone(),
                p.clone(),
                pt.clone(),
            ));
            candidates.push((
                p.clone(),
                pt.clone(),
                p.clone(),
                pt.clone(),
                p.clone(),
                pt.clone(),
            ));
            candidates.push((
                i_n.clone(),
                p.clone(),
                i_n.clone(),
                pint.clone(),
                i_n.clone(),
                i_n.clone(),
            ));
            candidates.push((
                p.clone(),
                pint.clone(),
                p.clone(),
                pint,
                p.clone(),
                pt,
            ));
        }
        (s, s, "s")
    } else {
        return Vec::new();
    };

    let ps = [&p0, &p1, &p2];
    let restrict = |m_raw: &FqMat, mode: usize| -> FqMat {
        let m_rows: Vec<Vec<u8>> = (0..m_raw.d)
            .map(|r| (0..m_raw.d).map(|c| m_raw.get(r, c)).collect())
            .collect();
        let prod = rect_mul(&rect_mul(ps[mode], &m_rows, q), &lifts[mode], q);
        FqMat::from_rows(&prod, q)
    };

    let id = AutTriple::identity(tp.dims, q);
    let mut seen: HashSet<AutTriple> = HashSet::new();
    seen.insert(id);
    let mut out = Vec::new();

    for (pa, qa, pb, qb, pc, qc) in candidates {
        let Some(mu) = induced_struct_action(a_s, n, &pa, &qa, q) else {
            continue;
        };
        let Some(mv) = induced_struct_action(b_s, n, &pb, &qb, q) else {
            continue;
        };
        let Some(mw) = induced_struct_action(c_s, n, &pc, &qc, q) else {
            continue;
        };
        let Some(mw_inv) = mw.inv() else { continue };
        let m0 = restrict(&mu.transpose(), 0);
        let m1 = restrict(&mv.transpose(), 1);
        let m2 = restrict(&mw_inv, 2);
        let ms = [m0, m1, m2];
        let triple = AutTriple {
            ma: ms[mode_perm[0]].clone(),
            mb: ms[mode_perm[1]].clone(),
            mc: ms[mode_perm[2]].clone(),
        };
        if seen.contains(&triple) {
            continue;
        }
        if tp.verify_aut(&triple.ma, &triple.mb, &triple.mc) {
            seen.insert(triple.clone());
            out.push(triple);
        }
    }
    out
}

/// Given invertible `(M_A, M_B)` on a concise tensor `Tp`, uniquely solve for invertible `M_C`
/// such that `(M_A x M_B x M_C)(Tp) == Tp (mod q)` (if one exists).
fn solve_mc_for_ma_mb(tp: &FqTensor, ma: &FqMat, mb: &FqMat) -> Option<FqMat> {
    let [da, db, dc] = tp.dims;
    let q = tp.q;
    // Compute S[a2, b2, c] = sum_{a, b} ma[a2, a] * mb[b2, b] * Tp[a, b, c] mod q.
    // We need sum_c mc[c2, c] * S[a2, b2, c] == Tp[a2, b2, c2], i.e., S_mat * M_C^T = T_mat.
    let mut t1 = vec![0u8; da * db * dc];
    for (&(a, b, c), &val) in &tp.entries {
        for b2 in 0..db {
            let v = mb.get(b2, b);
            if v != 0 {
                let idx = (a * db + b2) * dc + c;
                t1[idx] = (t1[idx] + val * v) % q;
            }
        }
    }
    let mut s_mat = vec![0u8; da * db * dc];
    for a in 0..da {
        for b2 in 0..db {
            for c in 0..dc {
                let val = t1[(a * db + b2) * dc + c];
                if val == 0 {
                    continue;
                }
                for a2 in 0..da {
                    let v = ma.get(a2, a);
                    if v != 0 {
                        let idx = (a2 * db + b2) * dc + c;
                        s_mat[idx] = (s_mat[idx] + val * v) % q;
                    }
                }
            }
        }
    }

    let mut aug: Vec<Vec<u8>> = Vec::new();
    for a2 in 0..da {
        for b2 in 0..db {
            let base = (a2 * db + b2) * dc;
            let mut has_nz = false;
            let mut row = vec![0u8; 2 * dc];
            for c in 0..dc {
                let sv = s_mat[base + c];
                let tv = tp.entries.get(&(a2, b2, c)).copied().unwrap_or(0);
                if sv != 0 || tv != 0 {
                    has_nz = true;
                }
                row[c] = sv;
                row[dc + c] = tv;
            }
            if has_nz {
                aug.push(row);
            }
        }
    }
    let m = aug.len();
    if m < dc {
        return None;
    }
    let mut row_i = 0usize;
    for col in 0..dc {
        let piv = (row_i..m).find(|&r| aug[r][col] != 0)?;
        aug.swap(row_i, piv);
        let diag = aug[row_i][col];
        if diag != 1 {
            for k in col..(2 * dc) {
                aug[row_i][k] = (aug[row_i][k] * diag) % q;
            }
        }
        for r in 0..m {
            if r != row_i && aug[r][col] != 0 {
                let f = aug[r][col];
                for k in col..(2 * dc) {
                    let sub = (f * aug[row_i][k]) % q;
                    aug[r][k] = (aug[r][k] + q - sub) % q;
                }
            }
        }
        row_i += 1;
    }
    for row in &aug[dc..m] {
        if row[dc..].iter().any(|&x| x != 0) {
            return None;
        }
    }
    let mut mc = FqMat {
        d: dc,
        q,
        data: vec![0u8; dc * dc],
    };
    for c in 0..dc {
        for c2 in 0..dc {
            mc.set(c2, c, aug[c][dc + c2]);
        }
    }
    mc.inv()?;
    Some(mc)
}

/// Generic small-tensor automorphism discovery (handles peeled cores such as `st3_pp`, `wt3_pp`, `kt4_d1`).
fn discover_generic_small_auts(tp: &FqTensor) -> Vec<AutTriple> {
    let [da, db, _dc] = tp.dims;
    let q = tp.q;
    let mut pool_a = vec![FqMat::identity(da, q)];
    let mut pool_b = vec![FqMat::identity(db, q)];

    let add_elementary = |d: usize, pool: &mut Vec<FqMat>| {
        // Coordinate transpositions
        for i in 0..d {
            for j in (i + 1)..d {
                let mut m = FqMat::identity(d, q);
                m.set(i, i, 0);
                m.set(j, j, 0);
                m.set(i, j, 1);
                m.set(j, i, 1);
                pool.push(m);
            }
        }
        // Elementary shears I + c * E_{ij}
        for i in 0..d {
            for j in 0..d {
                if i != j {
                    for c in 1..q {
                        let mut m = FqMat::identity(d, q);
                        m.set(i, j, c);
                        pool.push(m);
                    }
                }
            }
        }
        // Diagonal scalings over F_3
        if q == 3 {
            for i in 0..d {
                let mut m = FqMat::identity(d, q);
                m.set(i, i, 2);
                pool.push(m);
            }
        }
        // 3-cycles for small dimensions
        if d <= 6 {
            for i in 0..d {
                for j in (i + 1)..d {
                    for k in (j + 1)..d {
                        let mut m = FqMat::identity(d, q);
                        m.set(i, i, 0);
                        m.set(j, j, 0);
                        m.set(k, k, 0);
                        m.set(i, j, 1);
                        m.set(j, k, 1);
                        m.set(k, i, 1);
                        pool.push(m);
                    }
                }
            }
        }
    };

    if da <= 9 {
        add_elementary(da, &mut pool_a);
    }
    if db <= 9 {
        add_elementary(db, &mut pool_b);
    }

    let id = AutTriple::identity(tp.dims, q);
    let mut seen: HashSet<AutTriple> = HashSet::new();
    seen.insert(id);
    let mut out = Vec::new();

    // Limit pair sweep for speed: always test (I, B), (A, I), and (A, B) when small.
    let mut pairs: Vec<(&FqMat, &FqMat)> = Vec::new();
    for mb in pool_b.iter().skip(1) {
        pairs.push((&pool_a[0], mb));
    }
    for ma in pool_a.iter().skip(1) {
        pairs.push((ma, &pool_b[0]));
    }
    if pool_a.len() * pool_b.len() <= 2_500 {
        for ma in pool_a.iter().skip(1) {
            for mb in pool_b.iter().skip(1) {
                pairs.push((ma, mb));
            }
        }
    } else if da == db {
        // Test simultaneous identical transforms (M, M) and (M, M^{-T})
        for ma in pool_a.iter().skip(1) {
            pairs.push((ma, ma));
        }
    }

    for (ma, mb) in pairs {
        if let Some(mc) = solve_mc_for_ma_mb(tp, ma, mb) {
            let triple = AutTriple {
                ma: ma.clone(),
                mb: mb.clone(),
                mc,
            };
            if !seen.contains(&triple) && tp.verify_aut(&triple.ma, &triple.mb, &triple.mc) {
                seen.insert(triple.clone());
                out.push(triple);
            }
        }
    }
    out
}

/// Close a list of verified generators under composition via BFS up to `max_size`.
/// Returns `(elements, closed_completely)`.
fn close_group_bfs(
    dims: [usize; 3],
    q: u8,
    gens: &[AutTriple],
    max_size: usize,
) -> (Vec<AutTriple>, bool) {
    let id = AutTriple::identity(dims, q);
    let mut seen: HashSet<AutTriple> = HashSet::new();
    let mut queue: VecDeque<AutTriple> = VecDeque::new();
    let mut elems: Vec<AutTriple> = Vec::new();
    seen.insert(id.clone());
    queue.push_back(id.clone());
    elems.push(id);

    let mut closed = true;
    while let Some(cur) = queue.pop_front() {
        for g in gens {
            let nxt = cur.compose(g);
            if seen.insert(nxt.clone()) {
                elems.push(nxt.clone());
                queue.push_back(nxt);
                if elems.len() >= max_size {
                    closed = false;
                    return (elems, closed);
                }
            }
        }
    }
    (elems, closed)
}

fn proj_normalize_vec(v: &[u8], q: u8) -> Vec<u8> {
    if q == 2 {
        return v.iter().map(|&x| x & 1).collect();
    }
    for &x in v {
        let xm = x % q;
        if xm != 0 {
            if xm == 1 {
                return v.iter().map(|&y| y % q).collect();
            }
            return v.iter().map(|&y| (2 * (y % q)) % q).collect();
        }
    }
    vec![0u8; v.len()]
}

/// Check if `M * v == lam * v (mod q)` for some nonzero `lam in 1..q`, returning `Some(lam)`.
fn stabilizes_proj(m: &FqMat, v: &[u8], q: u8) -> Option<u8> {
    let mv = m.mul_vec(v);
    for lam in 1..q {
        if mv
            .iter()
            .zip(v.iter())
            .all(|(&a, &b)| a == (lam * (b % q)) % q)
        {
            return Some(lam);
        }
    }
    None
}

fn preserves_forb_set(m: &FqMat, forb: &BTreeSet<Vec<u8>>, q: u8) -> bool {
    if forb.is_empty() {
        return true;
    }
    for v in forb {
        let mv = proj_normalize_vec(&m.mul_vec(v), q);
        if !forb.contains(&mv) {
            return false;
        }
    }
    true
}

// ---------------------------------------------------------------------------
// Target Spec JSON Deserialization
// ---------------------------------------------------------------------------

#[allow(non_snake_case)]
#[derive(Debug, Clone, Deserialize)]
pub struct BranchSpecJson {
    #[serde(default)]
    pub fixed_A0: Option<Vec<i64>>,
    #[serde(default)]
    pub fixed_B0: Option<Vec<i64>>,
    #[serde(default)]
    pub forbidden_A_vecs: Vec<Vec<i64>>,
    #[serde(default)]
    pub forbidden_B_vecs: Vec<Vec<i64>>,
}

#[derive(Debug, Clone, Deserialize)]
pub struct TargetSpecJson {
    pub q: u32,
    #[serde(rename = "Tc_dims")]
    pub tc_dims: [usize; 3],
    #[serde(rename = "Tc_entries_list")]
    pub tc_entries_list: Vec<[i64; 4]>,
    pub mode_perm: [usize; 3],
    pub branch_specs: Vec<BranchSpecJson>,
    #[serde(default)]
    pub lifts: Option<[Vec<Vec<i64>>; 3]>,
    #[serde(default)]
    pub orig_op: Option<String>,
    #[serde(default)]
    pub orig_n: Option<serde_json::Value>,
}

/// Summary & clauses generated by stabilizer `H` `C[:, 0]` canonicalization for one root branch.
#[allow(dead_code)]
#[derive(Debug, Clone)]
pub struct StabilizerC0Clauses {
    pub n_vars: usize,
    pub clauses: Vec<Vec<i32>>,
    pub stab_group_order: usize,
    pub eff_c_group_order: usize,
    pub selected_matrices: Vec<FqMat>,
    pub exact_orbit_count: Option<usize>,
}

/// Lex-order bit vector for `c in F_q^{d_C}` matching `encode_f2_rank` / `encode_f3_rank`.
fn vec_to_bits(v: &[u8], q: u8) -> Vec<u8> {
    if q == 2 {
        v.iter().map(|&x| x & 1).collect()
    } else {
        let mut out = Vec::with_capacity(2 * v.len());
        for &x in v {
            let xm = x % 3;
            out.push(if xm != 0 { 1 } else { 0 });
            out.push(if xm == 2 { 1 } else { 0 });
        }
        out
    }
}

/// Greedy selection of a minimal covering subset `S subseteq H_eff \ {I}` such that
/// `bits(c) <= bits(M * c)` for all `M in S` eliminates non-minimal `C[:, 0]` vectors.
fn select_lex_cover(h_eff: &[FqMat], d_c: usize, q: u8) -> (Vec<FqMat>, Option<usize>) {
    let non_id: Vec<FqMat> = h_eff
        .iter()
        .filter(|m| !m.is_identity())
        .cloned()
        .collect();
    if non_id.is_empty() {
        return (Vec::new(), None);
    }

    let total_vecs = (q as usize).checked_pow(d_c as u32);
    if let Some(n_vecs) = total_vecs {
        if n_vecs <= EXACT_ENUM_LIMIT {
            // Enumerate all vectors in F_q^{d_C}
            let mut vecs: Vec<Vec<u8>> = Vec::with_capacity(n_vecs);
            let mut bits: Vec<Vec<u8>> = Vec::with_capacity(n_vecs);
            for idx in 0..n_vecs {
                let mut v = vec![0u8; d_c];
                let mut x = idx;
                for i in (0..d_c).rev() {
                    v[i] = (x % (q as usize)) as u8;
                    x /= q as usize;
                }
                bits.push(vec_to_bits(&v, q));
                vecs.push(v);
            }

            // Compute for each M in non_id the set of vector indices strictly improved by M.
            let mut covers: Vec<Vec<usize>> = Vec::with_capacity(non_id.len());
            let mut non_minimal = vec![false; n_vecs];
            for m in &non_id {
                let mut cov = Vec::new();
                for idx in 0..n_vecs {
                    let mv = m.mul_vec(&vecs[idx]);
                    let mb = vec_to_bits(&mv, q);
                    if mb < bits[idx] {
                        cov.push(idx);
                        non_minimal[idx] = true;
                    }
                }
                covers.push(cov);
            }

            let orbit_count = non_minimal.iter().filter(|&&nm| !nm).count();
            let mut uncovered: Vec<bool> = non_minimal;
            let mut rem_count = uncovered.iter().filter(|&&u| u).count();
            let mut used = vec![false; non_id.len()];
            let mut selected = Vec::new();

            while rem_count > 0 && selected.len() < MAX_COVER_MATRICES {
                let mut best_i: Option<usize> = None;
                let mut best_gain = 0usize;
                let mut best_wt = usize::MAX;
                for (i, cov) in covers.iter().enumerate() {
                    if used[i] {
                        continue;
                    }
                    let gain = cov.iter().filter(|&&idx| uncovered[idx]).count();
                    if gain == 0 {
                        continue;
                    }
                    let wt = non_id[i].hamming_weight();
                    if gain > best_gain
                        || (gain == best_gain && wt < best_wt)
                        || (gain == best_gain
                            && wt == best_wt
                            && best_i.map_or(true, |bi| non_id[i] < non_id[bi]))
                    {
                        best_i = Some(i);
                        best_gain = gain;
                        best_wt = wt;
                    }
                }
                let Some(bi) = best_i else { break };
                used[bi] = true;
                for &idx in &covers[bi] {
                    if uncovered[idx] {
                        uncovered[idx] = false;
                        rem_count -= 1;
                    }
                }
                selected.push(non_id[bi].clone());
            }
            return (selected, Some(orbit_count));
        }
    }

    // Large d_C fallback: pick up to 16 lowest-weight non-identity elements (100% sound relaxation).
    let mut sorted = non_id;
    sorted.sort_by(|a, b| a.hamming_weight().cmp(&b.hamming_weight()).then_with(|| a.cmp(b)));
    sorted.truncate(16.min(MAX_COVER_MATRICES));
    (sorted, None)
}

// ---------------------------------------------------------------------------
// Exact Plain-LRAT Clause Emitters (Sinz/Knuth Lex, F2 Parity, F3 Linear)
// ---------------------------------------------------------------------------

struct CnfAcc {
    n_vars: usize,
    clauses: Vec<Vec<i32>>,
}

impl CnfAcc {
    fn new(start_n_vars: usize) -> Self {
        Self {
            n_vars: start_n_vars,
            clauses: Vec::new(),
        }
    }

    fn try_new_var(&mut self) -> Result<i32, String> {
        let next = self
            .n_vars
            .checked_add(1)
            .ok_or_else(|| "Stabilizer CNF variable count overflow".to_string())?;
        let id = i32::try_from(next)
            .map_err(|_| format!("Stabilizer CNF variable ID {next} exceeds i32::MAX"))?;
        self.n_vars = next;
        Ok(id)
    }

    fn add(&mut self, cl: Vec<i32>) {
        self.clauses.push(cl);
    }

    /// Sinz/Knuth non-strict lex-leader `xs <=_lex ys` (MSB at index 0).
    /// Filters out fixed coordinates where `xs[i] == ys[i]` so no duplicate-literal or
    /// tautological clauses (e.g. `[-v, -v, eq]` or `[-v, v]`) are ever emitted — strict
    /// LRAT checkers reject clauses containing duplicate literals.
    fn add_lex_le(&mut self, xs: &[i32], ys: &[i32]) -> Result<(), String> {
        if xs.len() != ys.len() {
            return Err(format!(
                "Stabilizer lex comparison length mismatch: xs={}, ys={}",
                xs.len(),
                ys.len()
            ));
        }
        let mut fx = Vec::with_capacity(xs.len());
        let mut fy = Vec::with_capacity(ys.len());
        for (&x, &y) in xs.iter().zip(ys.iter()) {
            if x != y {
                fx.push(x);
                fy.push(y);
            }
        }
        let k = fx.len();
        if k == 0 {
            return Ok(());
        }
        if k == 1 {
            if fx[0] == -fy[0] {
                self.add(vec![fy[0]]);
            } else {
                self.add(vec![-fx[0], fy[0]]);
            }
            return Ok(());
        }
        if fx[0] == -fy[0] {
            self.add(vec![fy[0]]);
            // When fx[0] == -fy[0], fx[0] and fy[0] are never equal, so lex succeeds at bit 0!
            return Ok(());
        }
        self.add(vec![-fx[0], fy[0]]);
        let mut prev_eq = self.try_new_var()?;
        self.add(vec![-fx[0], -fy[0], prev_eq]);
        self.add(vec![fx[0], fy[0], prev_eq]);
        for i in 1..(k - 1) {
            if fx[i] == -fy[i] {
                self.add(vec![-prev_eq, fy[i]]);
                return Ok(());
            }
            self.add(vec![-prev_eq, -fx[i], fy[i]]);
            let nxt_eq = self.try_new_var()?;
            self.add(vec![-prev_eq, -fx[i], -fy[i], nxt_eq]);
            self.add(vec![-prev_eq, fx[i], fy[i], nxt_eq]);
            prev_eq = nxt_eq;
        }
        if fx[k - 1] == -fy[k - 1] {
            self.add(vec![-prev_eq, fy[k - 1]]);
        } else {
            self.add(vec![-prev_eq, -fx[k - 1], fy[k - 1]]);
        }
        Ok(())
    }

    /// Exact Tseitin XOR chain over `lits`, returning `false_lit` if empty.
    fn add_parity(&mut self, lits: &[i32], false_lit: i32) -> Result<i32, String> {
        if lits.is_empty() {
            return Ok(false_lit);
        }
        let mut x = lits[0];
        for &y in &lits[1..] {
            let z = self.try_new_var()?;
            self.add(vec![-x, -y, -z]);
            self.add(vec![x, y, -z]);
            self.add(vec![x, -y, z]);
            self.add(vec![-x, y, z]);
            x = z;
        }
        Ok(x)
    }

    /// Exact `F_3` negation: `s = (-x) mod 3` (`s_nz = x_nz`, `s_neg = x_nz & !x_neg`).
    fn add_f3_neg(&mut self, x: (i32, i32)) -> Result<(i32, i32), String> {
        let (x_nz, x_neg) = x;
        let s_neg = self.try_new_var()?;
        // s_neg <-> (x_nz & !x_neg)
        self.add(vec![-s_neg, x_nz]);
        self.add(vec![-s_neg, -x_neg]);
        self.add(vec![s_neg, -x_nz, x_neg]);
        Ok((x_nz, s_neg))
    }

    /// Exact `F_3` binary addition/subtraction `s = (x + sign * y) mod 3` (`sign in {1, 2}`).
    /// Valid inputs satisfy `(nz | !neg)`; output `(s_nz, s_neg)` is guaranteed valid too.
    fn add_f3_add_or_sub(
        &mut self,
        x: (i32, i32),
        y: (i32, i32),
        is_sub: bool,
    ) -> Result<(i32, i32), String> {
        let s_nz = self.try_new_var()?;
        let s_neg = self.try_new_var()?;
        let lits = [x.0, x.1, y.0, y.1, s_nz, s_neg];
        // Exhaustive exact prime-implicate clauses for all valid (x, y) pairs (9 valid inputs).
        // We emit exact truth-table blocking clauses directly (verified exhaustively in unit tests!).
        let decode = |nz: u8, neg: u8| -> Option<u8> {
            match (nz, neg) {
                (0, 0) => Some(0),
                (1, 0) => Some(1),
                (1, 1) => Some(2),
                _ => None,
            }
        };
        // First forbid invalid output state (s_nz=0, s_neg=1)
        self.add(vec![s_nz, -s_neg]);
        for m in 0u8..64 {
            let x_nz = (m >> 0) & 1;
            let x_neg = (m >> 1) & 1;
            let y_nz = (m >> 2) & 1;
            let y_neg = (m >> 3) & 1;
            let o_nz = (m >> 4) & 1;
            let o_neg = (m >> 5) & 1;
            let (Some(vx), Some(vy), Some(vo)) =
                (decode(x_nz, x_neg), decode(y_nz, y_neg), decode(o_nz, o_neg))
            else {
                continue;
            };
            let want = if is_sub {
                (vx + 3 - vy) % 3
            } else {
                (vx + vy) % 3
            };
            if vo != want {
                // Block this exact (vx, vy, vo) combination:
                // Encode x in minimal form: 0 -> (x_nz=0), 1 -> (x_nz=1, x_neg=0), 2 -> (x_neg=1).
                let mut cl = Vec::with_capacity(6);
                match vx {
                    0 => cl.push(lits[0]),
                    1 => {
                        cl.push(-lits[0]);
                        cl.push(lits[1]);
                    }
                    2 => cl.push(-lits[1]),
                    _ => unreachable!(),
                }
                match vy {
                    0 => cl.push(lits[2]),
                    1 => {
                        cl.push(-lits[2]);
                        cl.push(lits[3]);
                    }
                    2 => cl.push(-lits[3]),
                    _ => unreachable!(),
                }
                match vo {
                    0 => cl.push(lits[4]),
                    1 => {
                        cl.push(-lits[4]);
                        cl.push(lits[5]);
                    }
                    2 => cl.push(-lits[5]),
                    _ => unreachable!(),
                }
                self.add(cl);
            }
        }
        Ok((s_nz, s_neg))
    }
}

/// Emit plain-LRAT `C[:, 0]` canonicalization clauses for a chosen matrix cover `selected`.
pub fn emit_c0_lex_clauses(
    q: u8,
    c0_f2: &[i32],
    c0_f3: &[(i32, i32)],
    selected: &[FqMat],
    start_n_vars: usize,
) -> Result<(usize, Vec<Vec<i32>>), String> {
    if selected.is_empty() {
        return Ok((start_n_vars, Vec::new()));
    }
    let mut acc = CnfAcc::new(start_n_vars);

    if q == 2 {
        let d_c = c0_f2.len();
        let true_lit = acc.try_new_var()?;
        acc.add(vec![true_lit]);
        let false_lit = -true_lit;
        let mut parity_cache: HashMap<Vec<u8>, i32> = HashMap::new();

        for m in selected {
            if m.d != d_c {
                return Err(format!(
                    "Stabilizer cover matrix dim {} != F2 d_c={d_c}",
                    m.d
                ));
            }
            let mut y_vars = Vec::with_capacity(d_c);
            for i in 0..d_c {
                let row: Vec<u8> = (0..d_c).map(|j| m.get(i, j) & 1).collect();
                let lit = if let Some(&cached) = parity_cache.get(&row) {
                    cached
                } else {
                    let terms: Vec<i32> = (0..d_c)
                        .filter(|&j| row[j] == 1)
                        .map(|j| c0_f2[j])
                        .collect();
                    let l = acc.add_parity(&terms, false_lit)?;
                    parity_cache.insert(row, l);
                    l
                };
                y_vars.push(lit);
            }
            acc.add_lex_le(c0_f2, &y_vars)?;
        }
    } else {
        let d_c = c0_f3.len();
        let zero_nz = acc.try_new_var()?;
        let zero_neg = acc.try_new_var()?;
        acc.add(vec![-zero_nz]);
        acc.add(vec![-zero_neg]);
        let zero_f3 = (zero_nz, zero_neg);

        let mut c0_bits = Vec::with_capacity(2 * d_c);
        for &(nz, neg) in c0_f3 {
            c0_bits.push(nz);
            c0_bits.push(neg);
        }

        // Cache linear combinations keyed by full row vector in F_3^{d_C}
        let mut lin_cache: HashMap<Vec<u8>, (i32, i32)> = HashMap::new();
        for m in selected {
            if m.d != d_c {
                return Err(format!(
                    "Stabilizer cover matrix dim {} != F3 d_c={d_c}",
                    m.d
                ));
            }
            let mut y_bits = Vec::with_capacity(2 * d_c);
            for i in 0..d_c {
                let row: Vec<u8> = (0..d_c).map(|j| m.get(i, j) % 3).collect();
                let pair = if let Some(&cached) = lin_cache.get(&row) {
                    cached
                } else {
                    let terms: Vec<(usize, u8)> = row
                        .iter()
                        .enumerate()
                        .filter_map(|(j, &c)| (c != 0).then_some((j, c)))
                        .collect();
                    let val = if terms.is_empty() {
                        zero_f3
                    } else {
                        let (j0, c0) = terms[0];
                        let mut cur = if c0 == 1 {
                            c0_f3[j0]
                        } else {
                            acc.add_f3_neg(c0_f3[j0])?
                        };
                        for &(j, coeff) in &terms[1..] {
                            cur = acc.add_f3_add_or_sub(cur, c0_f3[j], coeff == 2)?;
                        }
                        cur
                    };
                    lin_cache.insert(row, val);
                    val
                };
                y_bits.push(pair.0);
                y_bits.push(pair.1);
            }
            acc.add_lex_le(&c0_bits, &y_bits)?;
        }
    }
    Ok((acc.n_vars, acc.clauses))
}

/// Extract `C[:, 0]` variable layout from `BaseBranchMeta`.
fn extract_c0_vars(meta: &BaseBranchMeta) -> Result<(Vec<i32>, Vec<(i32, i32)>), String> {
    let d_c = meta.layout.dims_abc[2];
    if meta.q == 2 {
        let mut vars = Vec::with_capacity(d_c);
        for &[vid, col, _] in &meta.layout.c_vars {
            if col == 0 {
                vars.push(vid as i32);
            }
        }
        if vars.len() != d_c {
            return Err(format!(
                "Expected {d_c} F2 C[:,0] vars in layout, got {}",
                vars.len()
            ));
        }
        Ok((vars, Vec::new()))
    } else if meta.q == 3 {
        let mut pairs = Vec::with_capacity(d_c);
        let mut cur_nz: Option<i32> = None;
        for &[vid, col, is_nz] in &meta.layout.c_vars {
            if col == 0 {
                if is_nz == 1 {
                    cur_nz = Some(vid as i32);
                } else {
                    let nz = cur_nz
                        .take()
                        .ok_or_else(|| "Unpaired F3 neg var in C layout".to_string())?;
                    pairs.push((nz, vid as i32));
                }
            }
        }
        if pairs.len() != d_c || cur_nz.is_some() {
            return Err(format!(
                "Expected {d_c} F3 C[:,0] var pairs in layout, got {}",
                pairs.len()
            ));
        }
        Ok((Vec::new(), pairs))
    } else {
        Err(format!("Unsupported field q={}", meta.q))
    }
}

/// Compute the full ambient automorphism group `G` for a target spec once (reusable across all branches).
pub struct TargetAutGroup {
    pub q: u8,
    pub tp: FqTensor,
    pub elements: Vec<AutTriple>,
    pub closed_completely: bool,
    spec: TargetSpecJson,
}

impl TargetAutGroup {
    #[allow(dead_code)]
    pub fn load_from_spec_file(spec_path: &Path) -> Result<Self, String> {
        let raw = fs::read_to_string(spec_path)
            .map_err(|e| format!("Failed to read target spec {}: {e}", spec_path.display()))?;
        let spec: TargetSpecJson = serde_json::from_str(&raw)
            .map_err(|e| format!("Failed to parse target spec {}: {e}", spec_path.display()))?;
        Self::from_spec(spec)
    }

    /// Construct the ambient automorphism group purely in memory from a freshly reconstructed
    /// `TargetContext` (zero untrusted disk spec cache reads).
    pub fn from_context(ctx: &crate::tensor::TargetContext) -> Result<Self, String> {
        let branch_specs = ctx
            .branch_specs
            .iter()
            .map(|b| BranchSpecJson {
                fixed_A0: b.fixed_a0.clone(),
                fixed_B0: b.fixed_b0.clone(),
                forbidden_A_vecs: b.forbidden_a_vecs.clone(),
                forbidden_B_vecs: b.forbidden_b_vecs.clone(),
            })
            .collect();
        let lifts = ctx.lifts.as_ref().map(|l| {
            [
                l[0].iter()
                    .map(|r| r.iter().map(|&x| x as i64).collect())
                    .collect(),
                l[1].iter()
                    .map(|r| r.iter().map(|&x| x as i64).collect())
                    .collect(),
                l[2].iter()
                    .map(|r| r.iter().map(|&x| x as i64).collect())
                    .collect(),
            ]
        });
        let spec = TargetSpecJson {
            q: ctx.q,
            tc_dims: ctx.tc.dims,
            tc_entries_list: ctx.tc.entries_list(),
            mode_perm: ctx.mode_perm,
            branch_specs,
            lifts,
            orig_op: ctx.orig_op.clone(),
            orig_n: ctx.orig_n.clone(),
        };
        Self::from_spec(spec)
    }

    pub fn from_spec(spec: TargetSpecJson) -> Result<Self, String> {
        if spec.q != 2 && spec.q != 3 {
            return Err(format!("Unsupported field q={} for stabilizer H", spec.q));
        }
        let q = spec.q as u8;
        let tp = FqTensor::from_permuted(spec.tc_dims, &spec.tc_entries_list, spec.mode_perm, q);

        let mut gens: Vec<AutTriple> = Vec::new();
        if let (Some(op), Some(n_val), Some(lifts_i64)) =
            (spec.orig_op.as_deref(), spec.orig_n.as_ref(), spec.lifts.as_ref())
        {
            if let Some(n) = n_val.as_u64() {
                let qi = q as i64;
                let lifts_u8: [Vec<Vec<u8>>; 3] = [
                    lifts_i64[0]
                        .iter()
                        .map(|r| r.iter().map(|&x| x.rem_euclid(qi) as u8).collect())
                        .collect(),
                    lifts_i64[1]
                        .iter()
                        .map(|r| r.iter().map(|&x| x.rem_euclid(qi) as u8).collect())
                        .collect(),
                    lifts_i64[2]
                        .iter()
                        .map(|r| r.iter().map(|&x| x.rem_euclid(qi) as u8).collect())
                        .collect(),
                ];
                gens.extend(discover_structured_auts(
                    op,
                    n as usize,
                    q,
                    &tp,
                    &lifts_u8,
                    spec.mode_perm,
                ));
            }
        }
        // Always supplement with generic small-tensor automorphism discovery (essential for peeled cores).
        let gen_small = discover_generic_small_auts(&tp);
        let mut seen: HashSet<AutTriple> = gens.iter().cloned().collect();
        for g in gen_small {
            if seen.insert(g.clone()) {
                gens.push(g);
            }
        }
        let (elements, closed_completely) = close_group_bfs(tp.dims, q, &gens, MAX_GROUP_CLOSURE);
        Ok(Self {
            q,
            tp,
            elements,
            closed_completely,
            spec,
        })
    }

    /// Compute the exact verified stabilizer `H` and effective `C[:, 0]` group `H_eff` for `branch_id`.
    ///
    /// Soundness invariants (`stab-h-v2`):
    /// - Over `F_2`: requires at least one fixed nonzero anchor (`fixed_A0` or `fixed_B0`) so
    ///   `lex_start_col >= 1` separates column 0 from the lex-ordered tail. Every nonzero scalar
    ///   in `F_2` is `1`, so free-input projective normalization introduces no sign multiplier.
    /// - Over `F_3`: STRICTLY requires BOTH `fixed_A0` and `fixed_B0` to be fixed nonzero
    ///   projectively normalized vectors (first nonzero coordinate == 1). Single-fixed-input
    ///   ternary branches are rejected (return trivial `(1, [I])`) because a free normalized
    ///   input `b` can acquire a normalization scalar `s(Q b) = -1` under `(P, Q, S)` that
    ///   cannot be folded into a constant multiplier on `C[:, 0]` (see 2026-12-28 audit §1.1).
    /// Compute the exact verified stabilizer elements `H` (each with `(lA, lB, eff_mc)`)
    /// and effective `C[:, 0]` group `H_eff` for `branch_id`.
    ///
    /// Soundness invariants (`stab-h-v2`):
    /// - Over `F_2`: requires at least one fixed nonzero anchor (`fixed_A0` or `fixed_B0`) so
    ///   `lex_start_col >= 1` separates column 0 from the lex-ordered tail. Every nonzero scalar
    ///   in `F_2` is `1`, so free-input projective normalization introduces no sign multiplier.
    /// - Over `F_3`: STRICTLY requires BOTH `fixed_A0` and `fixed_B0` to be fixed nonzero
    ///   projectively normalized vectors (first nonzero coordinate == 1). Single-fixed-input
    ///   ternary branches are rejected (return trivial `([I], [I])`) because a free normalized
    ///   input `b` can acquire a normalization scalar `s(Q b) = -1` under `(P, Q, S)` that
    ///   cannot be folded into a constant multiplier on `C[:, 0]` (see 2026-12-28 audit §1.1).
    pub fn branch_stabilizer_elements(
        &self,
        branch_id: usize,
    ) -> Result<(Vec<(AutTriple, u8, u8, FqMat)>, Vec<FqMat>), String> {
        let sp = self
            .spec
            .branch_specs
            .get(branch_id)
            .ok_or_else(|| format!("branch_id {branch_id} out of range"))?;
        let q = self.q;
        let qi = q as i64;
        let trivial = || {
            let id_t = AutTriple::identity(self.tp.dims, q);
            let id_c = FqMat::identity(self.tp.dims[2], q);
            (vec![(id_t, 1, 1, id_c.clone())], vec![id_c])
        };

        // Soundness guard: stabilizer canonicalization on C[:,0] requires column 0 to be separated
        // from lex-ordered tail columns (i.e., fixed_A0 or fixed_B0 set => lex_start_col >= 1).
        if sp.fixed_A0.is_none() && sp.fixed_B0.is_none() {
            return Ok(trivial());
        }

        // CRITICAL AUDIT FIX (§1.1): over F_3, reject single-fixed-input (free A or free B)
        // branches unless BOTH anchors are fixed nonzero normalized vectors.
        if q == 3 && (sp.fixed_A0.is_none() || sp.fixed_B0.is_none()) {
            return Ok(trivial());
        }

        let fixed_a0: Option<Vec<u8>> = sp
            .fixed_A0
            .as_ref()
            .map(|v| v.iter().map(|&x| x.rem_euclid(qi) as u8).collect());
        let fixed_b0: Option<Vec<u8>> = sp
            .fixed_B0
            .as_ref()
            .map(|v| v.iter().map(|&x| x.rem_euclid(qi) as u8).collect());

        // Validate fixed anchors are nonzero (and projectively normalized over F_3).
        let valid_anchor = |v: &[u8], dim: usize| -> bool {
            if v.len() != dim {
                return false;
            }
            let Some(&first_nz) = v.iter().find(|&&x| x != 0) else {
                return false;
            };
            if q == 3 && first_nz != 1 {
                return false;
            }
            true
        };
        if let Some(ref a0) = fixed_a0 {
            if !valid_anchor(a0, self.tp.dims[0]) {
                return Ok(trivial());
            }
        }
        if let Some(ref b0) = fixed_b0 {
            if !valid_anchor(b0, self.tp.dims[1]) {
                return Ok(trivial());
            }
        }
        let forb_a: BTreeSet<Vec<u8>> = sp
            .forbidden_A_vecs
            .iter()
            .map(|v| {
                let u: Vec<u8> = v.iter().map(|&x| x.rem_euclid(qi) as u8).collect();
                proj_normalize_vec(&u, q)
            })
            .collect();
        let forb_b: BTreeSet<Vec<u8>> = sp
            .forbidden_B_vecs
            .iter()
            .map(|v| {
                let u: Vec<u8> = v.iter().map(|&x| x.rem_euclid(qi) as u8).collect();
                proj_normalize_vec(&u, q)
            })
            .collect();

        let check_elem = |g: &AutTriple| -> Option<(u8, u8, FqMat)> {
            let la = match &fixed_a0 {
                Some(a0) => stabilizes_proj(&g.ma, a0, q)?,
                None => 1,
            };
            let lb = match &fixed_b0 {
                Some(b0) => stabilizes_proj(&g.mb, b0, q)?,
                None => 1,
            };
            if !preserves_forb_set(&g.ma, &forb_a, q) {
                return None;
            }
            if !preserves_forb_set(&g.mb, &forb_b, q) {
                return None;
            }
            // Induced action on C[:,0]: (lA * lB) * M_C (mod q)
            let eff_scale = (la * lb) % q;
            Some((la, lb, g.mc.scale(eff_scale)))
        };

        let mut stab_elems: Vec<AutTriple> = Vec::new();
        for g in &self.elements {
            if check_elem(g).is_some() {
                stab_elems.push(g.clone());
            }
        }

        // If the ambient group BFS hit MAX_GROUP_CLOSURE, explicitly close H under composition
        // to guarantee the subgroup closure hypothesis `hHcomp` of Lean 4 theorem
        // `stabilizer_c0_canonicalization_sound`!
        let final_stab = if self.closed_completely {
            stab_elems
        } else {
            let (closed_h, ok) = close_group_bfs(self.tp.dims, q, &stab_elems, MAX_STAB_CLOSURE);
            if !ok {
                // Fail-closed: if we cannot prove finite subgroup closure, emit no clauses.
                return Ok(trivial());
            }
            closed_h
        };

        // Zero-trust re-verification of every retained stabilizer element
        let mut eff_set: BTreeSet<FqMat> = BTreeSet::new();
        let mut verified_h: Vec<(AutTriple, u8, u8, FqMat)> = Vec::with_capacity(final_stab.len());
        for h in final_stab {
            if !self.tp.verify_aut(&h.ma, &h.mb, &h.mc) {
                return Err("Internal error: unverified automorphism in stabilizer H".into());
            }
            let (la, lb, eff) = check_elem(&h).ok_or_else(|| {
                "Internal error: stabilizer element failed invariant re-check".to_string()
            })?;
            eff_set.insert(eff.clone());
            verified_h.push((h, la, lb, eff));
        }

        let eff_vec: Vec<FqMat> = eff_set.into_iter().collect();
        Ok((verified_h, eff_vec))
    }

    pub fn branch_stabilizer_eff_c(
        &self,
        branch_id: usize,
    ) -> Result<(usize, Vec<FqMat>), String> {
        let (h, eff) = self.branch_stabilizer_elements(branch_id)?;
        Ok((h.len(), eff))
    }

    /// Build complete plain-LRAT `C[:, 0]` canonicalization clauses for `branch_id` starting
    /// at variable ID `start_n_vars + 1`.
    pub fn build_branch_c0_clauses(
        &self,
        meta: &BaseBranchMeta,
        start_n_vars: usize,
    ) -> Result<StabilizerC0Clauses, String> {
        let (stab_order, eff_c) = self.branch_stabilizer_eff_c(meta.branch_id)?;
        let eff_order = eff_c.len();
        if eff_order <= 1 {
            return Ok(StabilizerC0Clauses {
                n_vars: start_n_vars,
                clauses: Vec::new(),
                stab_group_order: stab_order,
                eff_c_group_order: eff_order,
                selected_matrices: Vec::new(),
                exact_orbit_count: None,
            });
        }
        let d_c = meta.layout.dims_abc[2];
        let (selected, exact_orbits) = select_lex_cover(&eff_c, d_c, self.q);
        let (c0_f2, c0_f3) = extract_c0_vars(meta)?;
        let (n_vars, clauses) =
            emit_c0_lex_clauses(self.q, &c0_f2, &c0_f3, &selected, start_n_vars)?;
        Ok(StabilizerC0Clauses {
            n_vars,
            clauses,
            stab_group_order: stab_order,
            eff_c_group_order: eff_order,
            selected_matrices: selected,
            exact_orbit_count: exact_orbits,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use nodus::{Lit, SolveBudget, SolveStatus, Solver, SolverConfig};

    fn solve_sat(n_vars: usize, clauses: &[Vec<i32>], units: &[i32]) -> bool {
        let mut solver = Solver::new(n_vars, SolverConfig::default());
        for cl in clauses {
            let lits: Vec<Lit> = cl
                .iter()
                .map(|&x| {
                    let v = x.unsigned_abs() - 1;
                    if x > 0 { Lit::pos(v) } else { Lit::neg(v) }
                })
                .collect();
            solver.add_clause(&lits);
        }
        for &u in units {
            let v = u.unsigned_abs() - 1;
            let l = if u > 0 { Lit::pos(v) } else { Lit::neg(v) };
            solver.add_clause(&[l]);
        }
        solver.solve(SolveBudget::default()) == SolveStatus::Sat
    }

    #[test]
    fn lex_le_exhaustive_k1_to_k4() {
        for k in 1..=4 {
            let mut acc = CnfAcc::new(2 * k);
            let xs: Vec<i32> = (1..=(k as i32)).collect();
            let ys: Vec<i32> = ((k as i32 + 1)..=(2 * k as i32)).collect();
            acc.add_lex_le(&xs, &ys).unwrap();
            for a in 0..(1usize << k) {
                for b in 0..(1usize << k) {
                    let mut units = Vec::with_capacity(2 * k);
                    for i in 0..k {
                        let bit_a = (a >> (k - 1 - i)) & 1;
                        let bit_b = (b >> (k - 1 - i)) & 1;
                        units.push(if bit_a == 1 { xs[i] } else { -xs[i] });
                        units.push(if bit_b == 1 { ys[i] } else { -ys[i] });
                    }
                    assert_eq!(
                        solve_sat(acc.n_vars, &acc.clauses, &units),
                        a <= b,
                        "k={k} a={a} b={b}"
                    );
                }
            }
        }
    }

    #[test]
    fn f3_gates_exhaustive_truth_table() {
        let enc_f3 = |v: u8, p: (i32, i32)| -> [i32; 2] {
            match v % 3 {
                0 => [-p.0, -p.1],
                1 => [p.0, -p.1],
                2 => [p.0, p.1],
                _ => unreachable!(),
            }
        };
        let enc_raw_bits = |bits: u8, p: (i32, i32)| -> [i32; 2] {
            [
                if (bits & 1) != 0 { p.0 } else { -p.0 },
                if ((bits >> 1) & 1) != 0 { p.1 } else { -p.1 },
            ]
        };
        // Test neg across ALL 4 output bit patterns (including illegal (0, 1))
        {
            let mut acc = CnfAcc::new(2);
            acc.add(vec![1, -2]);
            let s = acc.add_f3_neg((1, 2)).unwrap();
            for vx in 0u8..3 {
                for out_bits in 0u8..4 {
                    let mut units = Vec::new();
                    units.extend_from_slice(&enc_f3(vx, (1, 2)));
                    units.extend_from_slice(&enc_raw_bits(out_bits, s));
                    let want = match out_bits {
                        0 => (3 - vx) % 3 == 0,
                        1 => (3 - vx) % 3 == 1,
                        3 => (3 - vx) % 3 == 2,
                        2 => false, // illegal (nz=0, neg=1) MUST be rejected
                        _ => unreachable!(),
                    };
                    assert_eq!(solve_sat(acc.n_vars, &acc.clauses, &units), want);
                }
            }
        }
        // Test add2 and sub2 across ALL 9 legal inputs and ALL 4 output bit patterns
        for is_sub in [false, true] {
            let mut acc = CnfAcc::new(4);
            acc.add(vec![1, -2]);
            acc.add(vec![3, -4]);
            let s = acc.add_f3_add_or_sub((1, 2), (3, 4), is_sub).unwrap();
            for vx in 0u8..3 {
                for vy in 0u8..3 {
                    let exp = if is_sub {
                        (vx + 3 - vy) % 3
                    } else {
                        (vx + vy) % 3
                    };
                    for out_bits in 0u8..4 {
                        let mut units = Vec::new();
                        units.extend_from_slice(&enc_f3(vx, (1, 2)));
                        units.extend_from_slice(&enc_f3(vy, (3, 4)));
                        units.extend_from_slice(&enc_raw_bits(out_bits, s));
                        let want = match out_bits {
                            0 => exp == 0,
                            1 => exp == 1,
                            3 => exp == 2,
                            2 => false, // illegal (nz=0, neg=1) MUST be rejected
                            _ => unreachable!(),
                        };
                        assert_eq!(
                            solve_sat(acc.n_vars, &acc.clauses, &units),
                            want,
                            "is_sub={is_sub} vx={vx} vy={vy} out_bits={out_bits}"
                        );
                    }
                }
            }
        }
    }

    /// Regression test for Astra mathematical referee audit §1.1 CRITICAL SOUNDNESS BUG:
    /// Over F_3, dims (1,1,1), T_{000} = 2, r = 1, fixed A_0 = (1), free B_0 (and symmetric
    /// free A_0, fixed B_0 = (1)).
    /// The unique normalized decomposition is (1, 1, 2), so the root MUST remain SAT.
    /// The old single-fixed-input rule mistook (1, 2, 2) in Aut(T) for eff_scale = 1*1*2 = 2
    /// on C[:, 0], forcing c_0 <=_lex 2*c_0 and turning the unique witness c_0 = 2 UNSAT.
    #[test]
    fn astra_f3_free_b_counterexample_stays_sat() {
        use crate::encoder::{decode_factors, encode_f3_rank, extract_var_layout, verify_decomposition};
        use crate::tensor::IntTensor;
        use std::collections::BTreeMap;

        let mut entries = BTreeMap::new();
        entries.insert((0usize, 0usize, 0usize), 2i64);
        let tc = IntTensor {
            name: "astra_f3_1x1x1".into(),
            dims: [1, 1, 1],
            entries,
        };

        for (fixed_a, fixed_b) in [(Some(vec![1i64]), None), (None, Some(vec![1i64]))] {
            let spec = TargetSpecJson {
                q: 3,
                tc_dims: [1, 1, 1],
                tc_entries_list: vec![[0, 0, 0, 2]],
                mode_perm: [0, 1, 2],
                branch_specs: vec![BranchSpecJson {
                    fixed_A0: fixed_a.clone(),
                    fixed_B0: fixed_b.clone(),
                    forbidden_A_vecs: vec![],
                    forbidden_B_vecs: vec![],
                }],
                lifts: None,
                orig_op: None,
                orig_n: None,
            };
            let aut = TargetAutGroup::from_spec(spec).unwrap();
            // Ambient automorphism group discovers (1, 2, 2) and (2, 1, 2) and (2, 2, 1), order 4!
            assert!(
                aut.elements.len() >= 2,
                "Expected nontrivial ambient Aut(T) on 1x1x1 F_3 tensor"
            );

            // Fixed stab-h-v2 MUST reject free ternary input and emit trivial stabilizer (1, [I]).
            let (stab_order, eff_c) = aut.branch_stabilizer_eff_c(0).unwrap();
            assert_eq!(stab_order, 1);
            assert_eq!(eff_c.len(), 1);
            assert!(eff_c[0].is_identity());

            // Encode full F_3 rank-1 CNF + stab-h-v2 clauses and confirm SAT with unique witness (1,1,2).
            let enc = encode_f3_rank(
                &tc,
                1,
                false,
                fixed_a.as_deref(),
                fixed_b.as_deref(),
                &[],
                &[],
                1,
                Some([0, 1, 2]),
            );
            let meta = BaseBranchMeta {
                target_id: "astra_f3_1x1x1".into(),
                branch_id: 0,
                assume_minimal: false,
                q: 3,
                core_rank: 1,
                peel_cost: 0,
                implied_full_lb_if_unsat: 2,
                n_vars: enc.cnf.n_vars,
                n_base_clauses: enc.cnf.clauses.len(),
                n_total_branches: 1,
                layout: extract_var_layout(&enc),
            };
            let stab = aut.build_branch_c0_clauses(&meta, enc.cnf.n_vars).unwrap();
            assert!(stab.clauses.is_empty());

            let mut all_clauses = enc.cnf.clauses.clone();
            all_clauses.extend(stab.clauses);
            let mut solver = Solver::new(stab.n_vars, SolverConfig::default());
            for cl in &all_clauses {
                let lits: Vec<Lit> = cl
                    .iter()
                    .map(|&x| {
                        let v = x.unsigned_abs() - 1;
                        if x > 0 { Lit::pos(v) } else { Lit::neg(v) }
                    })
                    .collect();
                solver.add_clause(&lits);
            }
            assert_eq!(
                solver.solve(SolveBudget::default()),
                SolveStatus::Sat,
                "Astra F_3 counterexample MUST be SAT for fixed_a={fixed_a:?}, fixed_b={fixed_b:?}"
            );
            let mut model_map = HashMap::new();
            for v in 0..(stab.n_vars as u32) {
                if let Some(b) = solver.value(Lit::pos(v)) {
                    model_map.insert((v + 1) as i32, b);
                }
            }
            let (u, v, w) = decode_factors(&enc, &model_map).unwrap();
            assert_eq!(u, vec![vec![1]]);
            assert_eq!(v, vec![vec![1]]);
            assert_eq!(w, vec![vec![2]]);
            assert!(verify_decomposition(&tc, &[u, v, w], 1, 3));
        }

        // Also verify that when BOTH fixed_A0 = (1) and fixed_B0 = (1) are fixed over F_3,
        // the stabilizer preserves (1, 1, 2) and STILL stays SAT!
        let spec_both = TargetSpecJson {
            q: 3,
            tc_dims: [1, 1, 1],
            tc_entries_list: vec![[0, 0, 0, 2]],
            mode_perm: [0, 1, 2],
            branch_specs: vec![BranchSpecJson {
                fixed_A0: Some(vec![1]),
                fixed_B0: Some(vec![1]),
                forbidden_A_vecs: vec![],
                forbidden_B_vecs: vec![],
            }],
            lifts: None,
            orig_op: None,
            orig_n: None,
        };
        let aut_both = TargetAutGroup::from_spec(spec_both).unwrap();
        let (_so, eff_both) = aut_both.branch_stabilizer_eff_c(0).unwrap();
        // Every (lA, lB, S) preserving T_{000}=2 has lA*lB*S = 1 mod 3, so eff_c = {I}!
        assert_eq!(eff_both.len(), 1);
        assert!(eff_both[0].is_identity());
    }

    #[test]
    fn c0_lex_cover_exact_on_group() {
        // Cyclic shift group of order 3 on F_2^3: orbits of {0..7} have 4 representatives: 000, 001, 011, 111.
        let mut s1 = FqMat { d: 3, q: 2, data: vec![0; 9] };
        s1.set(0, 1, 1);
        s1.set(1, 2, 1);
        s1.set(2, 0, 1);
        let s2 = s1.mul(&s1);
        let h_eff = vec![FqMat::identity(3, 2), s1, s2];
        let (selected, orbits) = select_lex_cover(&h_eff, 3, 2);
        assert_eq!(orbits, Some(4));
        assert_eq!(selected.len(), 2);
        let (nv, cls) = emit_c0_lex_clauses(2, &[1, 2, 3], &[], &selected, 3).unwrap();
        let mut sat_count = 0usize;
        for m in 0u8..8 {
            let units = [
                if (m >> 2) & 1 == 1 { 1 } else { -1 },
                if (m >> 1) & 1 == 1 { 2 } else { -2 },
                if (m >> 0) & 1 == 1 { 3 } else { -3 },
            ];
            if solve_sat(nv, &cls, &units) {
                sat_count += 1;
            }
        }
        assert_eq!(sat_count, 4);
    }

    #[test]
    fn add_lex_le_never_emits_duplicate_or_tautological_literals_when_fixed_coords_match() {
        // Matrix fixing coordinate 0 (row 0 = e_0) and swapping coordinates 1 and 2:
        // xs[0] == ys[0] must be skipped cleanly without emitting [-1, -1, eq] or [-1, 1].
        let mut swap12 = FqMat::identity(3, 2);
        swap12.set(1, 1, 0);
        swap12.set(2, 2, 0);
        swap12.set(1, 2, 1);
        swap12.set(2, 1, 1);
        let (nv, cls) = emit_c0_lex_clauses(2, &[1, 2, 3], &[], &[swap12], 3).unwrap();
        for cl in &cls {
            let mut seen = HashSet::new();
            for &lit in cl {
                assert!(seen.insert(lit), "Duplicate literal {lit} in clause {cl:?}");
                assert!(
                    !seen.contains(&-lit),
                    "Tautological literal pair ({lit}, {}) in clause {cl:?}",
                    -lit
                );
            }
        }
        // Exhaustively verify semantics: (x0, x1, x2) <=_lex (x0, x2, x1) iff x1 <= x2 (6 of 8 states)
        let mut sat_count = 0usize;
        for m in 0u8..8 {
            let x0 = (m >> 2) & 1;
            let x1 = (m >> 1) & 1;
            let x2 = m & 1;
            let units = [
                if x0 == 1 { 1 } else { -1 },
                if x1 == 1 { 2 } else { -2 },
                if x2 == 1 { 3 } else { -3 },
            ];
            let sat = solve_sat(nv, &cls, &units);
            assert_eq!(sat, x1 <= x2, "m={m:03b}");
            if sat {
                sat_count += 1;
            }
        }
        assert_eq!(sat_count, 6);
    }

    #[test]
    fn h6_stabilizer_build_branch_c0_clauses_overflow_returns_err_without_panic() {
        use crate::encoder::{encode_f2_rank, extract_var_layout};
        use crate::tensor::IntTensor;
        use std::collections::BTreeMap;

        // 1. Direct emit_c0_lex_clauses with nonempty cover at start_n_vars = i32::MAX (and i32::MAX - 1)
        //    must return Err cleanly for BOTH F_2 and F_3 with zero panic.
        let mut swap12 = FqMat::identity(3, 2);
        swap12.set(1, 1, 0);
        swap12.set(2, 2, 0);
        swap12.set(1, 2, 1);
        swap12.set(2, 1, 1);
        for start in [i32::MAX as usize, (i32::MAX as usize) - 1] {
            let err_f2 = emit_c0_lex_clauses(2, &[1, 2, 3], &[], &[swap12.clone()], start)
                .expect_err("F2 emit_c0_lex_clauses MUST return Err near i32::MAX");
            assert!(err_f2.contains("i32::MAX"), "Unexpected F2 error: {err_f2}");
        }
        let mut neg_c = FqMat::identity(2, 3);
        neg_c.set(0, 0, 2);
        neg_c.set(1, 1, 2);
        for start in [i32::MAX as usize, (i32::MAX as usize) - 1] {
            let err_f3 =
                emit_c0_lex_clauses(3, &[], &[(1, 2), (3, 4)], &[neg_c.clone()], start)
                    .expect_err("F3 emit_c0_lex_clauses MUST return Err near i32::MAX");
            assert!(err_f3.contains("i32::MAX"), "Unexpected F3 error: {err_f3}");
        }

        // 2. Full TargetAutGroup::build_branch_c0_clauses on an F_2 tensor with a genuine
        //    nontrivial stabilizer cover (`1 ⊗ I_3` of dims 1x3x3 with fixed A_0=(1), B_0=(1,0,0):
        //    any M_B in GL_3(F_2) stabilizing e_0 induces M_C = M_B^{-T}, giving a large cover).
        let mut entries = BTreeMap::new();
        entries.insert((0usize, 0usize, 0usize), 1i64);
        entries.insert((0usize, 1usize, 1usize), 1i64);
        entries.insert((0usize, 2usize, 2usize), 1i64);
        let tc = IntTensor {
            name: "h6_f2_id_1x3x3".into(),
            dims: [1, 3, 3],
            entries,
        };
        let spec = TargetSpecJson {
            q: 2,
            tc_dims: [1, 3, 3],
            tc_entries_list: vec![[0, 0, 0, 1], [0, 1, 1, 1], [0, 2, 2, 1]],
            mode_perm: [0, 1, 2],
            branch_specs: vec![BranchSpecJson {
                fixed_A0: Some(vec![1]),
                fixed_B0: Some(vec![1, 0, 0]),
                forbidden_A_vecs: vec![],
                forbidden_B_vecs: vec![],
            }],
            lifts: None,
            orig_op: None,
            orig_n: None,
        };
        let aut = TargetAutGroup::from_spec(spec).unwrap();
        let (_stab_order, eff_c) = aut.branch_stabilizer_eff_c(0).unwrap();
        assert!(
            eff_c.len() > 1,
            "Expected nontrivial F2 stabilizer cover on 1x3x3 identity tensor, got {}",
            eff_c.len()
        );
        let enc = encode_f2_rank(
            &tc,
            3,
            false,
            Some(&[1]),
            Some(&[1, 0, 0]),
            &[],
            &[],
            1,
            Some([0, 1, 2]),
        );
        let meta = BaseBranchMeta {
            target_id: "h6_f2_id_1x3x3".into(),
            branch_id: 0,
            assume_minimal: false,
            q: 2,
            core_rank: 3,
            peel_cost: 0,
            implied_full_lb_if_unsat: 4,
            n_vars: enc.cnf.n_vars,
            n_base_clauses: enc.cnf.clauses.len(),
            n_total_branches: 1,
            layout: extract_var_layout(&enc),
        };
        // Normal start_n_vars produces a nonempty cover and clauses.
        let ok = aut.build_branch_c0_clauses(&meta, enc.cnf.n_vars).unwrap();
        assert!(!ok.selected_matrices.is_empty());
        assert!(!ok.clauses.is_empty());

        // Overflow at start_n_vars = i32::MAX (and i32::MAX - 1) MUST return Err without panicking.
        for start in [i32::MAX as usize, (i32::MAX as usize) - 1] {
            let err = aut
                .build_branch_c0_clauses(&meta, start)
                .expect_err("build_branch_c0_clauses MUST return Err near i32::MAX");
            assert!(
                err.contains("i32::MAX"),
                "Expected i32::MAX overflow error, got: {err}"
            );
        }
    }
}
