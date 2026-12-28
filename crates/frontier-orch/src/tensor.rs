//! Pure-Rust Structured Tensor Algebra, Exact Concise Reduction, Verified Corner Peeling,
//! Automorphism Discovery, Orbit Branching, and Target Specification Registry.
//!
//! Zero Python dependencies — replaces `code/structured_tensors.py`, `code/peeling.py`,
//! and the target-spec / orbit-branching portions of `code/sat_tensor_rank.py` and
//! `tools/overnight_frontier_orchestrator.py`.

use crate::types::atomic_write_json;
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fs;
use std::path::Path;

pub type Mat = Vec<Vec<u8>>;
pub type AutGen = (Mat, Mat, Mat);

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IntTensor {
    pub name: String,
    pub dims: [usize; 3],
    pub entries: BTreeMap<(usize, usize, usize), i64>,
}

impl IntTensor {
    pub fn mod_q(&self, q: u32) -> Self {
        let qi = q as i64;
        let mut entries = BTreeMap::new();
        for (&k, &v) in &self.entries {
            let vm = v.rem_euclid(qi);
            if vm != 0 {
                entries.insert(k, vm);
            }
        }
        Self {
            name: format!("{}_mod{}", self.name, q),
            dims: self.dims,
            entries,
        }
    }

    pub fn entries_list(&self) -> Vec<[i64; 4]> {
        self.entries
            .iter()
            .map(|(&(a, b, c), &v)| [a as i64, b as i64, c as i64, v])
            .collect()
    }

    pub fn from_entries_list(name: String, dims: [usize; 3], list: &[[i64; 4]]) -> Self {
        let mut entries = BTreeMap::new();
        for &[a, b, c, val] in list {
            if val != 0 {
                entries.insert((a as usize, b as usize, c as usize), val);
            }
        }
        Self {
            name,
            dims,
            entries,
        }
    }
}

pub fn permute_tensor(t: &IntTensor, perm: [usize; 3]) -> IntTensor {
    let [p0, p1, p2] = perm;
    let new_dims = [t.dims[p0], t.dims[p1], t.dims[p2]];
    let mut new_entries = BTreeMap::new();
    for (&(a, b, c), &val) in &t.entries {
        let idx = [a, b, c];
        new_entries.insert((idx[p0], idx[p1], idx[p2]), val);
    }
    IntTensor {
        name: format!("{}_p{}{}{}", t.name, p0, p1, p2),
        dims: new_dims,
        entries: new_entries,
    }
}

/// Sort modes ascending by dimension so dA <= dB <= dC (minimizes auxiliary product vars).
pub fn canonical_mode_perm(dims: [usize; 3]) -> [usize; 3] {
    let mut order = [0usize, 1, 2];
    order.sort_by_key(|&i| (dims[i], i));
    order
}

// ---------------------------------------------------------------------------
// ISSAC '26 Structured Matrix Multiplication Tensors + Rectangular MM
// ---------------------------------------------------------------------------

fn sym_pack(i: usize, j: usize, n: usize) -> usize {
    let (a, b) = if i <= j { (i, j) } else { (j, i) };
    (a * (2 * n - a - 1)) / 2 + b
}

fn skew_pack(i: usize, j: usize, n: usize) -> usize {
    let (a, b) = if i <= j { (i, j) } else { (j, i) };
    (a * (2 * n - a - 1)) / 2 + (b - a - 1)
}

fn struct_dim(s: &str, n: usize) -> Result<usize, String> {
    match s {
        "g" => n
            .checked_mul(n)
            .ok_or_else(|| format!("Structured dimension overflow for g({n})")),
        "u" | "l" | "s" | "w" => n
            .checked_add(1)
            .and_then(|n1| n.checked_mul(n1))
            .map(|p| p / 2)
            .ok_or_else(|| format!("Structured dimension overflow for {s}({n})")),
        "k" => n
            .checked_sub(1)
            .and_then(|nm1| n.checked_mul(nm1))
            .map(|p| p / 2)
            .ok_or_else(|| format!("Structured dimension overflow for k({n})")),
        _ => Err(format!("Unknown structure '{s}'")),
    }
}

fn entry_policy(s: &str, i: usize, j: usize, n: usize) -> Option<(usize, i64)> {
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

pub fn mul_op_spec(op: &str) -> Option<(&'static str, &'static str, bool)> {
    // Returns (a_struct, b_struct, is_packed_upper_output)
    match op {
        "gg" => Some(("g", "g", false)),
        "ug" => Some(("u", "g", false)),
        "sg" => Some(("s", "g", false)),
        "kg" => Some(("k", "g", false)),
        "wg" => Some(("w", "g", false)),
        "uu" => Some(("u", "u", true)),
        "us" => Some(("u", "s", false)),
        "uk" => Some(("u", "k", false)),
        "uw" => Some(("u", "w", false)),
        "ul" => Some(("u", "l", false)),
        "ss" => Some(("s", "s", false)),
        "sk" => Some(("s", "k", false)),
        "sw" => Some(("s", "w", false)),
        "kk" => Some(("k", "k", false)),
        "ww" => Some(("w", "w", false)),
        _ => None,
    }
}

pub fn t_op_spec(op: &str) -> Option<&'static str> {
    match op {
        "gt" => Some("g"),
        "ut" => Some("u"),
        "st" => Some("s"),
        "kt" => Some("k"),
        "wt" => Some("w"),
        _ => None,
    }
}

pub fn build_structured_tensor(op: &str, n: usize) -> Result<IntTensor, String> {
    let mut entries: BTreeMap<(usize, usize, usize), i64> = BTreeMap::new();
    if let Some((a_s, b_s, packed_upper)) = mul_op_spec(op) {
        let d_u = struct_dim(a_s, n)?;
        let d_v = struct_dim(b_s, n)?;
        let d_w = if packed_upper {
            struct_dim("s", n)?
        } else {
            struct_dim("g", n)?
        };
        for i in 0..n {
            for k in 0..n {
                if packed_upper && i > k {
                    continue;
                }
                let c_idx = if packed_upper {
                    sym_pack(i, k, n)
                } else {
                    i.checked_mul(n)
                        .and_then(|v| v.checked_add(k))
                        .ok_or_else(|| format!("Structured output index overflow for {op}{n}"))?
                };
                for j in 0..n {
                    let Some((a_idx, s_a)) = entry_policy(a_s, i, j, n) else {
                        continue;
                    };
                    let Some((b_idx, s_b)) = entry_policy(b_s, j, k, n) else {
                        continue;
                    };
                    let prod = s_a
                        .checked_mul(s_b)
                        .ok_or_else(|| format!("Tensor coefficient overflow for {op}{n}"))?;
                    let slot = entries.entry((a_idx, b_idx, c_idx)).or_insert(0);
                    *slot = slot
                        .checked_add(prod)
                        .ok_or_else(|| format!("Tensor entry accumulation overflow for {op}{n}"))?;
                }
            }
        }
        entries.retain(|_, &mut v| v != 0);
        return Ok(IntTensor {
            name: format!("{op}{n}"),
            dims: [d_u, d_v, d_w],
            entries,
        });
    }
    if let Some(s) = t_op_spec(op) {
        let d_u = struct_dim(s, n)?;
        let d_v = d_u;
        let d_w = struct_dim("s", n)?;
        for i in 0..n {
            for k in i..n {
                let c_idx = sym_pack(i, k, n);
                for j in 0..n {
                    let Some((a_idx, s_a)) = entry_policy(s, i, j, n) else {
                        continue;
                    };
                    let Some((b_idx, s_b)) = entry_policy(s, k, j, n) else {
                        continue;
                    };
                    let prod = s_a
                        .checked_mul(s_b)
                        .ok_or_else(|| format!("Tensor coefficient overflow for {op}{n}"))?;
                    let slot = entries.entry((a_idx, b_idx, c_idx)).or_insert(0);
                    *slot = slot
                        .checked_add(prod)
                        .ok_or_else(|| format!("Tensor entry accumulation overflow for {op}{n}"))?;
                }
            }
        }
        entries.retain(|_, &mut v| v != 0);
        return Ok(IntTensor {
            name: format!("{op}{n}"),
            dims: [d_u, d_v, d_w],
            entries,
        });
    }
    Err(format!("Unknown structured tensor op '{op}'"))
}

pub fn try_build_rect_matmul_tensor(n1: usize, n2: usize, n3: usize) -> Result<IntTensor, String> {
    let d0 = n1
        .checked_mul(n2)
        .ok_or_else(|| format!("Rect tensor dim overflow: {n1}*{n2}"))?;
    let d1 = n2
        .checked_mul(n3)
        .ok_or_else(|| format!("Rect tensor dim overflow: {n2}*{n3}"))?;
    let d2 = n1
        .checked_mul(n3)
        .ok_or_else(|| format!("Rect tensor dim overflow: {n1}*{n3}"))?;
    let nnz = d0
        .checked_mul(n3)
        .ok_or_else(|| format!("Rect tensor entry count overflow: {n1}*{n2}*{n3}"))?;
    if nnz > 1_000_000 {
        return Err(format!(
            "Rect tensor mm_{n1}_{n2}_{n3} exceeds entry preflight limit ({nnz} > 1000000)"
        ));
    }
    let mut entries = BTreeMap::new();
    for i in 0..n1 {
        for j in 0..n2 {
            for k in 0..n3 {
                entries.insert((i * n2 + j, j * n3 + k, i * n3 + k), 1i64);
            }
        }
    }
    Ok(IntTensor {
        name: format!("mm_{n1}_{n2}_{n3}"),
        dims: [d0, d1, d2],
        entries,
    })
}

#[allow(dead_code)]
pub fn build_rect_matmul_tensor(n1: usize, n2: usize, n3: usize) -> IntTensor {
    try_build_rect_matmul_tensor(n1, n2, n3).expect("Rectangular tensor dimension overflow")
}

// ---------------------------------------------------------------------------
// Exact F_q Linear Algebra (q in {2, 3}) & Concise Reduction
// ---------------------------------------------------------------------------

#[inline]
fn inv_mod_q(x: u8, q: u8) -> u8 {
    // For q in {2, 3}, every nonzero x is its own multiplicative inverse!
    debug_assert!(q == 2 || q == 3);
    debug_assert!(x > 0 && x < q);
    x
}

pub fn gf_rref_basis(rows: &[Vec<u8>], q: u8) -> (Vec<Vec<u8>>, Vec<usize>) {
    if rows.is_empty() {
        return (Vec::new(), Vec::new());
    }
    let m = rows.len();
    let n = rows[0].len();
    let mut a: Vec<Vec<u8>> = rows
        .iter()
        .map(|r| r.iter().map(|&x| x % q).collect())
        .collect();
    let mut pivots = Vec::new();
    let mut r = 0usize;
    for col in 0..n {
        let Some(piv) = (r..m).find(|&i| a[i][col] != 0) else {
            continue;
        };
        a.swap(r, piv);
        let diag = a[r][col];
        if diag != 1 {
            let inv = inv_mod_q(diag, q);
            for x in &mut a[r][col..n] {
                *x = (*x * inv) % q;
            }
        }
        for i in 0..m {
            if i != r && a[i][col] != 0 {
                let f = a[i][col];
                for j in col..n {
                    let sub = (f * a[r][j]) % q;
                    a[i][j] = (a[i][j] + q - sub) % q;
                }
            }
        }
        pivots.push(col);
        r += 1;
        if r == m {
            break;
        }
    }
    a.truncate(r);
    (a, pivots)
}

pub fn gf_rank(rows: &[Vec<u8>], q: u8) -> usize {
    gf_rref_basis(rows, q).1.len()
}

pub fn mat_mul_mod(a: &[Vec<u8>], b: &[Vec<u8>], q: u8) -> Mat {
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

pub fn mat_inv_mod(m: &[Vec<u8>], q: u8) -> Option<Mat> {
    let n = m.len();
    let mut a = vec![vec![0u8; 2 * n]; n];
    for i in 0..n {
        for j in 0..n {
            a[i][j] = m[i][j] % q;
        }
        a[i][n + i] = 1;
    }
    for col in 0..n {
        let piv = (col..n).find(|&r| a[r][col] != 0)?;
        a.swap(col, piv);
        let diag = a[col][col];
        if diag != 1 {
            let inv = inv_mod_q(diag, q);
            for x in &mut a[col][col..(2 * n)] {
                *x = (*x * inv) % q;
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
    Some(a.into_iter().map(|row| row[n..].to_vec()).collect())
}

fn mat_transpose(m: &[Vec<u8>]) -> Mat {
    if m.is_empty() {
        return Vec::new();
    }
    let r = m.len();
    let c = m[0].len();
    let mut out = vec![vec![0u8; r]; c];
    for i in 0..r {
        for j in 0..c {
            out[j][i] = m[i][j];
        }
    }
    out
}

fn left_inverse_mod(l: &[Vec<u8>], q: u8) -> Option<Mat> {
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
            let inv = inv_mod_q(diag, q);
            for x in &mut a[col][col..(r + d)] {
                *x = (*x * inv) % q;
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
    let p: Mat = (0..r).map(|i| a[i][r..].to_vec()).collect();
    let prod = mat_mul_mod(&p, l, q);
    for i in 0..r {
        for j in 0..r {
            if prod[i][j] != if i == j { 1 } else { 0 } {
                return None;
            }
        }
    }
    Some(p)
}

pub fn concise_reduction(t: &IntTensor, q: u32) -> (IntTensor, [Mat; 3]) {
    let tm = t.mod_q(q);
    let q8 = q as u8;

    let reduce_mode = |cur_dims: [usize; 3],
                       cur_entries: &BTreeMap<(usize, usize, usize), i64>,
                       mode: usize|
     -> ([usize; 3], BTreeMap<(usize, usize, usize), i64>, Mat) {
        let dm = cur_dims[mode];
        let other: Vec<usize> = (0..3).filter(|&i| i != mode).collect();
        let o0 = cur_dims[other[0]];
        let o1 = cur_dims[other[1]];
        let ncols = o0 * o1;
        let mut mat_t = vec![vec![0u8; dm]; ncols];
        for (&(a, b, c), &val) in cur_entries {
            let idx = [a, b, c];
            let x = idx[mode];
            let col = idx[other[0]] * o1 + idx[other[1]];
            mat_t[col][x] = (val.rem_euclid(q as i64)) as u8;
        }
        let (rref_t, piv_rows) = gf_rref_basis(&mat_t, q8);
        let rk = piv_rows.len();
        let mut l = vec![vec![0u8; rk]; dm];
        for x in 0..dm {
            for i in 0..rk {
                l[x][i] = rref_t[i][x] % q8;
            }
        }
        let mut piv_map = HashMap::new();
        for (i, &p) in piv_rows.iter().enumerate() {
            piv_map.insert(p, i);
        }
        let mut new_entries = BTreeMap::new();
        for (&(a, b, c), &val) in cur_entries {
            let mut idx = [a, b, c];
            if let Some(&ni) = piv_map.get(&idx[mode]) {
                idx[mode] = ni;
                new_entries.insert((idx[0], idx[1], idx[2]), val.rem_euclid(q as i64));
            }
        }
        let mut new_dims = cur_dims;
        new_dims[mode] = rk;
        (new_dims, new_entries, l)
    };

    let (d0, e0, l0) = reduce_mode(tm.dims, &tm.entries, 0);
    let (d1, e1, l1) = reduce_mode(d0, &e0, 1);
    let (d2, e2, l2) = reduce_mode(d1, &e1, 2);

    let tc = IntTensor {
        name: format!("{}_concise_F{}", t.name, q),
        dims: d2,
        entries: e2,
    };
    (tc, [l0, l1, l2])
}

// ---------------------------------------------------------------------------
// Verified Corner Peeling (Winograd Substitution Lemma)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
pub struct PeelStepCert {
    pub mode_x: usize,
    pub idx_x: usize,
    pub mode_y: usize,
    pub idxs_y: Vec<usize>,
    pub mode_z: usize,
    pub rank_r0: usize,
    pub is_lossless: bool,
    pub q: u32,
}

pub fn verify_peel_step(t: &IntTensor, cert: &PeelStepCert) -> bool {
    let q = cert.q;
    let tm = t.mod_q(q);
    let (mx, my, mz) = (cert.mode_x, cert.mode_y, cert.mode_z);
    if mx == my || my == mz || mx == mz || mx >= 3 || my >= 3 || mz >= 3 {
        return false;
    }
    let sy_set: HashSet<usize> = cert.idxs_y.iter().copied().collect();
    if sy_set.is_empty() {
        return false;
    }
    let mut seen_y_with_x = HashSet::new();
    for (&(a, b, c), &val) in &tm.entries {
        if val.rem_euclid(q as i64) == 0 {
            continue;
        }
        let idx = [a, b, c];
        if sy_set.contains(&idx[my]) {
            if idx[mx] != cert.idx_x {
                return false;
            }
            seen_y_with_x.insert(idx[my]);
        } else if cert.is_lossless && idx[mx] == cert.idx_x {
            return false;
        }
    }
    if seen_y_with_x != sy_set {
        return false;
    }
    let dz = tm.dims[mz];
    let y_to_row: HashMap<usize, usize> = cert
        .idxs_y
        .iter()
        .enumerate()
        .map(|(i, &y)| (y, i))
        .collect();
    let mut v = vec![vec![0u8; dz]; cert.idxs_y.len()];
    for (&(a, b, c), &val) in &tm.entries {
        let idx = [a, b, c];
        if idx[mx] == cert.idx_x {
            if let Some(&r) = y_to_row.get(&idx[my]) {
                v[r][idx[mz]] = val.rem_euclid(q as i64) as u8;
            }
        }
    }
    let rk = gf_rank(&v, q as u8);
    rk == cert.rank_r0 && rk > 0
}

pub fn apply_peel_step(t: &IntTensor, cert: &PeelStepCert) -> IntTensor {
    let tm = t.mod_q(cert.q);
    let mx = cert.mode_x;
    let mut entries = BTreeMap::new();
    for (&(a, b, c), &val) in &tm.entries {
        let idx = [a, b, c];
        if idx[mx] != cert.idx_x {
            entries.insert((a, b, c), val);
        }
    }
    IntTensor {
        name: format!("{}_p", t.name),
        dims: tm.dims,
        entries,
    }
}

pub fn find_corner_peels(t: &IntTensor, q: u32, lossless_only: bool) -> Vec<PeelStepCert> {
    let tm = t.mod_q(q);
    let mut peels = Vec::new();
    for mx in 0..3 {
        for my in 0..3 {
            if my == mx {
                continue;
            }
            let mz = 3 - mx - my;
            let mut y_xs: BTreeMap<usize, BTreeSet<usize>> = BTreeMap::new();
            let mut x_ys: BTreeMap<usize, BTreeSet<usize>> = BTreeMap::new();
            for (&(a, b, c), &val) in &tm.entries {
                if val.rem_euclid(q as i64) == 0 {
                    continue;
                }
                let idx = [a, b, c];
                y_xs.entry(idx[my]).or_default().insert(idx[mx]);
                x_ys.entry(idx[mx]).or_default().insert(idx[my]);
            }
            let mut solo_y_by_x: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
            for (y, xs) in &y_xs {
                if xs.len() == 1 {
                    let x = *xs.iter().next().unwrap();
                    solo_y_by_x.entry(x).or_default().push(*y);
                }
            }
            for (x, mut ys) in solo_y_by_x {
                ys.sort_unstable();
                let ys_set: BTreeSet<usize> = ys.iter().copied().collect();
                let is_lossless = x_ys.get(&x).map_or(false, |s| s == &ys_set);
                if lossless_only && !is_lossless {
                    continue;
                }
                let dz = tm.dims[mz];
                let y_to_row: HashMap<usize, usize> =
                    ys.iter().enumerate().map(|(i, &y)| (y, i)).collect();
                let mut v = vec![vec![0u8; dz]; ys.len()];
                for (&(a, b, c), &val) in &tm.entries {
                    let idx = [a, b, c];
                    if idx[mx] == x {
                        if let Some(&r) = y_to_row.get(&idx[my]) {
                            v[r][idx[mz]] = val.rem_euclid(q as i64) as u8;
                        }
                    }
                }
                let r0 = gf_rank(&v, q as u8);
                if r0 > 0 {
                    let cert = PeelStepCert {
                        mode_x: mx,
                        idx_x: x,
                        mode_y: my,
                        idxs_y: ys,
                        mode_z: mz,
                        rank_r0: r0,
                        is_lossless,
                        q,
                    };
                    assert!(verify_peel_step(&tm, &cert));
                    peels.push(cert);
                }
            }
        }
    }
    peels
}

pub fn recursive_lossless_peel(t: &IntTensor, q: u32) -> (IntTensor, usize, Vec<PeelStepCert>) {
    let mut cur = t.mod_q(q);
    let mut total_cost = 0usize;
    let mut certs = Vec::new();
    loop {
        let mut peels = find_corner_peels(&cur, q, true);
        if peels.is_empty() {
            break;
        }
        peels.sort_by_key(|c| (std::cmp::Reverse(c.rank_r0), c.mode_x, c.idx_x, c.mode_y));
        let best = peels.remove(0);
        assert!(verify_peel_step(&cur, &best));
        total_cost += best.rank_r0;
        cur = apply_peel_step(&cur, &best);
        certs.push(best);
    }
    (cur, total_cost, certs)
}

pub fn apply_verified_lossy_chain(
    t: &IntTensor,
    q: u32,
    lossy_steps: &[(usize, usize)],
    initial_lossless: bool,
) -> Result<(IntTensor, usize), String> {
    let mut cur = t.mod_q(q);
    let mut total_cost = 0usize;
    if initial_lossless {
        let (nxt, c, _) = recursive_lossless_peel(&cur, q);
        cur = nxt;
        total_cost += c;
    }
    for &(mx, ix) in lossy_steps {
        let mut cands: Vec<PeelStepCert> = find_corner_peels(&cur, q, false)
            .into_iter()
            .filter(|p| p.mode_x == mx && p.idx_x == ix)
            .collect();
        if cands.is_empty() {
            return Err(format!(
                "No valid corner peel at mode={mx}, idx={ix} on {} mod {q}",
                cur.name
            ));
        }
        cands.sort_by_key(|p| (std::cmp::Reverse(p.rank_r0), std::cmp::Reverse(p.is_lossless)));
        let best = cands.remove(0);
        if !verify_peel_step(&cur, &best) {
            return Err(format!("Peel verification failed at mode={mx}, idx={ix}"));
        }
        total_cost += best.rank_r0;
        cur = apply_peel_step(&cur, &best);
        let (nxt, c, _) = recursive_lossless_peel(&cur, q);
        cur = nxt;
        total_cost += c;
    }
    let (tc_core, _) = concise_reduction(&cur, q);
    Ok((tc_core, total_cost))
}

// ---------------------------------------------------------------------------
// Automorphism Discovery & Sound Orbit Branch Specs (Pure Rust)
// ---------------------------------------------------------------------------

pub fn verify_tensor_automorphism(
    tp: &IntTensor,
    m0: &[Vec<u8>],
    m1: &[Vec<u8>],
    m2: &[Vec<u8>],
    q: u8,
) -> bool {
    let [d0, d1, d2] = tp.dims;
    if m0.len() != d0 || m1.len() != d1 || m2.len() != d2 {
        return false;
    }
    if mat_inv_mod(m0, q).is_none() || mat_inv_mod(m1, q).is_none() || mat_inv_mod(m2, q).is_none()
    {
        return false;
    }
    let tm = tp.mod_q(q as u32);
    let mut t1 = vec![0u8; d0 * d1 * d2];
    for (&(a, b, c), &val) in &tm.entries {
        let v0 = val as u8;
        for c2 in 0..d2 {
            let mc = m2[c2][c];
            if mc != 0 {
                let idx = (a * d1 + b) * d2 + c2;
                t1[idx] = (t1[idx] + v0 * mc) % q;
            }
        }
    }
    let mut t2 = vec![0u8; d0 * d1 * d2];
    for a in 0..d0 {
        for b in 0..d1 {
            for c2 in 0..d2 {
                let val = t1[(a * d1 + b) * d2 + c2];
                if val == 0 {
                    continue;
                }
                for b2 in 0..d1 {
                    let mb = m1[b2][b];
                    if mb != 0 {
                        let idx = (a * d1 + b2) * d2 + c2;
                        t2[idx] = (t2[idx] + val * mb) % q;
                    }
                }
            }
        }
    }
    let mut t3 = vec![0u8; d0 * d1 * d2];
    for a in 0..d0 {
        for b2 in 0..d1 {
            for c2 in 0..d2 {
                let val = t2[(a * d1 + b2) * d2 + c2];
                if val == 0 {
                    continue;
                }
                for a2 in 0..d0 {
                    let ma = m0[a2][a];
                    if ma != 0 {
                        let idx = (a2 * d1 + b2) * d2 + c2;
                        t3[idx] = (t3[idx] + val * ma) % q;
                    }
                }
            }
        }
    }
    for a2 in 0..d0 {
        for b2 in 0..d1 {
            for c2 in 0..d2 {
                let got = t3[(a2 * d1 + b2) * d2 + c2];
                let want = tm.entries.get(&(a2, b2, c2)).copied().unwrap_or(0) as u8;
                if got != want {
                    return false;
                }
            }
        }
    }
    true
}

pub fn verify_mode_swap_01(tp: &IntTensor, q: u8) -> bool {
    let [d0, d1, d2] = tp.dims;
    if d0 != d1 {
        return false;
    }
    let tm = tp.mod_q(q as u32);
    let mut aug: Vec<Vec<u8>> = Vec::new();
    for a in 0..d0 {
        for b in 0..d1 {
            let mut row = vec![0u8; 2 * d2];
            let mut nz = false;
            for c in 0..d2 {
                let ra = tm.entries.get(&(b, a, c)).copied().unwrap_or(0) as u8;
                let rb = tm.entries.get(&(a, b, c)).copied().unwrap_or(0) as u8;
                if ra != 0 || rb != 0 {
                    nz = true;
                }
                row[c] = ra;
                row[d2 + c] = rb;
            }
            if nz {
                aug.push(row);
            }
        }
    }
    let m = aug.len();
    let mut row_i = 0usize;
    let mut pivs = 0usize;
    for col in 0..d2 {
        let Some(piv) = (row_i..m).find(|&r| aug[r][col] != 0) else {
            continue;
        };
        aug.swap(row_i, piv);
        let diag = aug[row_i][col];
        if diag != 1 {
            let inv = inv_mod_q(diag, q);
            for x in &mut aug[row_i][col..(2 * d2)] {
                *x = (*x * inv) % q;
            }
        }
        for r in 0..m {
            if r != row_i && aug[r][col] != 0 {
                let f = aug[r][col];
                for k in col..(2 * d2) {
                    let sub = (f * aug[row_i][k]) % q;
                    aug[r][k] = (aug[r][k] + q - sub) % q;
                }
            }
        }
        pivs += 1;
        row_i += 1;
    }
    if pivs != d2 {
        return false;
    }
    for row in &aug[d2..m] {
        if row[d2..].iter().any(|&x| x != 0) {
            return false;
        }
    }
    let mut m2 = vec![vec![0u8; d2]; d2];
    for c in 0..d2 {
        for r in 0..d2 {
            m2[c][r] = aug[r][d2 + c];
        }
    }
    if mat_inv_mod(&m2, q).is_none() {
        return false;
    }
    let qu = q as u32;
    for a in 0..d0 {
        for b in 0..d1 {
            for c in 0..d2 {
                let mut lhs = 0u32;
                for c2 in 0..d2 {
                    let prod = ((m2[c][c2] as u32)
                        * (tm.entries.get(&(b, a, c2)).copied().unwrap_or(0) as u32))
                        % qu;
                    lhs = (lhs + prod) % qu;
                }
                let want = tm.entries.get(&(a, b, c)).copied().unwrap_or(0) as u32;
                if lhs != want {
                    return false;
                }
            }
        }
    }
    true
}

fn induced_struct_action(s: &str, n: usize, p: &[Vec<u8>], qmat: &[Vec<u8>], q: u8) -> Option<Mat> {
    let d = struct_dim(s, n).ok()?;
    let qi = q as i64;
    let mut cols = vec![vec![0u8; d]; d];
    for p_idx in 0..d {
        let mut e = vec![vec![0u8; n]; n];
        for i in 0..n {
            for j in 0..n {
                if let Some((idx, sgn)) = entry_policy(s, i, j, n) {
                    if idx == p_idx {
                        e[i][j] = sgn.rem_euclid(qi) as u8;
                    }
                }
            }
        }
        let y = mat_mul_mod(&mat_mul_mod(p, &e, q), qmat, q);
        let mut coords = vec![0u8; d];
        let mut seen = vec![false; d];
        for i in 0..n {
            for j in 0..n {
                match entry_policy(s, i, j, n) {
                    None => {
                        if y[i][j] % q != 0 {
                            return None;
                        }
                    }
                    Some((idx, sgn)) => {
                        let sgn_m = sgn.rem_euclid(qi) as u8;
                        let val = (y[i][j] * sgn_m) % q;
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
    let mut m = vec![vec![0u8; d]; d];
    for c in 0..d {
        for r in 0..d {
            m[r][c] = cols[c][r];
        }
    }
    mat_inv_mod(&m, q)?;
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

fn identity_mat(d: usize) -> Mat {
    let mut m = vec![vec![0u8; d]; d];
    for i in 0..d {
        m[i][i] = 1;
    }
    m
}

pub fn build_verified_aut_generators(
    op: &str,
    n: usize,
    q: u8,
    tc: &IntTensor,
    lifts: &[Mat; 3],
    mode_perm: [usize; 3],
) -> Vec<AutGen> {
    let tp = permute_tensor(tc, mode_perm);
    let Some(p0) = left_inverse_mod(&lifts[0], q) else {
        return Vec::new();
    };
    let Some(p1) = left_inverse_mod(&lifts[1], q) else {
        return Vec::new();
    };
    let Some(p2) = left_inverse_mod(&lifts[2], q) else {
        return Vec::new();
    };
    let ps = [&p0, &p1, &p2];
    let i_n = identity_mat(n);

    let mut perms = Vec::new();
    for perm in all_permutations(n) {
        if perm.iter().enumerate().all(|(i, &p)| i == p) {
            continue;
        }
        let mut m = vec![vec![0u8; n]; n];
        for (r, &c) in perm.iter().enumerate() {
            m[r][c] = 1;
        }
        perms.push(m);
    }
    let mut diags = Vec::new();
    if q == 3 {
        for i in 0..n {
            let mut m = identity_mat(n);
            m[i][i] = 2;
            diags.push(m);
        }
    }
    let mut shears = Vec::new();
    for i in 0..n {
        for j in 0..n {
            if i != j {
                let mut m = identity_mat(n);
                m[i][j] = 1;
                shears.push(m);
            }
        }
    }

    let mut cands: Vec<(Mat, Mat, Mat, Mat, Mat, Mat)> = Vec::new();
    let (a_s, b_s, c_s) = if let Some((a, b, packed)) = mul_op_spec(op) {
        let c = if packed { "u" } else { "g" };
        for p in perms.iter().chain(&diags).chain(&shears) {
            let pinv = mat_inv_mod(p, q).unwrap();
            let pt = mat_transpose(p);
            let pinvt = mat_transpose(&pinv);
            cands.push((p.clone(), pinv.clone(), p.clone(), pinv.clone(), p.clone(), pinv.clone()));
            cands.push((p.clone(), pt.clone(), pinvt.clone(), pinv.clone(), p.clone(), pinv.clone()));
            cands.push((p.clone(), pt, pinvt, i_n.clone(), p.clone(), i_n.clone()));
        }
        for x in diags.iter().chain(&shears) {
            let xinv = mat_inv_mod(x, q).unwrap();
            cands.push((x.clone(), i_n.clone(), i_n.clone(), i_n.clone(), x.clone(), i_n.clone()));
            cands.push((i_n.clone(), xinv, x.clone(), i_n.clone(), i_n.clone(), i_n.clone()));
            cands.push((i_n.clone(), i_n.clone(), i_n.clone(), x.clone(), i_n.clone(), x.clone()));
        }
        for p in &perms {
            let pinv = mat_inv_mod(p, q).unwrap();
            cands.push((p.clone(), i_n.clone(), i_n.clone(), i_n.clone(), p.clone(), i_n.clone()));
            cands.push((i_n.clone(), pinv, p.clone(), i_n.clone(), i_n.clone(), i_n.clone()));
            cands.push((i_n.clone(), i_n.clone(), i_n.clone(), p.clone(), i_n.clone(), p.clone()));
        }
        (a, b, c)
    } else if let Some(s) = t_op_spec(op) {
        for p in perms.iter().chain(&diags).chain(&shears) {
            let pt = mat_transpose(p);
            let pint = mat_inv_mod(&pt, q).unwrap();
            cands.push((p.clone(), i_n.clone(), p.clone(), i_n.clone(), p.clone(), pt.clone()));
            cands.push((p.clone(), pt.clone(), p.clone(), pt.clone(), p.clone(), pt.clone()));
            cands.push((i_n.clone(), p.clone(), i_n.clone(), pint.clone(), i_n.clone(), i_n.clone()));
            cands.push((p.clone(), pint.clone(), p.clone(), pint, p.clone(), pt));
        }
        (s, s, "s")
    } else {
        return Vec::new();
    };

    let restrict = |m_raw: &Mat, mode: usize| -> Mat {
        mat_mul_mod(&mat_mul_mod(ps[mode], m_raw, q), &lifts[mode], q)
    };

    let mut seen: HashSet<AutGen> = HashSet::new();
    seen.insert((
        identity_mat(tp.dims[0]),
        identity_mat(tp.dims[1]),
        identity_mat(tp.dims[2]),
    ));
    let mut out = Vec::new();
    for (pa, qa, pb, qb, pc, qc) in cands {
        let Some(mu) = induced_struct_action(a_s, n, &pa, &qa, q) else {
            continue;
        };
        let Some(mv) = induced_struct_action(b_s, n, &pb, &qb, q) else {
            continue;
        };
        let Some(mw) = induced_struct_action(c_s, n, &pc, &qc, q) else {
            continue;
        };
        let Some(mw_inv) = mat_inv_mod(&mw, q) else {
            continue;
        };
        let m0 = restrict(&mat_transpose(&mu), 0);
        let m1 = restrict(&mat_transpose(&mv), 1);
        let m2 = restrict(&mw_inv, 2);
        let ms = [m0, m1, m2];
        let triple = (
            ms[mode_perm[0]].clone(),
            ms[mode_perm[1]].clone(),
            ms[mode_perm[2]].clone(),
        );
        if seen.contains(&triple) {
            continue;
        }
        if verify_tensor_automorphism(&tp, &triple.0, &triple.1, &triple.2, q) {
            seen.insert(triple.clone());
            out.push(triple);
        }
    }
    out
}

/// Exact port of `discover_small_tensor_auts` (diagonal signs, coordinate/signed perms, single-mode shears).
pub fn discover_small_tensor_auts(tp: &IntTensor, q: u8) -> Vec<AutGen> {
    let [d0, d1, d2] = tp.dims;
    let tm = tp.mod_q(q as u32);
    let mut gens: Vec<AutGen> = Vec::new();
    let mut seen: HashSet<AutGen> = HashSet::new();
    seen.insert((identity_mat(d0), identity_mat(d1), identity_mat(d2)));

    let mut add_if_valid = |m0: Mat, m1: Mat, m2: Mat| {
        let triple = (m0, m1, m2);
        if seen.contains(&triple) {
            return;
        }
        if verify_tensor_automorphism(&tm, &triple.0, &triple.1, &triple.2, q) {
            seen.insert(triple.clone());
            gens.push(triple);
        }
    };

    // 1. Diagonal signs over F_3
    if q == 3 && d0 + d1 + d2 <= 62 {
        let n_tot = d0 + d1 + d2;
        let mut pivs: BTreeMap<usize, u64> = BTreeMap::new();
        for &(a, b, c) in tm.entries.keys() {
            let mut cur = (1u64 << a) | (1u64 << (d0 + b)) | (1u64 << (d0 + d1 + c));
            while cur != 0 {
                let bit = cur.trailing_zeros() as usize;
                if let Some(&row) = pivs.get(&bit) {
                    cur ^= row;
                } else {
                    pivs.insert(bit, cur);
                    break;
                }
            }
        }
        let keys_rev: Vec<usize> = pivs.keys().copied().rev().collect();
        for bit in keys_rev {
            let row_b = pivs[&bit];
            let all_k: Vec<usize> = pivs.keys().copied().collect();
            for b2 in all_k {
                if b2 != bit && ((pivs[&b2] >> bit) & 1) != 0 {
                    *pivs.get_mut(&b2).unwrap() ^= row_b;
                }
            }
        }
        for fv in 0..n_tot {
            if pivs.contains_key(&fv) {
                continue;
            }
            let mut vec = vec![0u8; n_tot];
            vec[fv] = 1;
            for (&bit, &row) in &pivs {
                if ((row >> fv) & 1) != 0 {
                    vec[bit] = 1;
                }
            }
            let mut m0 = vec![vec![0u8; d0]; d0];
            let mut m1 = vec![vec![0u8; d1]; d1];
            let mut m2 = vec![vec![0u8; d2]; d2];
            for i in 0..d0 {
                m0[i][i] = if vec[i] != 0 { 2 } else { 1 };
            }
            for i in 0..d1 {
                m1[i][i] = if vec[d0 + i] != 0 { 2 } else { 1 };
            }
            for i in 0..d2 {
                m2[i][i] = if vec[d0 + d1 + i] != 0 { 2 } else { 1 };
            }
            add_if_valid(m0, m1, m2);
        }
    }

    // 2. Coordinate / signed permutations (d0,d1 <= 6, d2 <= 10)
    if d0 <= 6 && d1 <= 6 && d2 <= 10 {
        let mut d0_deg = vec![0usize; d0];
        let mut d1_deg = vec![0usize; d1];
        let mut a_of_b: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); d1];
        let mut ab_of_c: Vec<BTreeSet<(usize, usize)>> = vec![BTreeSet::new(); d2];
        for &(a, b, c) in tm.entries.keys() {
            d0_deg[a] += 1;
            d1_deg[b] += 1;
            a_of_b[b].insert(a);
            ab_of_c[c].insert((a, b));
        }
        let cands_a: Vec<Vec<usize>> = (0..d0)
            .map(|a| (0..d0).filter(|&a2| d0_deg[a2] == d0_deg[a]).collect())
            .collect();
        let mut p0 = vec![0usize; d0];
        let mut used0 = vec![false; d0];
        let mut found_perms: Vec<(Vec<usize>, Vec<usize>, Vec<usize>)> = Vec::new();

        fn bt0(
            a: usize,
            d0: usize,
            d1: usize,
            d2: usize,
            cands_a: &[Vec<usize>],
            d1_deg: &[usize],
            a_of_b: &[BTreeSet<usize>],
            ab_of_c: &[BTreeSet<(usize, usize)>],
            p0: &mut [usize],
            used0: &mut [bool],
            out: &mut Vec<(Vec<usize>, Vec<usize>, Vec<usize>)>,
        ) {
            if a == d0 {
                let mut cands_b: Vec<Vec<usize>> = Vec::with_capacity(d1);
                for b in 0..d1 {
                    let req: BTreeSet<usize> = a_of_b[b].iter().map(|&x| p0[x]).collect();
                    let cb: Vec<usize> = (0..d1)
                        .filter(|&b2| d1_deg[b2] == d1_deg[b] && a_of_b[b2] == req)
                        .collect();
                    if cb.is_empty() {
                        return;
                    }
                    cands_b.push(cb);
                }
                let mut p1 = vec![0usize; d1];
                let mut used1 = vec![false; d1];
                fn bt1(
                    b: usize,
                    d1: usize,
                    d2: usize,
                    cands_b: &[Vec<usize>],
                    ab_of_c: &[BTreeSet<(usize, usize)>],
                    p0: &[usize],
                    p1: &mut [usize],
                    used1: &mut [bool],
                    out: &mut Vec<(Vec<usize>, Vec<usize>, Vec<usize>)>,
                ) {
                    if b == d1 {
                        let mut p2 = vec![0usize; d2];
                        let mut used2 = vec![false; d2];
                        for c in 0..d2 {
                            let req: BTreeSet<(usize, usize)> =
                                ab_of_c[c].iter().map(|&(x, y)| (p0[x], p1[y])).collect();
                            let Some(c2) = (0..d2).find(|&c2| !used2[c2] && ab_of_c[c2] == req)
                            else {
                                return;
                            };
                            p2[c] = c2;
                            used2[c2] = true;
                        }
                        out.push((p0.to_vec(), p1.to_vec(), p2));
                        return;
                    }
                    for &b2 in &cands_b[b] {
                        if !used1[b2] {
                            used1[b2] = true;
                            p1[b] = b2;
                            bt1(b + 1, d1, d2, cands_b, ab_of_c, p0, p1, used1, out);
                            used1[b2] = false;
                        }
                    }
                }
                bt1(0, d1, d2, &cands_b, ab_of_c, p0, &mut p1, &mut used1, out);
                return;
            }
            for &a2 in &cands_a[a] {
                if !used0[a2] {
                    used0[a2] = true;
                    p0[a] = a2;
                    bt0(
                        a + 1,
                        d0,
                        d1,
                        d2,
                        cands_a,
                        d1_deg,
                        a_of_b,
                        ab_of_c,
                        p0,
                        used0,
                        out,
                    );
                    used0[a2] = false;
                }
            }
        }

        bt0(
            0,
            d0,
            d1,
            d2,
            &cands_a,
            &d1_deg,
            &a_of_b,
            &ab_of_c,
            &mut p0,
            &mut used0,
            &mut found_perms,
        );

        for (pa, pb, pc) in found_perms {
            if q == 2 {
                let mut m0 = vec![vec![0u8; d0]; d0];
                let mut m1 = vec![vec![0u8; d1]; d1];
                let mut m2 = vec![vec![0u8; d2]; d2];
                for j in 0..d0 {
                    m0[pa[j]][j] = 1;
                }
                for j in 0..d1 {
                    m1[pb[j]][j] = 1;
                }
                for j in 0..d2 {
                    m2[pc[j]][j] = 1;
                }
                add_if_valid(m0, m1, m2);
            } else {
                let n_tot = d0 + d1 + d2;
                let mut pivs_s: BTreeMap<usize, u64> = BTreeMap::new();
                let mut ok_s = true;
                let mask_vars = (1u64 << n_tot) - 1;
                for (&(x, y, z), &val) in &tm.entries {
                    let rhs: u64 = if tm.entries[&(pa[x], pb[y], pc[z])] == val {
                        0
                    } else {
                        1
                    };
                    let mut cur = (1u64 << x)
                        | (1u64 << (d0 + y))
                        | (1u64 << (d0 + d1 + z))
                        | (rhs << n_tot);
                    let mut inserted = false;
                    while (cur & mask_vars) != 0 {
                        let bit = (cur & mask_vars).trailing_zeros() as usize;
                        if let Some(&row) = pivs_s.get(&bit) {
                            cur ^= row;
                        } else {
                            pivs_s.insert(bit, cur);
                            inserted = true;
                            break;
                        }
                    }
                    if !inserted && ((cur >> n_tot) & 1) != 0 {
                        ok_s = false;
                        break;
                    }
                }
                if ok_s {
                    let mut sol = vec![0u8; n_tot];
                    for (&bit, &row) in pivs_s.iter().rev() {
                        let mut rhs = ((row >> n_tot) & 1) as u8;
                        for j in (bit + 1)..n_tot {
                            if ((row >> j) & 1) != 0 {
                                rhs ^= sol[j];
                            }
                        }
                        sol[bit] = rhs;
                    }
                    let mut m0 = vec![vec![0u8; d0]; d0];
                    let mut m1 = vec![vec![0u8; d1]; d1];
                    let mut m2 = vec![vec![0u8; d2]; d2];
                    for j in 0..d0 {
                        m0[pa[j]][j] = if sol[j] != 0 { 2 } else { 1 };
                    }
                    for j in 0..d1 {
                        m1[pb[j]][j] = if sol[d0 + j] != 0 { 2 } else { 1 };
                    }
                    for j in 0..d2 {
                        m2[pc[j]][j] = if sol[d0 + d1 + j] != 0 { 2 } else { 1 };
                    }
                    add_if_valid(m0, m1, m2);
                }
            }
        }
    }

    // 3. Single-mode elementary shears (I + E_{i, j} on mode 0 or mode 1)
    let solve_m2 = |t1_fn: &dyn Fn(usize, usize, usize) -> u8| -> Option<Mat> {
        let mut aug: Vec<Vec<u8>> = Vec::new();
        for a in 0..d0 {
            for b in 0..d1 {
                let mut row = vec![0u8; 2 * d2];
                let mut nz = false;
                for c in 0..d2 {
                    let ra = t1_fn(a, b, c) % q;
                    let rb = tm.entries.get(&(a, b, c)).copied().unwrap_or(0) as u8;
                    if ra != 0 || rb != 0 {
                        nz = true;
                    }
                    row[c] = ra;
                    row[d2 + c] = rb;
                }
                if nz {
                    aug.push(row);
                }
            }
        }
        let m = aug.len();
        let mut row_i = 0usize;
        let mut pivs_cnt = 0usize;
        for col in 0..d2 {
            let Some(piv) = (row_i..m).find(|&r| aug[r][col] != 0) else {
                continue;
            };
            aug.swap(row_i, piv);
            let diag = aug[row_i][col];
            if diag != 1 {
                let inv = inv_mod_q(diag, q);
                for x in &mut aug[row_i][col..(2 * d2)] {
                    *x = (*x * inv) % q;
                }
            }
            for r in 0..m {
                if r != row_i && aug[r][col] != 0 {
                    let f = aug[r][col];
                    for k in col..(2 * d2) {
                        let sub = (f * aug[row_i][k]) % q;
                        aug[r][k] = (aug[r][k] + q - sub) % q;
                    }
                }
            }
            pivs_cnt += 1;
            row_i += 1;
        }
        if pivs_cnt == d2 && aug[d2..m].iter().all(|r| r[d2..].iter().all(|&x| x == 0)) {
            let mut m2 = vec![vec![0u8; d2]; d2];
            for c in 0..d2 {
                for r in 0..d2 {
                    m2[c][r] = aug[r][d2 + c];
                }
            }
            mat_inv_mod(&m2, q)?;
            return Some(m2);
        }
        None
    };

    let i0 = identity_mat(d0);
    let i1 = identity_mat(d1);
    for i in 0..d0 {
        for j in 0..d0 {
            if i == j {
                continue;
            }
            let f = |a: usize, b: usize, c: usize| -> u8 {
                let base = tm.entries.get(&(a, b, c)).copied().unwrap_or(0) as u8;
                let extra = if a == i {
                    tm.entries.get(&(j, b, c)).copied().unwrap_or(0) as u8
                } else {
                    0
                };
                (base + extra) % q
            };
            if let Some(m2) = solve_m2(&f) {
                let mut sh = identity_mat(d0);
                sh[i][j] = 1;
                add_if_valid(sh, i1.clone(), m2);
            }
        }
    }
    for i in 0..d1 {
        for j in 0..d1 {
            if i == j {
                continue;
            }
            let f = |a: usize, b: usize, c: usize| -> u8 {
                let base = tm.entries.get(&(a, b, c)).copied().unwrap_or(0) as u8;
                let extra = if b == i {
                    tm.entries.get(&(a, j, c)).copied().unwrap_or(0) as u8
                } else {
                    0
                };
                (base + extra) % q
            };
            if let Some(m2) = solve_m2(&f) {
                let mut sh = identity_mat(d1);
                sh[i][j] = 1;
                add_if_valid(i0.clone(), sh, m2);
            }
        }
    }

    gens
}

fn apply_mat_vec(m: &[Vec<u8>], v: &[u8], q: u8) -> Vec<u8> {
    let d = m.len();
    let qu = q as u32;
    let mut out = vec![0u8; d];
    for i in 0..d {
        let mut s = 0u32;
        for j in 0..d {
            let prod = ((m[i][j] as u32) * (v[j] as u32)) % qu;
            s = (s + prod) % qu;
        }
        out[i] = s as u8;
    }
    out
}

/// Checked projective space cardinality `(q^d - 1) / (q - 1)`.
/// Returns `None` on overflow so callers safely skip exhaustive enumeration.
pub fn proj_count_checked(q: u8, d: usize) -> Option<u128> {
    if q < 2 {
        return None;
    }
    let exp = u32::try_from(d).ok()?;
    let pow = (q as u128).checked_pow(exp)?;
    pow.checked_sub(1)?.checked_div((q - 1) as u128)
}

pub fn proj_norm_vec(v: &[u8], q: u8) -> Vec<u8> {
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

fn enum_proj_vecs(d: usize, q: u8) -> Vec<Vec<u8>> {
    let mut out = Vec::new();
    let mut cur = vec![0u8; d];
    fn rec(pos: usize, d: usize, q: u8, cur: &mut Vec<u8>, out: &mut Vec<Vec<u8>>) {
        if pos == d {
            if cur.iter().any(|&x| x != 0) && proj_norm_vec(cur, q) == *cur {
                out.push(cur.clone());
            }
            return;
        }
        for v in 0..q {
            cur[pos] = v;
            rec(pos + 1, d, q, cur, out);
        }
    }
    rec(0, d, q, &mut cur, &mut out);
    out
}

pub fn compute_mode_a_orbits(d_a: usize, q: u8, gens: &[AutGen]) -> Vec<(Vec<u8>, Vec<Vec<u8>>)> {
    let vecs = enum_proj_vecs(d_a, q);
    let mut visited: HashSet<Vec<u8>> = HashSet::new();
    let mut orbits: Vec<Vec<Vec<u8>>> = Vec::new();
    for v in vecs {
        if visited.contains(&v) {
            continue;
        }
        let mut orb = Vec::new();
        let mut stack = vec![v.clone()];
        visited.insert(v);
        while let Some(cur) = stack.pop() {
            for g in gens {
                let nxt = proj_norm_vec(&apply_mat_vec(&g.0, &cur, q), q);
                if visited.insert(nxt.clone()) {
                    stack.push(nxt);
                }
            }
            orb.push(cur);
        }
        orb.sort();
        orbits.push(orb);
    }
    orbits.sort_by(|a, b| b.len().cmp(&a.len()).then_with(|| a[0].cmp(&b[0])));
    orbits
        .into_iter()
        .map(|o| {
            let rep = o[0].clone();
            (rep, o)
        })
        .collect()
}

fn generate_group_closure_ab(gens: &[AutGen], q: u8, max_elements: usize) -> Vec<(Mat, Mat)> {
    if gens.is_empty() {
        return Vec::new();
    }
    let d_a = gens[0].0.len();
    let d_b = gens[0].1.len();
    let id = (identity_mat(d_a), identity_mat(d_b));
    let mut seen: HashSet<(Mat, Mat)> = HashSet::new();
    seen.insert(id.clone());
    let mut elems = vec![id];
    let mut idx = 0usize;
    while idx < elems.len() && elems.len() < max_elements {
        let (ca, cb) = elems[idx].clone();
        idx += 1;
        for g in gens {
            let na = mat_mul_mod(&g.0, &ca, q);
            let nb = mat_mul_mod(&g.1, &cb, q);
            let pair = (na, nb);
            if seen.insert(pair.clone()) {
                elems.push(pair);
                if elems.len() >= max_elements {
                    break;
                }
            }
        }
    }
    elems
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct BranchSpec {
    pub a_orbit_idx: Option<usize>,
    pub b_orbit_idx: Option<usize>,
    #[serde(rename = "fixed_A0")]
    pub fixed_a0: Option<Vec<i64>>,
    #[serde(rename = "fixed_B0")]
    pub fixed_b0: Option<Vec<i64>>,
    #[serde(rename = "forbidden_A_vecs")]
    pub forbidden_a_vecs: Vec<Vec<i64>>,
    #[serde(rename = "forbidden_B_vecs")]
    pub forbidden_b_vecs: Vec<Vec<i64>>,
    pub a_orbit_size: Option<usize>,
    pub b_orbit_size: Option<usize>,
}

pub fn build_orbit_branch_specs_from_gens(
    tc: &IntTensor,
    q: u8,
    mode_perm: [usize; 3],
    gens: &[AutGen],
    split_b_orbit_indices: &[usize],
    max_b_orbits_per_a: usize,
    max_group_elements: usize,
    use_mode_swap: bool,
) -> (Vec<BranchSpec>, Value) {
    let tp = permute_tensor(tc, mode_perm);
    let [d_a, d_b, _] = tp.dims;
    let orbits_a = compute_mode_a_orbits(d_a, q, gens);
    let split_set: HashSet<usize> = split_b_orbit_indices.iter().copied().collect();

    let mut mode_swap_active = false;
    if use_mode_swap && d_a == d_b && verify_mode_swap_01(&tp, q) {
        let gens_b_as_a: Vec<AutGen> = gens
            .iter()
            .map(|(a, b, c)| (b.clone(), a.clone(), c.clone()))
            .collect();
        let orbits_b = compute_mode_a_orbits(d_b, q, &gens_b_as_a);
        let part_a: BTreeSet<BTreeSet<Vec<u8>>> = orbits_a
            .iter()
            .map(|(_, o)| o.iter().cloned().collect())
            .collect();
        let part_b: BTreeSet<BTreeSet<Vec<u8>>> = orbits_b
            .iter()
            .map(|(_, o)| o.iter().cloned().collect())
            .collect();
        if part_a == part_b {
            mode_swap_active = true;
        }
    }

    let group_ab = if !gens.is_empty() && (!split_set.is_empty() || max_group_elements > 0) {
        Some(generate_group_closure_ab(gens, q, max_group_elements))
    } else {
        None
    };

    let b_vecs = if !split_set.is_empty() {
        if proj_count_checked(q, d_b).is_some_and(|n_proj_b| n_proj_b <= 512) {
            Some(enum_proj_vecs(d_b, q))
        } else {
            None
        }
    } else {
        None
    };

    let to_i64 = |v: &[u8]| -> Vec<i64> { v.iter().map(|&x| x as i64).collect() };
    let to_i64_list = |vs: &[Vec<u8>]| -> Vec<Vec<i64>> { vs.iter().map(|v| to_i64(v)).collect() };

    let mut specs: Vec<BranchSpec> = Vec::new();
    let mut forbidden_so_far: Vec<Vec<u8>> = Vec::new();
    for (k, (rep_a, orb_a)) in orbits_a.iter().enumerate() {
        let forb_b = if mode_swap_active {
            forbidden_so_far.clone()
        } else {
            Vec::new()
        };
        let forb_b_set: HashSet<Vec<u8>> = forb_b.iter().cloned().collect();
        if split_set.contains(&k) {
            if let Some(ref bvs) = b_vecs {
                let mut stab_b: Vec<&Mat> = Vec::new();
                if let Some(ref gab) = group_ab {
                    for (ma, mb) in gab {
                        if proj_norm_vec(&apply_mat_vec(ma, rep_a, q), q) == *rep_a {
                            stab_b.push(mb);
                        }
                    }
                }
                let mut visited_b: HashSet<Vec<u8>> = HashSet::new();
                let mut b_orbits: Vec<Vec<Vec<u8>>> = Vec::new();
                for bv in bvs {
                    if visited_b.contains(bv) || forb_b_set.contains(bv) {
                        continue;
                    }
                    let mut orb_b = Vec::new();
                    let mut stack = vec![bv.clone()];
                    visited_b.insert(bv.clone());
                    while let Some(cur) = stack.pop() {
                        for mb in &stab_b {
                            let nxt = proj_norm_vec(&apply_mat_vec(mb, &cur, q), q);
                            if !visited_b.contains(&nxt) && !forb_b_set.contains(&nxt) {
                                visited_b.insert(nxt.clone());
                                stack.push(nxt);
                            }
                        }
                        orb_b.push(cur);
                    }
                    orb_b.sort();
                    b_orbits.push(orb_b);
                }
                b_orbits.sort_by(|a, b| b.len().cmp(&a.len()).then_with(|| a[0].cmp(&b[0])));
                if b_orbits.len() <= max_b_orbits_per_a {
                    for (j, orb_b) in b_orbits.iter().enumerate() {
                        specs.push(BranchSpec {
                            a_orbit_idx: Some(k),
                            b_orbit_idx: Some(j),
                            fixed_a0: Some(to_i64(rep_a)),
                            fixed_b0: Some(to_i64(&orb_b[0])),
                            forbidden_a_vecs: to_i64_list(&forbidden_so_far),
                            forbidden_b_vecs: to_i64_list(&forb_b),
                            a_orbit_size: Some(orb_a.len()),
                            b_orbit_size: Some(orb_b.len()),
                        });
                    }
                } else {
                    specs.push(BranchSpec {
                        a_orbit_idx: Some(k),
                        b_orbit_idx: None,
                        fixed_a0: Some(to_i64(rep_a)),
                        fixed_b0: None,
                        forbidden_a_vecs: to_i64_list(&forbidden_so_far),
                        forbidden_b_vecs: to_i64_list(&forb_b),
                        a_orbit_size: Some(orb_a.len()),
                        b_orbit_size: None,
                    });
                }
            } else {
                specs.push(BranchSpec {
                    a_orbit_idx: Some(k),
                    b_orbit_idx: None,
                    fixed_a0: Some(to_i64(rep_a)),
                    fixed_b0: None,
                    forbidden_a_vecs: to_i64_list(&forbidden_so_far),
                    forbidden_b_vecs: to_i64_list(&forb_b),
                    a_orbit_size: Some(orb_a.len()),
                    b_orbit_size: None,
                });
            }
        } else {
            specs.push(BranchSpec {
                a_orbit_idx: Some(k),
                b_orbit_idx: None,
                fixed_a0: Some(to_i64(rep_a)),
                fixed_b0: None,
                forbidden_a_vecs: to_i64_list(&forbidden_so_far),
                forbidden_b_vecs: to_i64_list(&forb_b),
                a_orbit_size: Some(orb_a.len()),
                b_orbit_size: None,
            });
        }
        forbidden_so_far.extend(orb_a.iter().cloned());
    }

    let g_sz = group_ab.as_ref().map_or(0, Vec::len);
    let eff_ord = if g_sz > 0 {
        g_sz * if mode_swap_active { 2 } else { 1 }
    } else if mode_swap_active {
        2
    } else {
        1
    };
    let meta = json!({
        "n_aut_gens": gens.len(),
        "group_closure_size": g_sz,
        "effective_group_order": eff_ord,
        "mode_swap_active": mode_swap_active,
        "n_a_orbits": orbits_a.len(),
        "a_orbit_sizes": orbits_a.iter().map(|(_, o)| o.len()).collect::<Vec<_>>(),
        "n_total_branches": specs.len(),
    });
    (specs, meta)
}

// ---------------------------------------------------------------------------
// Target Context & Registry (100% Pure Rust, Cache-Compatible JSON)
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
pub struct TargetContext {
    pub target_id: String,
    pub q: u32,
    pub core_rank: usize,
    pub peel_cost: usize,
    pub implied_full_lb_if_unsat: usize,
    pub tc: IntTensor,
    pub mode_perm: [usize; 3],
    pub branch_specs: Vec<BranchSpec>,
    pub aut_meta: Value,
    pub lifts: Option<[Mat; 3]>,
    pub orig_op: Option<String>,
    pub orig_n: Option<Value>,
    pub default_assume_minimal: bool,
    /// Authoritative minimality suffix extracted from `target_id` (`_m0` => `Some(false)`,
    /// `_m1` => `Some(true)`, suffixless legacy target => `None`).
    pub explicit_assume_minimal: Option<bool>,
}

/// Parse an explicit trailing `_m0` / `_m1` minimality suffix from a target ID.
pub fn explicit_target_minimality(target_id: &str) -> Option<bool> {
    if target_id.ends_with("_m0") {
        Some(false)
    } else if target_id.ends_with("_m1") {
        Some(true)
    } else {
        None
    }
}

/// Resolve the authoritative `assume_minimal` obligation for `ctx`, treating any explicit
/// `_m0` / `_m1` suffix as authoritative and `expected` strictly as an assertion.
///
/// For suffixless legacy targets (`ctx.explicit_assume_minimal == None`), strict verification
/// MUST pass an explicit `expected: Some(bool)` — silent defaulting is forbidden (Audit C1).
/// Returns `(effective_assume_minimal, source_tag)`.
pub fn resolve_obligation_minimality(
    ctx: &TargetContext,
    expected: Option<bool>,
) -> Result<(bool, &'static str), String> {
    match ctx.explicit_assume_minimal {
        Some(explicit_am) => {
            if let Some(exp) = expected {
                if exp != explicit_am {
                    return Err(format!(
                        "Minimality override rejected: target '{}' has authoritative explicit suffix _m{}, \
                         which conflicts with expected assume_minimal={}",
                        ctx.target_id,
                        u8::from(explicit_am),
                        exp
                    ));
                }
            }
            let src = if explicit_am {
                "explicit_suffix_m1"
            } else {
                "explicit_suffix_m0"
            };
            Ok((explicit_am, src))
        }
        None => match expected {
            Some(exp) => Ok((exp, "legacy_explicit_bound")),
            None => Err(format!(
                "Suffixless legacy target '{}' requires explicit --assume-minimal (0 or 1); silent default is forbidden",
                ctx.target_id
            )),
        },
    }
}

/// Deterministic SHA-256 digest binding the exact reconstructed concise core tensor
/// (`q`, `peel_cost`, `core_dims`, `mode_perm`, and canonical mod-`q` entries).
pub fn core_tensor_sha256(ctx: &TargetContext) -> String {
    let tm = ctx.tc.mod_q(ctx.q);
    let mut h = Sha256::new();
    h.update(b"frontier-core-v1\n");
    h.update(ctx.q.to_le_bytes());
    h.update((ctx.peel_cost as u64).to_le_bytes());
    for d in tm.dims {
        h.update((d as u64).to_le_bytes());
    }
    for p in ctx.mode_perm {
        h.update((p as u64).to_le_bytes());
    }
    h.update((tm.entries.len() as u64).to_le_bytes());
    for (&(a, b, c), &v) in &tm.entries {
        h.update((a as u64).to_le_bytes());
        h.update((b as u64).to_le_bytes());
        h.update((c as u64).to_le_bytes());
        h.update(v.to_le_bytes());
    }
    let dig = h.finalize();
    let mut hex = String::with_capacity(64);
    for b in dig {
        use std::fmt::Write as _;
        let _ = write!(hex, "{:02x}", b);
    }
    hex
}

/// Return true iff two freshly reconstructed `TargetContext`s share the exact same
/// finite field `q`, `peel_cost`, core dimensions, mode permutation, and mod-`q` tensor entries.
pub fn same_reconstructed_core(a: &TargetContext, b: &TargetContext) -> bool {
    a.q == b.q
        && a.peel_cost == b.peel_cost
        && a.mode_perm == b.mode_perm
        && a.tc.dims == b.tc.dims
        && a.tc.mod_q(a.q).entries == b.tc.mod_q(b.q).entries
}

#[derive(Debug, Clone, Serialize, Deserialize)]
struct CachedTargetSpec {
    target_id: String,
    q: u32,
    core_rank: usize,
    peel_cost: usize,
    implied_full_lb_if_unsat: usize,
    #[serde(rename = "Tc_name")]
    tc_name: String,
    #[serde(rename = "Tc_dims")]
    tc_dims: [usize; 3],
    #[serde(rename = "Tc_entries_list")]
    tc_entries_list: Vec<[i64; 4]>,
    mode_perm: [usize; 3],
    branch_specs: Vec<BranchSpec>,
    aut_meta: Value,
    #[serde(default)]
    lifts: Option<[Vec<Vec<u8>>; 3]>,
    #[serde(default)]
    orig_op: Option<String>,
    #[serde(default)]
    orig_n: Option<Value>,
    #[serde(default = "default_true_val")]
    default_assume_minimal: bool,
}

fn default_true_val() -> bool {
    true
}

#[derive(Debug, Clone)]
enum ParsedTargetKind {
    Structured { op: String, n: usize },
    Rect { dims: [usize; 3] },
}

#[derive(Debug, Clone)]
struct ParsedTarget {
    kind: ParsedTargetKind,
    peel: Option<String>,
    q: u32,
    rank: usize,
    am: Option<bool>,
}

fn parse_target_id(target_id: &str) -> Option<ParsedTarget> {
    // Strip optional trailing _m0 / _m1
    let (rest, am) = if let Some(s) = target_id.strip_suffix("_m0") {
        (s, Some(false))
    } else if let Some(s) = target_id.strip_suffix("_m1") {
        (s, Some(true))
    } else {
        (target_id, None)
    };
    // Parse _f<2|3>_r<rank>
    let (head, q, rank) = if let Some(pos) = rest.rfind("_f2_r") {
        let r = rest[(pos + 5)..].parse::<usize>().ok()?;
        (&rest[..pos], 2u32, r)
    } else if let Some(pos) = rest.rfind("_f3_r") {
        let r = rest[(pos + 5)..].parse::<usize>().ok()?;
        (&rest[..pos], 3u32, r)
    } else {
        return None;
    };
    if rank == 0 {
        return None;
    }
    // Optional peel suffix _ll, _pp, _d<k>
    let (base, peel) = if let Some(b) = head.strip_suffix("_ll") {
        (b, Some("ll".to_string()))
    } else if let Some(b) = head.strip_suffix("_pp") {
        (b, Some("pp".to_string()))
    } else if let Some(pos) = head.rfind("_d") {
        let k_str = &head[(pos + 2)..];
        if !k_str.is_empty() && k_str.chars().all(|c| c.is_ascii_digit()) {
            let k = k_str.parse::<usize>().ok()?;
            if k >= 1 {
                (&head[..pos], Some(format!("d{k}")))
            } else {
                return None;
            }
        } else {
            (head, None)
        }
    } else {
        (head, None)
    };

    // Structured: 2 ASCII lowercase letters + integer n >= 2
    if base.len() >= 3
        && base.as_bytes()[0].is_ascii_lowercase()
        && base.as_bytes()[1].is_ascii_lowercase()
        && base[2..].chars().all(|c| c.is_ascii_digit())
    {
        let op = &base[0..2];
        let n = base[2..].parse::<usize>().ok()?;
        if (mul_op_spec(op).is_some() || t_op_spec(op).is_some()) && n >= 2 {
            return Some(ParsedTarget {
                kind: ParsedTargetKind::Structured {
                    op: op.to_string(),
                    n,
                },
                peel,
                q,
                rank,
                am,
            });
        }
    }

    // Rectangular: optional mm / rect_ / rect prefix then n1xn2xn3
    let rbase = base
        .strip_prefix("rect_")
        .or_else(|| base.strip_prefix("rect"))
        .or_else(|| base.strip_prefix("mm"))
        .unwrap_or(base);
    let parts: Vec<&str> = rbase.split('x').collect();
    if parts.len() == 3 {
        let n1 = parts[0].parse::<usize>().ok()?;
        let n2 = parts[1].parse::<usize>().ok()?;
        let n3 = parts[2].parse::<usize>().ok()?;
        if n1 >= 1 && n2 >= 1 && n3 >= 1 {
            return Some(ParsedTarget {
                kind: ParsedTargetKind::Rect { dims: [n1, n2, n3] },
                peel,
                q,
                rank,
                am,
            });
        }
    }
    None
}

fn apply_generic_peel(
    t: &IntTensor,
    q: u32,
    peel: Option<&str>,
    op: Option<&str>,
    n: Option<usize>,
) -> Result<(IntTensor, Option<[Mat; 3]>, usize), String> {
    match peel {
        None => {
            let (tc, lifts) = concise_reduction(t, q);
            Ok((tc, Some(lifts), 0))
        }
        Some("ll") => {
            let (tc, cost) = apply_verified_lossy_chain(t, q, &[], true)?;
            Ok((tc, None, cost))
        }
        Some("pp") if matches!(op, Some("st") | Some("wt")) && n == Some(3) && q == 3 => {
            let (tc, cost) = apply_verified_lossy_chain(t, q, &[(1, 5), (0, 0)], true)?;
            Ok((tc, None, cost))
        }
        Some("d1") if op == Some("kt") && n == Some(4) && q == 2 => {
            let (tc, cost) = apply_verified_lossy_chain(t, q, &[(0, 0)], true)?;
            Ok((tc, None, cost))
        }
        Some(p) => {
            let n_steps = if p == "pp" {
                2usize
            } else {
                p.strip_prefix('d')
                    .and_then(|s| s.parse::<usize>().ok())
                    .ok_or_else(|| format!("Invalid peel '{p}'"))?
            };
            let (mut cur, mut total_cost, _) = recursive_lossless_peel(&t.mod_q(q), q);
            for _ in 0..n_steps {
                let mut cands = find_corner_peels(&cur, q, false);
                if cands.is_empty() {
                    return Err(format!("No valid corner peel for {} mod {q}", t.name));
                }
                cands.sort_by_key(|c| {
                    (
                        std::cmp::Reverse(c.rank_r0),
                        std::cmp::Reverse(c.is_lossless),
                        c.mode_x,
                        c.idx_x,
                    )
                });
                let best = cands.remove(0);
                if !verify_peel_step(&cur, &best) {
                    return Err(format!("Peel verification failed on {}", t.name));
                }
                total_cost += best.rank_r0;
                cur = apply_peel_step(&cur, &best);
                let (nxt, c, _) = recursive_lossless_peel(&cur, q);
                cur = nxt;
                total_cost += c;
            }
            let (tc, _) = concise_reduction(&cur, q);
            Ok((tc, None, total_cost))
        }
    }
}

fn build_generic_branch_specs(
    parsed: &ParsedTarget,
    tc: &IntTensor,
    lifts: Option<&[Mat; 3]>,
    mp: [usize; 3],
) -> (Vec<BranchSpec>, Value) {
    let q = parsed.q as u8;
    let tp = permute_tensor(tc, mp);
    let [d_a, d_b, d_c] = tp.dims;
    let n_proj_a_ok = proj_count_checked(q, d_a).is_some_and(|n| n <= 1024);
    let n_proj_b_ok = proj_count_checked(q, d_b).is_some_and(|n| n <= 512);
    if !n_proj_a_ok {
        return (
            vec![BranchSpec {
                a_orbit_idx: None,
                b_orbit_idx: None,
                fixed_a0: None,
                fixed_b0: None,
                forbidden_a_vecs: vec![],
                forbidden_b_vecs: vec![],
                a_orbit_size: None,
                b_orbit_size: None,
            }],
            json!({
                "n_aut_gens": 0,
                "group_closure_size": 0,
                "effective_group_order": 1,
                "mode_swap_active": false,
                "n_a_orbits": 0,
                "a_orbit_sizes": [],
                "n_total_branches": 1,
                "orbit_branching_skipped": true,
            }),
        );
    }

    let gens = match (&parsed.kind, parsed.peel.as_deref(), lifts) {
        (ParsedTargetKind::Structured { op, n }, None, Some(l)) if *n <= 5 => {
            build_verified_aut_generators(op, *n, q, tc, l, mp)
        }
        _ if d_a.saturating_add(d_b).saturating_add(d_c) <= 24 => discover_small_tensor_auts(&tp, q),
        _ => Vec::new(),
    };
    let orbits_a = compute_mode_a_orbits(d_a, q, &gens);
    let split_b: Vec<usize> = if orbits_a.len() <= 8 && n_proj_b_ok {
        (0..orbits_a.len().min(4)).collect()
    } else {
        Vec::new()
    };
    let max_group = if d_a <= 4 { 30_000 } else { 8_192 };
    build_orbit_branch_specs_from_gens(tc, q, mp, &gens, &split_b, 128, max_group, true)
}

pub fn load_or_build_target_context(
    target_id: &str,
    cache_dir: &Path,
) -> Result<TargetContext, String> {
    fs::create_dir_all(cache_dir).map_err(|e| e.to_string())?;
    let cache_file = cache_dir.join(format!("{target_id}.json"));
    if cache_file.exists() {
        let raw = fs::read_to_string(&cache_file)
            .map_err(|e| format!("Failed reading {}: {e}", cache_file.display()))?;
        let c: CachedTargetSpec = serde_json::from_str(&raw)
            .map_err(|e| format!("Failed parsing {}: {e}", cache_file.display()))?;
        let tc = IntTensor::from_entries_list(c.tc_name, c.tc_dims, &c.tc_entries_list);
        let explicit_assume_minimal = explicit_target_minimality(&c.target_id);
        let default_assume_minimal = explicit_assume_minimal.unwrap_or(c.default_assume_minimal);
        return Ok(TargetContext {
            target_id: c.target_id,
            q: c.q,
            core_rank: c.core_rank,
            peel_cost: c.peel_cost,
            implied_full_lb_if_unsat: c.implied_full_lb_if_unsat,
            tc,
            mode_perm: c.mode_perm,
            branch_specs: c.branch_specs,
            aut_meta: c.aut_meta,
            lifts: c.lifts,
            orig_op: c.orig_op,
            orig_n: c.orig_n,
            default_assume_minimal,
            explicit_assume_minimal,
        });
    }

    let ctx = build_target_context_fresh(target_id)?;
    let cached = CachedTargetSpec {
        target_id: ctx.target_id.clone(),
        q: ctx.q,
        core_rank: ctx.core_rank,
        peel_cost: ctx.peel_cost,
        implied_full_lb_if_unsat: ctx.implied_full_lb_if_unsat,
        tc_name: ctx.tc.name.clone(),
        tc_dims: ctx.tc.dims,
        tc_entries_list: ctx.tc.entries_list(),
        mode_perm: ctx.mode_perm,
        branch_specs: ctx.branch_specs.clone(),
        aut_meta: ctx.aut_meta.clone(),
        lifts: ctx.lifts.clone(),
        orig_op: ctx.orig_op.clone(),
        orig_n: ctx.orig_n.clone(),
        default_assume_minimal: ctx.default_assume_minimal,
    };
    atomic_write_json(&cache_file, &cached, false)
        .map_err(|e| format!("Failed writing {}: {e}", cache_file.display()))?;
    Ok(ctx)
}

/// Build a fresh target context strictly in memory without reading any legacy checkpoint or cache.
pub fn build_target_context_fresh(target_id: &str) -> Result<TargetContext, String> {
    if target_id == "tiny_sat_ss2_f2_r6" {
        let t = build_structured_tensor("ss", 2)?;
        let (tc, lifts) = concise_reduction(&t, 2);
        let mp = canonical_mode_perm(tc.dims);
        return Ok(TargetContext {
            target_id: target_id.to_string(),
            q: 2,
            core_rank: 6,
            peel_cost: 0,
            implied_full_lb_if_unsat: 7,
            tc,
            mode_perm: mp,
            branch_specs: vec![BranchSpec {
                a_orbit_idx: None,
                b_orbit_idx: None,
                fixed_a0: None,
                fixed_b0: None,
                forbidden_a_vecs: vec![],
                forbidden_b_vecs: vec![],
                a_orbit_size: None,
                b_orbit_size: None,
            }],
            aut_meta: json!({"n_total_branches": 1}),
            lifts: Some(lifts),
            orig_op: Some("ss".to_string()),
            orig_n: Some(json!(2)),
            default_assume_minimal: false,
            explicit_assume_minimal: None,
        });
    }

    if target_id == "ss3_f2_r10" {
        let t = build_structured_tensor("ss", 3)?;
        let (tc, lifts) = concise_reduction(&t, 2);
        let mp = canonical_mode_perm(tc.dims);
        let gens = build_verified_aut_generators("ss", 3, 2, &tc, &lifts, mp);
        let (specs, meta) =
            build_orbit_branch_specs_from_gens(&tc, 2, mp, &gens, &[0, 1, 2, 3], 128, 8192, true);
        return Ok(TargetContext {
            target_id: target_id.to_string(),
            q: 2,
            core_rank: 10,
            peel_cost: 0,
            implied_full_lb_if_unsat: 11,
            tc,
            mode_perm: mp,
            branch_specs: specs,
            aut_meta: meta,
            lifts: Some(lifts),
            orig_op: Some("ss".to_string()),
            orig_n: Some(json!(3)),
            default_assume_minimal: true,
            explicit_assume_minimal: None,
        });
    }

    if target_id == "kg3_f2_r12" {
        let t = build_structured_tensor("kg", 3)?;
        let (tc, lifts) = concise_reduction(&t, 2);
        let mp = canonical_mode_perm(tc.dims);
        let gens = build_verified_aut_generators("kg", 3, 2, &tc, &lifts, mp);
        let (specs, meta) =
            build_orbit_branch_specs_from_gens(&tc, 2, mp, &gens, &[0], 128, 30000, true);
        return Ok(TargetContext {
            target_id: target_id.to_string(),
            q: 2,
            core_rank: 12,
            peel_cost: 0,
            implied_full_lb_if_unsat: 13,
            tc,
            mode_perm: mp,
            branch_specs: specs,
            aut_meta: meta,
            lifts: Some(lifts),
            orig_op: Some("kg".to_string()),
            orig_n: Some(json!(3)),
            default_assume_minimal: true,
            explicit_assume_minimal: None,
        });
    }

    if target_id == "kt4_d1_f2_r11" {
        let t = build_structured_tensor("kt", 4)?;
        let (tc, cost) = apply_verified_lossy_chain(&t, 2, &[(0, 0)], true)?;
        let mp = canonical_mode_perm(tc.dims);
        let gens = discover_small_tensor_auts(&permute_tensor(&tc, mp), 2);
        let (specs, meta) =
            build_orbit_branch_specs_from_gens(&tc, 2, mp, &gens, &[0, 1, 2, 3], 128, 8192, true);
        return Ok(TargetContext {
            target_id: target_id.to_string(),
            q: 2,
            core_rank: 11,
            peel_cost: cost,
            implied_full_lb_if_unsat: cost + 12,
            tc,
            mode_perm: mp,
            branch_specs: specs,
            aut_meta: meta,
            lifts: None,
            orig_op: Some("kt".to_string()),
            orig_n: Some(json!(4)),
            default_assume_minimal: true,
            explicit_assume_minimal: None,
        });
    }

    let parsed = parse_target_id(target_id)
        .ok_or_else(|| format!("Unknown or malformed target_id '{target_id}'"))?;
    let (t, orig_op, orig_n) = match &parsed.kind {
        ParsedTargetKind::Structured { op, n } => (
            build_structured_tensor(op, *n)?,
            Some(op.clone()),
            Some(json!(*n)),
        ),
        ParsedTargetKind::Rect { dims } => (
            try_build_rect_matmul_tensor(dims[0], dims[1], dims[2])?,
            Some("rect".to_string()),
            Some(json!([dims[0], dims[1], dims[2]])),
        ),
    };
    let (op_ref, n_opt) = match &parsed.kind {
        ParsedTargetKind::Structured { op, n } => (Some(op.as_str()), Some(*n)),
        ParsedTargetKind::Rect { .. } => (None, None),
    };
    let (tc, lifts, peel_cost) =
        apply_generic_peel(&t, parsed.q, parsed.peel.as_deref(), op_ref, n_opt)?;
    let mp = canonical_mode_perm(tc.dims);
    let (specs, meta) = build_generic_branch_specs(&parsed, &tc, lifts.as_ref(), mp);

    // Sound default for assume_minimal:
    // - Explicit `_m0` / `_m1` always wins.
    // - Otherwise `true` ONLY when flattening bound alone proves R(Tc) >= rank (rank <= max(Tc.dims)).
    //   Never silently infer m1 from unverified historical state files!
    let max_dim = tc.dims[0].max(tc.dims[1]).max(tc.dims[2]);
    let default_assume_minimal = parsed.am.unwrap_or(parsed.rank <= max_dim);
    let implied_full_lb_if_unsat = peel_cost
        .checked_add(parsed.rank)
        .and_then(|v| v.checked_add(1))
        .ok_or_else(|| format!("Rank lower-bound arithmetic overflow for '{target_id}'"))?;

    Ok(TargetContext {
        target_id: target_id.to_string(),
        q: parsed.q,
        core_rank: parsed.rank,
        peel_cost,
        implied_full_lb_if_unsat,
        tc,
        mode_perm: mp,
        branch_specs: specs,
        aut_meta: meta,
        lifts,
        orig_op,
        orig_n,
        default_assume_minimal,
        explicit_assume_minimal: parsed.am,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn core_targets_match_expected_geometry_and_orbits() {
        let ss3 = build_target_context_fresh("ss3_f2_r11").unwrap();
        assert_eq!(ss3.q, 2);
        assert_eq!(ss3.tc.dims, [6, 6, 9]);
        assert_eq!(ss3.branch_specs.len(), 37);

        let kg3 = build_target_context_fresh("kg3_f2_r14_m1").unwrap();
        assert_eq!(kg3.q, 2);
        assert_eq!(kg3.tc.dims, [3, 9, 9]);
        assert_eq!(kg3.branch_specs.len(), 5);
        assert!(kg3.default_assume_minimal);

        let st3_pp = build_target_context_fresh("st3_pp_f3_r7_m0").unwrap();
        assert_eq!(st3_pp.q, 3);
        assert_eq!(st3_pp.tc.dims, [4, 4, 6]);
        assert_eq!(st3_pp.peel_cost, 2);
        assert_eq!(st3_pp.implied_full_lb_if_unsat, 10);
        assert!(!st3_pp.default_assume_minimal);

        let wt3_pp = build_target_context_fresh("wt3_pp_f3_r7_m0").unwrap();
        assert_eq!(wt3_pp.q, 3);
        assert_eq!(wt3_pp.tc.dims, [4, 4, 6]);
        assert_eq!(wt3_pp.peel_cost, 2);
        assert_eq!(wt3_pp.implied_full_lb_if_unsat, 10);
    }
}
