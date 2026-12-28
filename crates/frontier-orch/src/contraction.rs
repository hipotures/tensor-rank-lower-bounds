//! Pure-Rust Symbolic Sylvester Contraction Encodings (`F_2` v1/v2/v3/v4/auto and `F_3` v1/v2).
//!
//! Zero Python dependencies — exact clause-for-clause, variable-for-variable port of
//! `tools/contraction_tight.py`, matching every replay ABI version tag.

use crate::encoder::{f3_gate_tables, CnfBuilder, EncodedInstance, FactorVars};
use crate::tensor::{permute_tensor, BranchSpec, IntTensor};
use std::collections::{HashMap, HashSet};

pub const MAX_ENUM_PROFILES: usize = 20_000;
pub const MAX_ENUM_CLAUSES: usize = 100_000;
pub const MAX_DIRECTIONS: usize = 63;
/// Maximum supported mode width for u64 bit-packed F2 contraction encoders.
/// Widths > 63 would alias bit positions modulo 64 on release builds and are strictly rejected.
pub const MAX_F2_CONTRACTION_WIDTH: usize = 63;

fn validate_f2_dims(dims: [usize; 3]) -> Result<(), String> {
    if dims.iter().any(|&d| d == 0 || d > MAX_F2_CONTRACTION_WIDTH) {
        return Err(format!(
            "Unsupported F2 contraction dimensions {:?}: all three modes must be in 1..={} (u64 bit-packing rejects width > 63 to prevent shift aliasing)",
            dims, MAX_F2_CONTRACTION_WIDTH
        ));
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// F_2 Helpers (bit-packed strictly up to 63 dims)
// ---------------------------------------------------------------------------

fn f2_directions(dimension: usize) -> Vec<u64> {
    assert!(dimension >= 1 && dimension <= MAX_F2_CONTRACTION_WIDTH);
    if dimension <= 6 {
        return (1u64..(1u64 << dimension)).collect();
    }
    let mut out = Vec::with_capacity(MAX_DIRECTIONS);
    for i in 0..dimension {
        if out.len() == MAX_DIRECTIONS {
            return out;
        }
        out.push(1u64 << i);
    }
    for i in 0..dimension {
        for j in (i + 1)..dimension {
            if out.len() == MAX_DIRECTIONS {
                return out;
            }
            out.push((1u64 << i) | (1u64 << j));
        }
    }
    out
}

fn f2_rref(rows: &[u64], width: usize) -> (Vec<u64>, Vec<usize>) {
    assert!(width <= MAX_F2_CONTRACTION_WIDTH);
    let mut mat = rows.to_vec();
    let mut pivots = Vec::new();
    for j in 0..width {
        let k = pivots.len();
        let Some(piv) = (k..mat.len()).find(|&i| ((mat[i] >> j) & 1) != 0) else {
            continue;
        };
        mat.swap(k, piv);
        for i in 0..mat.len() {
            if i != k && ((mat[i] >> j) & 1) != 0 {
                mat[i] ^= mat[k];
            }
        }
        pivots.push(j);
    }
    mat.truncate(pivots.len());
    (mat, pivots)
}

fn f2_nullspace(rows: &[u64], width: usize) -> Vec<u64> {
    assert!(width <= MAX_F2_CONTRACTION_WIDTH);
    let (reduced, pivots) = f2_rref(rows, width);
    let piv_set: HashSet<usize> = pivots.iter().copied().collect();
    let mut basis = Vec::new();
    for j in 0..width {
        if piv_set.contains(&j) {
            continue;
        }
        let mut mask = 1u64 << j;
        for (&row, &p) in reduced.iter().zip(&pivots) {
            if ((row >> j) & 1) != 0 {
                mask |= 1u64 << p;
            }
        }
        basis.push(mask);
    }
    basis
}

fn f2_min_weight_nullspace(rows: &[u64], width: usize) -> Vec<u64> {
    assert!(width <= MAX_F2_CONTRACTION_WIDTH);
    if width > 12 {
        return f2_nullspace(rows, width);
    }
    let (_, pivots) = f2_rref(rows, width);
    let target_dim = width - pivots.len();
    if target_dim == 0 {
        return Vec::new();
    }
    let mut cands: Vec<u64> = (1u64..(1u64 << width)).collect();
    cands.sort_by_key(|&m| (m.count_ones(), m));
    let mut basis = Vec::with_capacity(target_dim);
    let mut span: HashSet<u64> = HashSet::new();
    span.insert(0);
    for mask in cands {
        if !span.contains(&mask) && rows.iter().all(|&row| ((mask & row).count_ones() & 1) == 0) {
            basis.push(mask);
            if basis.len() == target_dim {
                break;
            }
            let existing: Vec<u64> = span.iter().copied().collect();
            for v in existing {
                span.insert(mask ^ v);
            }
        }
    }
    basis
}

fn parity(cnf: &mut CnfBuilder, literals: &[i32], false_lit: i32) -> Result<i32, String> {
    if literals.is_empty() {
        return Ok(false_lit);
    }
    let mut x = literals[0];
    for &y in &literals[1..] {
        let z = cnf.try_new_var()?;
        cnf.add(vec![-x, -y, -z]);
        cnf.add(vec![x, y, -z]);
        cnf.add(vec![x, -y, z]);
        cnf.add(vec![-x, y, z]);
        x = z;
    }
    Ok(x)
}

fn thresholds(
    cnf: &mut CnfBuilder,
    literals: &[i32],
    limit: usize,
    true_lit: i32,
) -> Result<Vec<i32>, String> {
    let mut prev = vec![-true_lit; limit + 1];
    prev[0] = true_lit;
    for (idx, &x) in literals.iter().enumerate() {
        let i = idx + 1;
        let mut curr = vec![-true_lit; limit + 1];
        curr[0] = true_lit;
        let hi = i.min(limit);
        for k in 1..=hi {
            let a = prev[k];
            let b = prev[k - 1];
            let y = cnf.try_new_var()?;
            cnf.add(vec![-a, y]);
            cnf.add(vec![-x, -b, y]);
            cnf.add(vec![-y, a, x]);
            cnf.add(vec![-y, a, b]);
            curr[k] = y;
        }
        prev = curr;
    }
    Ok(prev)
}

fn f2_vars(enc: &EncodedInstance) -> Result<(&[Vec<i32>], &[Vec<i32>], &[Vec<i32>]), String> {
    match &enc.vars {
        FactorVars::F2 { a, b, c } => Ok((a, b, c)),
        FactorVars::F3 { .. } => Err("Symbolic F2 contraction encoding requires F2".into()),
    }
}

fn f3_vars(
    enc: &EncodedInstance,
) -> Result<(&[Vec<(i32, i32)>], &[Vec<(i32, i32)>], &[Vec<(i32, i32)>]), String> {
    match &enc.vars {
        FactorVars::F3 { a, b, c } => Ok((a, b, c)),
        FactorVars::F2 { .. } => Err("F3 contraction encoding requires F3".into()),
    }
}

// ---------------------------------------------------------------------------
// F_2 v1, auto-v1, v2, v3, v4
// ---------------------------------------------------------------------------

pub fn extra_clauses_f2_v1(enc: &EncodedInstance, tensor: &IntTensor) -> Result<CnfBuilder, String> {
    if enc.q != 2 {
        return Err("Symbolic contraction encoding requires F2".into());
    }
    let (a_vars, b_vars, c_vars) = f2_vars(enc)?;
    let tp = permute_tensor(tensor, enc.perm);
    let [da, db, dc] = tp.dims;
    let rank = enc.rank;
    if enc.dims_abc != [da, db, dc] {
        return Err("Tensor geometry and factor layout differ".into());
    }
    validate_f2_dims([da, db, dc])?;
    let mut cnf = CnfBuilder::with_start_vars(enc.cnf.n_vars);
    let true_lit = cnf.try_new_var()?;
    cnf.add(vec![true_lit]);
    for u in f2_directions(da) {
        let mut rows = vec![0u64; db];
        let mut cols = vec![0u64; dc];
        for (&(a, b, c), &value) in &tp.entries {
            if ((u >> a) & 1) != 0 && (value & 1) != 0 {
                rows[b] ^= 1u64 << c;
                cols[c] ^= 1u64 << b;
            }
        }
        let (_, pivots) = f2_rref(&rows, dc);
        let rho = pivots.len();
        if rho == 0 {
            continue;
        }
        if rho > rank {
            cnf.add(vec![-true_lit]);
            break;
        }
        let mut active = Vec::with_capacity(rank);
        for i in 0..rank {
            let lits: Vec<i32> = (0..da)
                .filter(|&a| ((u >> a) & 1) != 0)
                .map(|a| a_vars[a][i])
                .collect();
            active.push(parity(&mut cnf, &lits, -true_lit)?);
        }
        let counts = thresholds(&mut cnf, &active, rho + 1, true_lit)?;
        cnf.add(vec![counts[rho]]);
        let higher = counts[rho + 1];
        for (factors, checks) in [(b_vars, f2_nullspace(&cols, db)), (c_vars, f2_nullspace(&rows, dc))] {
            for (i, &z) in active.iter().enumerate() {
                for &mask in &checks {
                    let lits: Vec<i32> = (0..factors.len())
                        .filter(|&j| ((mask >> j) & 1) != 0)
                        .map(|j| factors[j][i])
                        .collect();
                    let p = parity(&mut cnf, &lits, -true_lit)?;
                    cnf.add(vec![higher, -z, -p]);
                }
            }
        }
    }
    Ok(cnf)
}

fn comb_u128(n: usize, k: usize) -> u128 {
    if k > n {
        return 0;
    }
    let k = k.min(n - k);
    let mut num = 1u128;
    for i in 1..=k {
        num = num.saturating_mul((n - k + i) as u128) / (i as u128);
    }
    num
}

fn combinations_with_replacement(start: usize, end: usize, k: usize) -> Vec<Vec<usize>> {
    let mut out = Vec::new();
    let mut cur = Vec::with_capacity(k);
    fn rec(lo: usize, end: usize, rem: usize, cur: &mut Vec<usize>, out: &mut Vec<Vec<usize>>) {
        if rem == 0 {
            out.push(cur.clone());
            return;
        }
        for v in lo..end {
            cur.push(v);
            rec(v, end, rem - 1, cur, out);
            cur.pop();
        }
    }
    rec(start, end, k, &mut cur, &mut out);
    out
}

pub fn extra_clauses_f2_auto(
    enc: &EncodedInstance,
    tensor: &IntTensor,
    branch: &BranchSpec,
    assume_minimal: bool,
) -> Result<CnfBuilder, String> {
    if enc.q != 2 {
        return Err("Automatic contraction encoding requires F2".into());
    }
    let (a_vars, b_vars, c_vars) = f2_vars(enc)?;
    let tp = permute_tensor(tensor, enc.perm);
    let [da, db, dc] = tp.dims;
    let rank = enc.rank;
    if enc.dims_abc != [da, db, dc] {
        return Err("Tensor geometry and factor layout differ".into());
    }
    validate_f2_dims([da, db, dc])?;
    if !(1..=4).contains(&da) || !(1..=32).contains(&rank) {
        return extra_clauses_f2_v1(enc, tensor);
    }
    let alpha_lo = usize::from(assume_minimal);
    let alpha_hi = 1usize << da;
    let alpha_len = alpha_hi - alpha_lo;
    let separate = branch.fixed_a0.is_some() || branch.fixed_b0.is_some();
    let expected = (assume_minimal, usize::from(separate), branch.fixed_a0.clone());
    if enc.f2_order.as_ref() != Some(&expected) {
        return extra_clauses_f2_v1(enc, tensor);
    }
    let first: Vec<Option<usize>> = if let Some(ref fa) = branch.fixed_a0 {
        if fa.len() != da {
            return Err("Unexpected fixed A column width".into());
        }
        let mut val = 0usize;
        for (i, &v) in fa.iter().enumerate() {
            val |= ((v & 1) as usize) << (da - 1 - i);
        }
        vec![Some(val)]
    } else if separate {
        (alpha_lo..alpha_hi).map(Some).collect()
    } else {
        vec![None]
    };
    let tail = rank - usize::from(separate);
    let cand_count = (first.len() as u128).saturating_mul(comb_u128(alpha_len + tail - 1, tail));
    if cand_count > MAX_ENUM_PROFILES as u128 {
        return extra_clauses_f2_v1(enc, tensor);
    }

    let coordinates = |value: usize| -> u64 {
        let mut out = 0u64;
        for i in 0..da {
            if ((value >> (da - 1 - i)) & 1) != 0 {
                out |= 1u64 << i;
            }
        }
        out
    };

    let mut spaces = Vec::new();
    for u in f2_directions(da) {
        let mut rows = vec![0u64; db];
        let mut cols = vec![0u64; dc];
        for (&(a, b, c), &v) in &tp.entries {
            if ((u >> a) & 1) != 0 && (v & 1) != 0 {
                rows[b] ^= 1u64 << c;
                cols[c] ^= 1u64 << b;
            }
        }
        let rho = f2_rref(&rows, dc).1.len();
        if rho > 0 {
            spaces.push((u, rho, f2_nullspace(&cols, db), f2_nullspace(&rows, dc)));
        }
    }

    let mut cnf = CnfBuilder::with_start_vars(enc.cnf.n_vars);
    let one = cnf.try_new_var()?;
    cnf.add(vec![one]);
    let mut selectors = Vec::new();
    let mut parity_cache: HashMap<(u8, usize, u64), i32> = HashMap::new();
    let rests = combinations_with_replacement(alpha_lo, alpha_hi, tail);

    for &leading in &first {
        for rest in &rests {
            let mut profile = Vec::with_capacity(rank);
            if let Some(ld) = leading {
                profile.push(coordinates(ld));
            }
            for &v in rest {
                profile.push(coordinates(v));
            }
            let active: Vec<Vec<usize>> = spaces
                .iter()
                .map(|(u, _, _, _)| {
                    profile
                        .iter()
                        .enumerate()
                        .filter_map(|(i, &v)| (((u & v).count_ones() & 1) != 0).then_some(i))
                        .collect()
                })
                .collect();
            if active
                .iter()
                .zip(&spaces)
                .any(|(terms, space)| terms.len() < space.1)
            {
                continue;
            }
            let sel = cnf.try_new_var()?;
            selectors.push(sel);
            for a in 0..da {
                for (i, &v) in profile.iter().enumerate() {
                    let lit = a_vars[a][i];
                    cnf.add(vec![-sel, if ((v >> a) & 1) != 0 { lit } else { -lit }]);
                }
            }
            for (terms, (_, rho, bc, cc)) in active.iter().zip(&spaces) {
                if terms.len() != *rho {
                    continue;
                }
                for (axis, factors, checks) in [(1u8, b_vars, bc), (2u8, c_vars, cc)] {
                    for &i in terms {
                        for &mask in checks {
                            let key = (axis, i, mask);
                            let p = if let Some(&cached) = parity_cache.get(&key) {
                                cached
                            } else {
                                let lits: Vec<i32> = (0..factors.len())
                                    .filter(|&j| ((mask >> j) & 1) != 0)
                                    .map(|j| factors[j][i])
                                    .collect();
                                let l = parity(&mut cnf, &lits, -one)?;
                                parity_cache.insert(key, l);
                                l
                            };
                            cnf.add(vec![-sel, -p]);
                        }
                    }
                }
            }
            if cnf.clauses.len() + 1 > MAX_ENUM_CLAUSES {
                return extra_clauses_f2_v1(enc, tensor);
            }
        }
    }
    if !selectors.is_empty() {
        cnf.add(selectors);
    } else {
        cnf.add(vec![-one]);
    }
    Ok(cnf)
}

fn get_parity_cached(
    cnf: &mut CnfBuilder,
    cache: &mut HashMap<(u8, usize, u64), i32>,
    true_lit: i32,
    axis: u8,
    factors: &[Vec<i32>],
    col: usize,
    mask: u64,
) -> Result<i32, String> {
    assert!(factors.len() <= MAX_F2_CONTRACTION_WIDTH);
    let key = (axis, col, mask);
    if let Some(&lit) = cache.get(&key) {
        return Ok(lit);
    }
    let lits: Vec<i32> = (0..factors.len())
        .filter(|&j| ((mask >> j) & 1) != 0)
        .map(|j| factors[j][col])
        .collect();
    let lit = parity(cnf, &lits, -true_lit)?;
    cache.insert(key, lit);
    Ok(lit)
}

pub fn extra_clauses_f2_v2(enc: &EncodedInstance, tensor: &IntTensor) -> Result<CnfBuilder, String> {
    if enc.q != 2 {
        return Err("Symbolic contraction encoding requires F2".into());
    }
    let (a_vars, b_vars, c_vars) = f2_vars(enc)?;
    let tp = permute_tensor(tensor, enc.perm);
    let [da, db, dc] = tp.dims;
    let rank = enc.rank;
    if enc.dims_abc != [da, db, dc] {
        return Err("Tensor geometry and factor layout differ".into());
    }
    validate_f2_dims([da, db, dc])?;
    let mut cnf = CnfBuilder::with_start_vars(enc.cnf.n_vars);
    let true_lit = cnf.try_new_var()?;
    cnf.add(vec![true_lit]);
    let mut parity_cache = HashMap::new();

    for u in f2_directions(da) {
        let mut rows = vec![0u64; db];
        let mut cols = vec![0u64; dc];
        for (&(a, b, c), &value) in &tp.entries {
            if ((u >> a) & 1) != 0 && (value & 1) != 0 {
                rows[b] ^= 1u64 << c;
                cols[c] ^= 1u64 << b;
            }
        }
        let rho = f2_rref(&rows, dc).1.len();
        if rho == 0 {
            continue;
        }
        if rho > rank {
            cnf.add(vec![-true_lit]);
            break;
        }
        let mut active = Vec::with_capacity(rank);
        for i in 0..rank {
            active.push(get_parity_cached(
                &mut cnf,
                &mut parity_cache,
                true_lit,
                0,
                a_vars,
                i,
                u,
            )?);
        }
        let limit = (rank + 1).min(rho + 2);
        let counts = thresholds(&mut cnf, &active, limit, true_lit)?;
        cnf.add(vec![counts[rho]]);
        let higher1 = if rho + 1 <= limit { counts[rho + 1] } else { -true_lit };
        let higher2 = if rho + 2 <= limit { counts[rho + 2] } else { -true_lit };
        let b_checks = f2_min_weight_nullspace(&cols, db);
        let c_checks = f2_min_weight_nullspace(&rows, dc);
        let mut b_terms = Vec::with_capacity(rank * b_checks.len());
        for (i, &z) in active.iter().enumerate() {
            for &mask in &b_checks {
                let p =
                    get_parity_cached(&mut cnf, &mut parity_cache, true_lit, 1, b_vars, i, mask)?;
                b_terms.push((z, p));
            }
        }
        let mut c_terms = Vec::with_capacity(rank * c_checks.len());
        for (i, &z) in active.iter().enumerate() {
            for &mask in &c_checks {
                let p =
                    get_parity_cached(&mut cnf, &mut parity_cache, true_lit, 2, c_vars, i, mask)?;
                c_terms.push((z, p));
            }
        }
        for &(z, p) in &b_terms {
            cnf.add(vec![higher1, -z, -p]);
        }
        for &(z, p) in &c_terms {
            cnf.add(vec![higher1, -z, -p]);
        }
        if rho + 1 <= rank && !b_checks.is_empty() && !c_checks.is_empty() {
            let dich = cnf.try_new_var()?;
            for &(z, p) in &b_terms {
                cnf.add(vec![higher2, dich, -z, -p]);
            }
            for &(z, p) in &c_terms {
                cnf.add(vec![higher2, -dich, -z, -p]);
            }
        }
    }
    Ok(cnf)
}

fn add_f2_rank_le1(
    cnf: &mut CnfBuilder,
    active: &[i32],
    checks_lits: &[Vec<i32>],
    le1_lit: i32,
) -> Result<(), String> {
    let q = checks_lits[0].len();
    let mut v = Vec::with_capacity(q);
    for _ in 0..q {
        v.push(cnf.try_new_var()?);
    }
    let mut f = Vec::with_capacity(active.len());
    for _ in 0..active.len() {
        f.push(cnf.try_new_var()?);
    }
    for (m, &z_m) in active.iter().enumerate() {
        let row = &checks_lits[m];
        let f_m = f[m];
        for j in 0..q {
            let p = row[j];
            let v_j = v[j];
            cnf.add(vec![-le1_lit, -z_m, -p, f_m]);
            cnf.add(vec![-le1_lit, -z_m, -p, v_j]);
            cnf.add(vec![-le1_lit, -z_m, -f_m, -v_j, p]);
        }
    }
    Ok(())
}

pub fn extra_clauses_f2_v3(enc: &EncodedInstance, tensor: &IntTensor) -> Result<CnfBuilder, String> {
    if enc.q != 2 {
        return Err("Symbolic contraction encoding requires F2".into());
    }
    let (a_vars, b_vars, c_vars) = f2_vars(enc)?;
    let tp = permute_tensor(tensor, enc.perm);
    let [da, db, dc] = tp.dims;
    let rank = enc.rank;
    if enc.dims_abc != [da, db, dc] {
        return Err("Tensor geometry and factor layout differ".into());
    }
    validate_f2_dims([da, db, dc])?;
    let mut cnf = CnfBuilder::with_start_vars(enc.cnf.n_vars);
    let true_lit = cnf.try_new_var()?;
    cnf.add(vec![true_lit]);
    let mut parity_cache = HashMap::new();

    for u in f2_directions(da) {
        let mut rows = vec![0u64; db];
        let mut cols = vec![0u64; dc];
        for (&(a, b, c), &value) in &tp.entries {
            if ((u >> a) & 1) != 0 && (value & 1) != 0 {
                rows[b] ^= 1u64 << c;
                cols[c] ^= 1u64 << b;
            }
        }
        let rho = f2_rref(&rows, dc).1.len();
        if rho == 0 {
            continue;
        }
        if rho > rank {
            cnf.add(vec![-true_lit]);
            break;
        }
        let mut active = Vec::with_capacity(rank);
        for i in 0..rank {
            active.push(get_parity_cached(
                &mut cnf,
                &mut parity_cache,
                true_lit,
                0,
                a_vars,
                i,
                u,
            )?);
        }
        let limit = (rank + 1).min(rho + 3);
        let counts = thresholds(&mut cnf, &active, limit, true_lit)?;
        cnf.add(vec![counts[rho]]);
        let higher1 = if rho + 1 <= limit { counts[rho + 1] } else { -true_lit };
        let higher2 = if rho + 2 <= limit { counts[rho + 2] } else { -true_lit };
        let higher3 = if rho + 3 <= limit { counts[rho + 3] } else { -true_lit };
        let b_checks = f2_min_weight_nullspace(&cols, db);
        let c_checks = f2_min_weight_nullspace(&rows, dc);
        let mut b_rows: Vec<Vec<i32>> = Vec::new();
        if !b_checks.is_empty() {
            b_rows.reserve(rank);
            for i in 0..rank {
                let mut row = Vec::with_capacity(b_checks.len());
                for &mask in &b_checks {
                    row.push(get_parity_cached(
                        &mut cnf,
                        &mut parity_cache,
                        true_lit,
                        1,
                        b_vars,
                        i,
                        mask,
                    )?);
                }
                b_rows.push(row);
            }
        }
        let mut c_rows: Vec<Vec<i32>> = Vec::new();
        if !c_checks.is_empty() {
            c_rows.reserve(rank);
            for i in 0..rank {
                let mut row = Vec::with_capacity(c_checks.len());
                for &mask in &c_checks {
                    row.push(get_parity_cached(
                        &mut cnf,
                        &mut parity_cache,
                        true_lit,
                        2,
                        c_vars,
                        i,
                        mask,
                    )?);
                }
                c_rows.push(row);
            }
        }

        for (i, &z) in active.iter().enumerate() {
            if !b_rows.is_empty() {
                for &p in &b_rows[i] {
                    cnf.add(vec![higher1, -z, -p]);
                }
            }
            if !c_rows.is_empty() {
                for &p in &c_rows[i] {
                    cnf.add(vec![higher1, -z, -p]);
                }
            }
        }

        if rho + 1 <= rank {
            let mut eb_nz = None;
            let mut ec_nz = None;
            if !b_checks.is_empty() && !c_checks.is_empty() {
                let eb = cnf.try_new_var()?;
                let ec = cnf.try_new_var()?;
                for (i, &z) in active.iter().enumerate() {
                    for &p in &b_rows[i] {
                        cnf.add(vec![-z, -p, eb]);
                    }
                    for &p in &c_rows[i] {
                        cnf.add(vec![-z, -p, ec]);
                    }
                }
                cnf.add(vec![higher2, -eb, -ec]);
                eb_nz = Some(eb);
                ec_nz = Some(ec);
            }

            let mut eb_le1 = None;
            let mut ec_le1 = None;
            if b_checks.len() >= 2 {
                let le1 = cnf.try_new_var()?;
                add_f2_rank_le1(&mut cnf, &active, &b_rows, le1)?;
                cnf.add(vec![higher2, le1]);
                eb_le1 = Some(le1);
            }
            if c_checks.len() >= 2 {
                let le1 = cnf.try_new_var()?;
                add_f2_rank_le1(&mut cnf, &active, &c_rows, le1)?;
                cnf.add(vec![higher2, le1]);
                ec_le1 = Some(le1);
            }

            if rho + 2 <= rank && !b_checks.is_empty() && !c_checks.is_empty() {
                let (eb, ec) = (eb_nz.unwrap(), ec_nz.unwrap());
                if let Some(le1) = eb_le1 {
                    cnf.add(vec![higher3, -eb, -ec, le1]);
                }
                if let Some(le1) = ec_le1 {
                    cnf.add(vec![higher3, -eb, -ec, le1]);
                }
            }
        }
    }
    Ok(cnf)
}

fn add_f2_rank_le2(
    cnf: &mut CnfBuilder,
    cache: &mut HashMap<(u8, usize, u64), i32>,
    true_lit: i32,
    active: &[i32],
    axis: u8,
    var_vecs: &[Vec<i32>],
    basis_masks: &[u64],
    le2_lit: i32,
) -> Result<(), String> {
    assert_eq!(basis_masks.len(), 3);
    let mut sel_vars = Vec::with_capacity(7);
    for w in 1u8..8 {
        let mut comb_mask = 0u64;
        for j in 0..3 {
            if ((w >> j) & 1) != 0 {
                comb_mask ^= basis_masks[j];
            }
        }
        let sel_w = cnf.try_new_var()?;
        sel_vars.push(sel_w);
        for (m, &z_m) in active.iter().enumerate() {
            let p = get_parity_cached(cnf, cache, true_lit, axis, var_vecs, m, comb_mask)?;
            if p == true_lit {
                cnf.add(vec![-sel_w, -z_m]);
            } else if p == -true_lit {
                continue;
            } else {
                cnf.add(vec![-sel_w, -z_m, -p]);
            }
        }
    }
    let mut cl = Vec::with_capacity(8);
    cl.push(-le2_lit);
    cl.extend(sel_vars);
    cnf.add(cl);
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn emit_f2_direction_v4(
    cnf: &mut CnfBuilder,
    cache: &mut HashMap<(u8, usize, u64), i32>,
    rank: usize,
    true_lit: i32,
    m_axis: u8,
    m_vars: &[Vec<i32>],
    u: u64,
    s1_axis: u8,
    s1_vars: &[Vec<i32>],
    d1: usize,
    cols: &[u64],
    s2_axis: u8,
    s2_vars: &[Vec<i32>],
    d2: usize,
    rows: &[u64],
    rho: usize,
) -> Result<(), String> {
    let mut active = Vec::with_capacity(rank);
    for i in 0..rank {
        active.push(get_parity_cached(cnf, cache, true_lit, m_axis, m_vars, i, u)?);
    }
    let limit = (rank + 1).min(rho + 4);
    let counts = thresholds(cnf, &active, limit, true_lit)?;
    cnf.add(vec![counts[rho]]);
    let higher1 = if rho + 1 <= limit { counts[rho + 1] } else { -true_lit };
    let higher2 = if rho + 2 <= limit { counts[rho + 2] } else { -true_lit };
    let higher3 = if rho + 3 <= limit { counts[rho + 3] } else { -true_lit };
    let higher4 = if rho + 4 <= limit { counts[rho + 4] } else { -true_lit };

    let s1_checks = f2_min_weight_nullspace(cols, d1);
    let s2_checks = f2_min_weight_nullspace(rows, d2);
    let mut s1_rows: Vec<Vec<i32>> = Vec::new();
    if !s1_checks.is_empty() {
        s1_rows.reserve(rank);
        for i in 0..rank {
            let mut row = Vec::with_capacity(s1_checks.len());
            for &mask in &s1_checks {
                row.push(get_parity_cached(
                    cnf, cache, true_lit, s1_axis, s1_vars, i, mask,
                )?);
            }
            s1_rows.push(row);
        }
    }
    let mut s2_rows: Vec<Vec<i32>> = Vec::new();
    if !s2_checks.is_empty() {
        s2_rows.reserve(rank);
        for i in 0..rank {
            let mut row = Vec::with_capacity(s2_checks.len());
            for &mask in &s2_checks {
                row.push(get_parity_cached(
                    cnf, cache, true_lit, s2_axis, s2_vars, i, mask,
                )?);
            }
            s2_rows.push(row);
        }
    }

    for (i, &z) in active.iter().enumerate() {
        if !s1_rows.is_empty() {
            for &p in &s1_rows[i] {
                cnf.add(vec![higher1, -z, -p]);
            }
        }
        if !s2_rows.is_empty() {
            for &p in &s2_rows[i] {
                cnf.add(vec![higher1, -z, -p]);
            }
        }
    }

    if rho + 1 <= rank {
        let mut e1_nz = None;
        let mut e2_nz = None;
        if !s1_checks.is_empty() && !s2_checks.is_empty() {
            let e1 = cnf.try_new_var()?;
            let e2 = cnf.try_new_var()?;
            for (i, &z) in active.iter().enumerate() {
                for &p in &s1_rows[i] {
                    cnf.add(vec![-z, -p, e1]);
                }
                for &p in &s2_rows[i] {
                    cnf.add(vec![-z, -p, e2]);
                }
            }
            cnf.add(vec![higher2, -e1, -e2]);
            e1_nz = Some(e1);
            e2_nz = Some(e2);
        }

        let mut e1_le1 = None;
        let mut e2_le1 = None;
        if s1_checks.len() >= 2 {
            let le1 = cnf.try_new_var()?;
            add_f2_rank_le1(cnf, &active, &s1_rows, le1)?;
            cnf.add(vec![higher2, le1]);
            e1_le1 = Some(le1);
        }
        if s2_checks.len() >= 2 {
            let le1 = cnf.try_new_var()?;
            add_f2_rank_le1(cnf, &active, &s2_rows, le1)?;
            cnf.add(vec![higher2, le1]);
            e2_le1 = Some(le1);
        }

        if rho + 2 <= rank && !s1_checks.is_empty() && !s2_checks.is_empty() {
            let (e1, e2) = (e1_nz.unwrap(), e2_nz.unwrap());
            if let Some(le1) = e1_le1 {
                cnf.add(vec![higher3, -e1, -e2, le1]);
            }
            if let Some(le1) = e2_le1 {
                cnf.add(vec![higher3, -e1, -e2, le1]);
            }
        }

        if rho + 2 <= rank {
            if s1_checks.len() == 3 {
                let le2 = cnf.try_new_var()?;
                add_f2_rank_le2(cnf, cache, true_lit, &active, s1_axis, s1_vars, &s1_checks, le2)?;
                cnf.add(vec![higher3, le2]);
                if rho + 3 <= rank {
                    if let Some(e2) = e2_nz {
                        cnf.add(vec![higher4, -e2, le2]);
                    }
                }
            }
            if s2_checks.len() == 3 {
                let le2 = cnf.try_new_var()?;
                add_f2_rank_le2(cnf, cache, true_lit, &active, s2_axis, s2_vars, &s2_checks, le2)?;
                cnf.add(vec![higher3, le2]);
                if rho + 3 <= rank {
                    if let Some(e1) = e1_nz {
                        cnf.add(vec![higher4, -e1, le2]);
                    }
                }
            }
        }

        if rho + 3 <= rank {
            if let (Some(l1), Some(l2)) = (e1_le1, e2_le1) {
                cnf.add(vec![higher4, l1, l2]);
            }
        }
    }
    Ok(())
}

pub fn extra_clauses_f2_v4(enc: &EncodedInstance, tensor: &IntTensor) -> Result<CnfBuilder, String> {
    if enc.q != 2 {
        return Err("Symbolic contraction encoding requires F2".into());
    }
    let (a_vars, b_vars, c_vars) = f2_vars(enc)?;
    let tp = permute_tensor(tensor, enc.perm);
    let [da, db, dc] = tp.dims;
    let rank = enc.rank;
    if enc.dims_abc != [da, db, dc] {
        return Err("Tensor geometry and factor layout differ".into());
    }
    validate_f2_dims([da, db, dc])?;
    let mut cnf = CnfBuilder::with_start_vars(enc.cnf.n_vars);
    let true_lit = cnf.try_new_var()?;
    cnf.add(vec![true_lit]);
    let mut parity_cache = HashMap::new();

    for u in f2_directions(da) {
        let mut rows = vec![0u64; db];
        let mut cols = vec![0u64; dc];
        for (&(a, b, c), &value) in &tp.entries {
            if ((u >> a) & 1) != 0 && (value & 1) != 0 {
                rows[b] ^= 1u64 << c;
                cols[c] ^= 1u64 << b;
            }
        }
        let rho = f2_rref(&rows, dc).1.len();
        if rho == 0 {
            continue;
        }
        if rho > rank {
            cnf.add(vec![-true_lit]);
            break;
        }
        emit_f2_direction_v4(
            &mut cnf,
            &mut parity_cache,
            rank,
            true_lit,
            0,
            a_vars,
            u,
            1,
            b_vars,
            db,
            &cols,
            2,
            c_vars,
            dc,
            &rows,
            rho,
        )?;
    }
    Ok(cnf)
}

// ---------------------------------------------------------------------------
// F_3 Helpers, Shared Linear Cache, v1 and v2
// ---------------------------------------------------------------------------

fn f3_proj_normalize(vec: &[u8]) -> Vec<u8> {
    for &v in vec {
        let vm = v % 3;
        if vm != 0 {
            if vm == 1 {
                return vec.iter().map(|&x| x % 3).collect();
            }
            return vec.iter().map(|&x| (2 * (x % 3)) % 3).collect();
        }
    }
    panic!("Cannot projectively normalize zero vector");
}

fn f3_directions(dimension: usize) -> Vec<Vec<u8>> {
    if dimension <= 4 {
        let mut out = Vec::new();
        fn prod(len: usize, cur: &mut Vec<u8>, out: &mut Vec<Vec<u8>>) {
            if len == 0 {
                out.push(cur.clone());
                return;
            }
            for h in 0u8..3 {
                cur.push(h);
                prod(len - 1, cur, out);
                cur.pop();
            }
        }
        for first in 0..dimension {
            let mut prefix = vec![0u8; first];
            prefix.push(1);
            let tail_len = dimension - first - 1;
            if tail_len == 0 {
                out.push(prefix);
            } else {
                let mut cur = prefix;
                prod(tail_len, &mut cur, &mut out);
            }
        }
        return out;
    }
    let mut out = Vec::with_capacity(MAX_DIRECTIONS);
    for i in 0..dimension {
        if out.len() == MAX_DIRECTIONS {
            return out;
        }
        let mut v = vec![0u8; dimension];
        v[i] = 1;
        out.push(v);
    }
    for i in 0..dimension {
        for j in (i + 1)..dimension {
            for s in [1u8, 2u8] {
                if out.len() == MAX_DIRECTIONS {
                    return out;
                }
                let mut v = vec![0u8; dimension];
                v[i] = 1;
                v[j] = s;
                out.push(v);
            }
        }
    }
    out
}

fn f3_rref(rows: &[Vec<u8>], width: usize) -> (Vec<Vec<u8>>, Vec<usize>) {
    let mut mat: Vec<Vec<u8>> = rows
        .iter()
        .map(|r| r.iter().map(|&x| x % 3).collect())
        .collect();
    let mut pivots = Vec::new();
    for j in 0..width {
        let k = pivots.len();
        let Some(piv) = (k..mat.len()).find(|&i| mat[i][j] != 0) else {
            continue;
        };
        mat.swap(k, piv);
        if mat[k][j] == 2 {
            for x in &mut mat[k] {
                *x = (2 * *x) % 3;
            }
        }
        for i in 0..mat.len() {
            if i != k && mat[i][j] != 0 {
                let f = mat[i][j];
                for c in 0..width {
                    let sub = (f * mat[k][c]) % 3;
                    mat[i][c] = (mat[i][c] + 3 - sub) % 3;
                }
            }
        }
        pivots.push(j);
    }
    mat.truncate(pivots.len());
    (mat, pivots)
}

fn f3_nullspace(rows: &[Vec<u8>], width: usize) -> Vec<Vec<u8>> {
    let (reduced, pivots) = f3_rref(rows, width);
    let piv_set: HashSet<usize> = pivots.iter().copied().collect();
    let mut basis = Vec::new();
    for j in 0..width {
        if piv_set.contains(&j) {
            continue;
        }
        let mut vec = vec![0u8; width];
        vec[j] = 1;
        for (row, &p) in reduced.iter().zip(&pivots) {
            if row[j] != 0 {
                vec[p] = (3 - row[j]) % 3;
            }
        }
        basis.push(f3_proj_normalize(&vec));
    }
    basis
}

struct F3LinearCache {
    val_cache: HashMap<(u8, usize, Vec<u8>), (i32, i32)>,
    nz_cache: HashMap<(u8, usize, Vec<u8>), i32>,
}

impl F3LinearCache {
    fn new() -> Self {
        Self {
            val_cache: HashMap::new(),
            nz_cache: HashMap::new(),
        }
    }

    fn split(proj_vec: &[u8]) -> (Option<usize>, Option<(Vec<u8>, Vec<u8>, u8)>) {
        let terms: Vec<(usize, u8)> = proj_vec
            .iter()
            .enumerate()
            .filter_map(|(j, &c)| (c != 0).then_some((j, c)))
            .collect();
        assert!(!terms.is_empty(), "Zero vector passed to F3LinearCache");
        if terms.len() == 1 {
            return (Some(terms[0].0), None);
        }
        let mid = terms.len() / 2;
        let d = proj_vec.len();
        let mut left = vec![0u8; d];
        for &(j, c) in &terms[..mid] {
            left[j] = c;
        }
        let sign = terms[mid].1;
        let mut right = vec![0u8; d];
        for &(j, c) in &terms[mid..] {
            right[j] = if sign == 1 { c } else { (2 * c) % 3 };
        }
        (None, Some((left, right, sign)))
    }

    fn get_value(
        &mut self,
        cnf: &mut CnfBuilder,
        axis: u8,
        factors: &[Vec<(i32, i32)>],
        col: usize,
        proj_vec: &[u8],
    ) -> Result<(i32, i32), String> {
        let key = (axis, col, proj_vec.to_vec());
        if let Some(&cached) = self.val_cache.get(&key) {
            return Ok(cached);
        }
        let res = match Self::split(proj_vec) {
            (Some(single_j), None) => factors[single_j][col],
            (None, Some((left, right, sign))) => {
                let x = self.get_value(cnf, axis, factors, col, &left)?;
                let y = self.get_value(cnf, axis, factors, col, &right)?;
                let s_nz = cnf.try_new_var()?;
                let s_neg = cnf.try_new_var()?;
                let gates = f3_gate_tables();
                let tbl = if sign == 1 { &gates.add2 } else { &gates.sub2 };
                cnf.add_table(&[x.0, x.1, y.0, y.1, s_nz, s_neg], tbl);
                (s_nz, s_neg)
            }
            _ => unreachable!(),
        };
        self.val_cache.insert(key, res);
        Ok(res)
    }

    fn get_nz(
        &mut self,
        cnf: &mut CnfBuilder,
        axis: u8,
        factors: &[Vec<(i32, i32)>],
        col: usize,
        proj_vec: &[u8],
    ) -> Result<i32, String> {
        let key = (axis, col, proj_vec.to_vec());
        if let Some(&cached) = self.nz_cache.get(&key) {
            return Ok(cached);
        }
        let res = match Self::split(proj_vec) {
            (Some(single_j), None) => factors[single_j][col].0,
            (None, Some((left, right, sign))) => {
                let x = self.get_value(cnf, axis, factors, col, &left)?;
                let y = self.get_value(cnf, axis, factors, col, &right)?;
                let z = cnf.try_new_var()?;
                let gates = f3_gate_tables();
                let tbl = if sign == 1 {
                    &gates.nz2_add
                } else {
                    &gates.nz2_sub
                };
                cnf.add_table(&[x.0, x.1, y.0, y.1, z], tbl);
                z
            }
            _ => unreachable!(),
        };
        self.nz_cache.insert(key, res);
        Ok(res)
    }
}

pub fn extra_clauses_f3_v1(enc: &EncodedInstance, tensor: &IntTensor) -> Result<CnfBuilder, String> {
    if enc.q != 3 {
        return Err("F3 contraction encoding requires F3".into());
    }
    let (a_vars, b_vars, c_vars) = f3_vars(enc)?;
    let tp = permute_tensor(tensor, enc.perm);
    let [da, db, dc] = tp.dims;
    let rank = enc.rank;
    if enc.dims_abc != [da, db, dc] {
        return Err("Tensor geometry and factor layout differ".into());
    }
    let mut cnf = CnfBuilder::with_start_vars(enc.cnf.n_vars);
    let true_lit = cnf.try_new_var()?;
    cnf.add(vec![true_lit]);
    let mut cache = F3LinearCache::new();

    for u in f3_directions(da) {
        let mut rows = vec![vec![0u8; dc]; db];
        let mut cols = vec![vec![0u8; db]; dc];
        for (&(a, b, c), &value) in &tp.entries {
            let ua = u[a];
            if ua != 0 {
                let contrib = ((ua as i64 * value).rem_euclid(3)) as u8;
                if contrib != 0 {
                    rows[b][c] = (rows[b][c] + contrib) % 3;
                    cols[c][b] = (cols[c][b] + contrib) % 3;
                }
            }
        }
        let rho = f3_rref(&rows, dc).1.len();
        if rho == 0 {
            continue;
        }
        if rho > rank {
            cnf.add(vec![-true_lit]);
            break;
        }
        let mut active = Vec::with_capacity(rank);
        for i in 0..rank {
            active.push(cache.get_nz(&mut cnf, 0, a_vars, i, &u)?);
        }
        let limit = (rank + 1).min(rho + 2);
        let counts = thresholds(&mut cnf, &active, limit, true_lit)?;
        cnf.add(vec![counts[rho]]);
        let higher1 = if rho + 1 <= limit { counts[rho + 1] } else { -true_lit };
        let higher2 = if rho + 2 <= limit { counts[rho + 2] } else { -true_lit };
        let ns_b = f3_nullspace(&cols, db);
        let ns_c = f3_nullspace(&rows, dc);
        let q_b = ns_b.len();
        let q_c = ns_c.len();

        let mut b_terms = Vec::with_capacity(rank * q_b);
        for (i, &z) in active.iter().enumerate() {
            for vec in &ns_b {
                let p = cache.get_nz(&mut cnf, 1, b_vars, i, vec)?;
                b_terms.push((z, p));
            }
        }
        let mut c_terms = Vec::with_capacity(rank * q_c);
        for (i, &z) in active.iter().enumerate() {
            for vec in &ns_c {
                let p = cache.get_nz(&mut cnf, 2, c_vars, i, vec)?;
                c_terms.push((z, p));
            }
        }
        for &(z, p) in &b_terms {
            cnf.add(vec![higher1, -z, -p]);
        }
        for &(z, p) in &c_terms {
            cnf.add(vec![higher1, -z, -p]);
        }

        if rho + 1 <= rank {
            if q_b > 0 && q_c > 0 {
                let eb_nz = cnf.try_new_var()?;
                let ec_nz = cnf.try_new_var()?;
                for &(z, p) in &b_terms {
                    cnf.add(vec![-z, -p, eb_nz]);
                }
                for &(z, p) in &c_terms {
                    cnf.add(vec![-z, -p, ec_nz]);
                }
                cnf.add(vec![higher2, -eb_nz, -ec_nz]);
            } else if q_b == 0 && q_c == 2 {
                let (w0, w1) = (&ns_c[0], &ns_c[1]);
                let sum: Vec<u8> = w0.iter().zip(w1).map(|(&x, &y)| (x + y) % 3).collect();
                let dif: Vec<u8> = w0.iter().zip(w1).map(|(&x, &y)| (x + 3 - y) % 3).collect();
                let lines = [
                    w0.clone(),
                    w1.clone(),
                    f3_proj_normalize(&sum),
                    f3_proj_normalize(&dif),
                ];
                let mut line_ok = Vec::with_capacity(4);
                for _ in 0..4 {
                    line_ok.push(cnf.try_new_var()?);
                }
                for (j, vec) in lines.iter().enumerate() {
                    let ok = line_ok[j];
                    for (i, &z) in active.iter().enumerate() {
                        let p = cache.get_nz(&mut cnf, 2, c_vars, i, vec)?;
                        cnf.add(vec![-ok, -z, -p]);
                    }
                }
                let mut cl = vec![higher2];
                cl.extend(line_ok);
                cnf.add(cl);
            } else if q_c == 0 && q_b == 2 {
                let (w0, w1) = (&ns_b[0], &ns_b[1]);
                let sum: Vec<u8> = w0.iter().zip(w1).map(|(&x, &y)| (x + y) % 3).collect();
                let dif: Vec<u8> = w0.iter().zip(w1).map(|(&x, &y)| (x + 3 - y) % 3).collect();
                let lines = [
                    w0.clone(),
                    w1.clone(),
                    f3_proj_normalize(&sum),
                    f3_proj_normalize(&dif),
                ];
                let mut line_ok = Vec::with_capacity(4);
                for _ in 0..4 {
                    line_ok.push(cnf.try_new_var()?);
                }
                for (j, vec) in lines.iter().enumerate() {
                    let ok = line_ok[j];
                    for (i, &z) in active.iter().enumerate() {
                        let p = cache.get_nz(&mut cnf, 1, b_vars, i, vec)?;
                        cnf.add(vec![-ok, -z, -p]);
                    }
                }
                let mut cl = vec![higher2];
                cl.extend(line_ok);
                cnf.add(cl);
            }
        }
    }
    Ok(cnf)
}

#[allow(clippy::too_many_arguments)]
fn add_f3_rank_le1(
    cnf: &mut CnfBuilder,
    cache: &mut F3LinearCache,
    active: &[i32],
    val_rows: Option<&[Vec<(i32, i32)>]>,
    le1_lit: i32,
    axis: u8,
    side_vars: &[Vec<(i32, i32)>],
    ns_vecs: &[Vec<u8>],
) -> Result<(), String> {
    let q = ns_vecs.len();
    assert!(q >= 2);
    if q == 2 {
        let mut line_ok = Vec::with_capacity(4);
        for _ in 0..4 {
            line_ok.push(cnf.try_new_var()?);
        }
        let (w0, w1) = (&ns_vecs[0], &ns_vecs[1]);
        let sum: Vec<u8> = w0.iter().zip(w1).map(|(&x, &y)| (x + y) % 3).collect();
        let dif: Vec<u8> = w0.iter().zip(w1).map(|(&x, &y)| (x + 3 - y) % 3).collect();
        let lines = [
            w0.clone(),
            w1.clone(),
            f3_proj_normalize(&sum),
            f3_proj_normalize(&dif),
        ];
        for (j, vec) in lines.iter().enumerate() {
            let ok = line_ok[j];
            for (i, &z) in active.iter().enumerate() {
                let p = cache.get_nz(cnf, axis, side_vars, i, vec)?;
                cnf.add(vec![-ok, -z, -p]);
            }
        }
        let mut cl = vec![-le1_lit];
        cl.extend(line_ok);
        cnf.add(cl);
        return Ok(());
    }

    let val_rows = val_rows.expect("val_rows required for q >= 3");
    let mul_gate = &f3_gate_tables().mul_eq;
    let mut v = Vec::with_capacity(q);
    for _ in 0..q {
        let vnz = cnf.try_new_var()?;
        let vneg = cnf.try_new_var()?;
        cnf.add(vec![vnz, -vneg]);
        v.push((vnz, vneg));
    }
    for (m, &z_m) in active.iter().enumerate() {
        let fnz = cnf.try_new_var()?;
        let fneg = cnf.try_new_var()?;
        cnf.add(vec![fnz, -fneg]);
        let row = &val_rows[m];
        for j in 0..q {
            let (vnz, vneg) = v[j];
            let (pnz, pneg) = row[j];
            let lits = [fnz, fneg, vnz, vneg, pnz, pneg];
            for clause in mul_gate {
                let mut cl = Vec::with_capacity(clause.len() + 2);
                cl.push(-le1_lit);
                cl.push(-z_m);
                for &lit in clause {
                    cl.push(if lit > 0 {
                        lits[(lit - 1) as usize]
                    } else {
                        -lits[(-lit - 1) as usize]
                    });
                }
                cnf.add(cl);
            }
        }
    }
    Ok(())
}

pub fn extra_clauses_f3_v2(enc: &EncodedInstance, tensor: &IntTensor) -> Result<CnfBuilder, String> {
    if enc.q != 3 {
        return Err("F3 contraction encoding requires F3".into());
    }
    let (a_vars, b_vars, c_vars) = f3_vars(enc)?;
    let tp = permute_tensor(tensor, enc.perm);
    let [da, db, dc] = tp.dims;
    let rank = enc.rank;
    if enc.dims_abc != [da, db, dc] {
        return Err("Tensor geometry and factor layout differ".into());
    }
    let mut cnf = CnfBuilder::with_start_vars(enc.cnf.n_vars);
    let true_lit = cnf.try_new_var()?;
    cnf.add(vec![true_lit]);
    let mut cache = F3LinearCache::new();

    for u in f3_directions(da) {
        let mut rows = vec![vec![0u8; dc]; db];
        let mut cols = vec![vec![0u8; db]; dc];
        for (&(a, b, c), &value) in &tp.entries {
            let ua = u[a];
            if ua != 0 {
                let contrib = ((ua as i64 * value).rem_euclid(3)) as u8;
                if contrib != 0 {
                    rows[b][c] = (rows[b][c] + contrib) % 3;
                    cols[c][b] = (cols[c][b] + contrib) % 3;
                }
            }
        }
        let rho = f3_rref(&rows, dc).1.len();
        if rho == 0 {
            continue;
        }
        if rho > rank {
            cnf.add(vec![-true_lit]);
            break;
        }
        let mut active = Vec::with_capacity(rank);
        for i in 0..rank {
            active.push(cache.get_nz(&mut cnf, 0, a_vars, i, &u)?);
        }
        let limit = (rank + 1).min(rho + 4);
        let counts = thresholds(&mut cnf, &active, limit, true_lit)?;
        cnf.add(vec![counts[rho]]);
        let higher1 = if rho + 1 <= limit { counts[rho + 1] } else { -true_lit };
        let higher2 = if rho + 2 <= limit { counts[rho + 2] } else { -true_lit };
        let higher3 = if rho + 3 <= limit { counts[rho + 3] } else { -true_lit };
        let higher4 = if rho + 4 <= limit { counts[rho + 4] } else { -true_lit };

        let ns1 = f3_nullspace(&cols, db);
        let ns2 = f3_nullspace(&rows, dc);
        let q1 = ns1.len();
        let q2 = ns2.len();

        let (s1_vals, s1_terms) = if q1 >= 3 {
            let mut vals = Vec::with_capacity(rank);
            for i in 0..rank {
                let mut row = Vec::with_capacity(q1);
                for vec in &ns1 {
                    row.push(cache.get_value(&mut cnf, 1, b_vars, i, vec)?);
                }
                vals.push(row);
            }
            let mut terms = Vec::with_capacity(rank * q1);
            for i in 0..rank {
                for j in 0..q1 {
                    terms.push((active[i], vals[i][j].0));
                }
            }
            (Some(vals), terms)
        } else {
            let mut terms = Vec::with_capacity(rank * q1);
            for (i, &z) in active.iter().enumerate() {
                for vec in &ns1 {
                    terms.push((z, cache.get_nz(&mut cnf, 1, b_vars, i, vec)?));
                }
            }
            (None, terms)
        };

        let (s2_vals, s2_terms) = if q2 >= 3 {
            let mut vals = Vec::with_capacity(rank);
            for i in 0..rank {
                let mut row = Vec::with_capacity(q2);
                for vec in &ns2 {
                    row.push(cache.get_value(&mut cnf, 2, c_vars, i, vec)?);
                }
                vals.push(row);
            }
            let mut terms = Vec::with_capacity(rank * q2);
            for i in 0..rank {
                for j in 0..q2 {
                    terms.push((active[i], vals[i][j].0));
                }
            }
            (Some(vals), terms)
        } else {
            let mut terms = Vec::with_capacity(rank * q2);
            for (i, &z) in active.iter().enumerate() {
                for vec in &ns2 {
                    terms.push((z, cache.get_nz(&mut cnf, 2, c_vars, i, vec)?));
                }
            }
            (None, terms)
        };

        for &(z, p) in &s1_terms {
            cnf.add(vec![higher1, -z, -p]);
        }
        for &(z, p) in &s2_terms {
            cnf.add(vec![higher1, -z, -p]);
        }

        if rho + 1 <= rank {
            let mut e1_nz = None;
            let mut e2_nz = None;
            if q1 > 0 && q2 > 0 {
                let e1 = cnf.try_new_var()?;
                let e2 = cnf.try_new_var()?;
                for &(z, p) in &s1_terms {
                    cnf.add(vec![-z, -p, e1]);
                }
                for &(z, p) in &s2_terms {
                    cnf.add(vec![-z, -p, e2]);
                }
                cnf.add(vec![higher2, -e1, -e2]);
                e1_nz = Some(e1);
                e2_nz = Some(e2);
            }

            let mut e1_le1 = None;
            let mut e2_le1 = None;
            if q1 >= 2 {
                let le1 = cnf.try_new_var()?;
                add_f3_rank_le1(
                    &mut cnf,
                    &mut cache,
                    &active,
                    s1_vals.as_deref(),
                    le1,
                    1,
                    b_vars,
                    &ns1,
                )?;
                cnf.add(vec![higher2, le1]);
                e1_le1 = Some(le1);
            }
            if q2 >= 2 {
                let le1 = cnf.try_new_var()?;
                add_f3_rank_le1(
                    &mut cnf,
                    &mut cache,
                    &active,
                    s2_vals.as_deref(),
                    le1,
                    2,
                    c_vars,
                    &ns2,
                )?;
                cnf.add(vec![higher2, le1]);
                e2_le1 = Some(le1);
            }

            if rho + 2 <= rank && q1 > 0 && q2 > 0 {
                let (e1, e2) = (e1_nz.unwrap(), e2_nz.unwrap());
                if let Some(le1) = e1_le1 {
                    cnf.add(vec![higher3, -e1, -e2, le1]);
                }
                if let Some(le1) = e2_le1 {
                    cnf.add(vec![higher3, -e1, -e2, le1]);
                }
            }

            if rho + 3 <= rank {
                if let (Some(l1), Some(l2)) = (e1_le1, e2_le1) {
                    cnf.add(vec![higher4, l1, l2]);
                }
            }
        }
    }
    Ok(cnf)
}

/// Dispatch any versioned symbolic contraction encoding purely in Rust.
pub fn build_contraction_clauses(
    encoding: &str,
    enc: &EncodedInstance,
    tensor: &IntTensor,
    branch: &BranchSpec,
    assume_minimal: bool,
) -> Result<(usize, Vec<Vec<i32>>), String> {
    let extra = match encoding {
        "f2-contraction-tight-v1" => extra_clauses_f2_v1(enc, tensor)?,
        "f2-contraction-auto-v1" => extra_clauses_f2_auto(enc, tensor, branch, assume_minimal)?,
        "f2-contraction-tight-v2" => extra_clauses_f2_v2(enc, tensor)?,
        "f2-contraction-tight-v3" => extra_clauses_f2_v3(enc, tensor)?,
        "f2-contraction-tight-v4" => extra_clauses_f2_v4(enc, tensor)?,
        "f3-contraction-tight-v1" => extra_clauses_f3_v1(enc, tensor)?,
        "f3-contraction-tight-v2" => extra_clauses_f3_v2(enc, tensor)?,
        other => return Err(format!("Unsupported contraction encoding '{other}'")),
    };
    Ok((extra.n_vars, extra.clauses))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::encoder::{build_encoded_branch, FactorVars};
    use crate::tensor::build_target_context_fresh;
    use nodus::{Lit, SolveBudget, SolveStatus, Solver, SolverConfig};

    fn solve_clauses(n_vars: usize, base: &[Vec<i32>], extra: &[Vec<i32>], assumptions: &[i32]) -> SolveStatus {
        let mut s = Solver::new(n_vars, SolverConfig::default());
        for cl in base.iter().chain(extra.iter()) {
            let lits: Vec<Lit> = cl
                .iter()
                .map(|&x| {
                    let v = x.unsigned_abs() - 1;
                    if x > 0 { Lit::pos(v) } else { Lit::neg(v) }
                })
                .collect();
            s.add_clause(&lits);
        }
        for &a in assumptions {
            let v = a.unsigned_abs() - 1;
            let lit = if a > 0 { Lit::pos(v) } else { Lit::neg(v) };
            s.add_clause(&[lit]);
        }
        s.solve(SolveBudget::default())
    }

    /// Build exact SAT assignment for the canonical 1 ⊗ I_k witness on rect1x1xk_f2_rk_m0.
    /// Term 0 uses (1, e_0, e_0); tail terms 1..k use (1, e_{k-1}, e_{k-1}) .. (1, e_1, e_1)
    /// so tail columns are weakly lex-increasing as required by encode_f2_rank (MSB at row 0).
    fn identity_witness_units(enc: &EncodedInstance, k: usize) -> Vec<i32> {
        let FactorVars::F2 { a, b, c } = &enc.vars else {
            panic!("Expected F2 vars");
        };
        // Wait: tail columns 1..k must satisfy col[m] <=_lex col[m+1] on (a, b) with MSB at index 0.
        // Vector e_{k-1} has bit 1 at LSB (row k-1), e_{k-2} at row k-2, ..., e_1 at row 1.
        // So e_{k-1} < e_{k-2} < ... < e_1 in MSB-first lex order!
        let mut units = Vec::with_capacity(k + 2 * k * k);
        for col in 0..k {
            units.push(a[0][col]); // A[0][col] = 1
            let basis_idx = if col == 0 { 0 } else { k - col };
            for row in 0..k {
                let b_var = b[row][col];
                let c_var = c[row][col];
                if row == basis_idx {
                    units.push(b_var);
                    units.push(c_var);
                } else {
                    units.push(-b_var);
                    units.push(-c_var);
                }
            }
        }
        units
    }

    /// Regression test for Audit C2 (u64 shift aliasing for width >= 64):
    /// - Width 63 (`rect1x1x63_f2_r63_m0`): all F2 contraction modes succeed and preserve SAT
    ///   for the `1 ⊗ I_63` witness.
    /// - Width 64 (`rect1x1x64_f2_r64_m0`) and Width 65 (`rect1x1x65_f2_r65_m0`, Astra's exact
    ///   counterexample `1 ⊗ I_65`): ALL F2 contraction modes (`v1`, `v2`, `v3`, `v4`, `auto`)
    ///   return an explicit unsupported-width error instead of emitting aliased clauses, and
    ///   the base formula for `rect1x1x65_f2_r65_m0` is SAT (NOT falsely refuted).
    #[test]
    fn c2_f2_contraction_width_boundary_63_64_65() {
        let modes = [
            "f2-contraction-tight-v1",
            "f2-contraction-tight-v2",
            "f2-contraction-tight-v3",
            "f2-contraction-tight-v4",
            "f2-contraction-auto-v1",
        ];

        // 1. Width 63: accepted across all F2 modes and preserves the 1 ⊗ I_63 witness
        let ctx63 = build_target_context_fresh("rect1x1x63_f2_r63_m0").unwrap();
        assert_eq!(ctx63.tc.dims, [1, 63, 63]);
        let enc63 = build_encoded_branch(&ctx63, 0, false).unwrap();
        let witness63 = identity_witness_units(&enc63, 63);
        for mode in modes {
            let (nv, extra) = build_contraction_clauses(
                mode,
                &enc63,
                &ctx63.tc,
                &ctx63.branch_specs[0],
                false,
            )
            .unwrap_or_else(|e| panic!("Width 63 must succeed for {mode}: {e}"));
            assert_eq!(
                solve_clauses(nv, &enc63.cnf.clauses, &extra, &witness63),
                SolveStatus::Sat,
                "Width 63 with {mode} must remain SAT under 1 ⊗ I_63 witness"
            );
        }

        // 2. Width 64 and Width 65 (Astra's exact rect1x1x65_f2_r65_m0): MUST return Err on all F2 modes
        for (tid, k) in [("rect1x1x64_f2_r64_m0", 64usize), ("rect1x1x65_f2_r65_m0", 65usize)] {
            let ctx = build_target_context_fresh(tid).unwrap();
            assert_eq!(ctx.tc.dims, [1, k, k]);
            let enc = build_encoded_branch(&ctx, 0, false).unwrap();
            for mode in modes {
                let err = build_contraction_clauses(
                    mode,
                    &enc,
                    &ctx.tc,
                    &ctx.branch_specs[0],
                    false,
                )
                .expect_err(&format!("{tid} (width {k}) MUST be rejected by {mode}"));
                assert!(
                    err.contains("Unsupported F2 contraction dimensions"),
                    "Unexpected error for {tid}/{mode}: {err}"
                );
            }
            // Confirm Astra's 1 ⊗ I_65 witness satisfies the base CNF (NOT falsely refuted)
            let witness = identity_witness_units(&enc, k);
            assert_eq!(
                solve_clauses(enc.cnf.n_vars, &enc.cnf.clauses, &[], &witness),
                SolveStatus::Sat,
                "{tid} base CNF MUST be SAT under 1 ⊗ I_{k} witness"
            );
        }
    }

    #[test]
    fn h6_contraction_var_id_overflow_returns_err() {
        let ctx2 = build_target_context_fresh("rect1x1x2_f2_r2_m0").unwrap();
        let mut enc2 = build_encoded_branch(&ctx2, 0, false).unwrap();
        enc2.cnf.n_vars = i32::MAX as usize;
        for mode in [
            "f2-contraction-tight-v1",
            "f2-contraction-tight-v2",
            "f2-contraction-tight-v3",
            "f2-contraction-tight-v4",
            "f2-contraction-auto-v1",
        ] {
            let err = build_contraction_clauses(
                mode,
                &enc2,
                &ctx2.tc,
                &ctx2.branch_specs[0],
                false,
            )
            .expect_err(&format!("{mode} MUST return Err at i32::MAX"));
            assert!(err.contains("i32::MAX"), "{mode}: {err}");
        }

        let ctx3 = build_target_context_fresh("rect1x1x2_f3_r2_m0").unwrap();
        let mut enc3 = build_encoded_branch(&ctx3, 0, false).unwrap();
        enc3.cnf.n_vars = i32::MAX as usize;
        for mode in ["f3-contraction-tight-v1", "f3-contraction-tight-v2"] {
            let err = build_contraction_clauses(
                mode,
                &enc3,
                &ctx3.tc,
                &ctx3.branch_specs[0],
                false,
            )
            .expect_err(&format!("{mode} MUST return Err at i32::MAX"));
            assert!(err.contains("i32::MAX"), "{mode}: {err}");
        }
    }
}
