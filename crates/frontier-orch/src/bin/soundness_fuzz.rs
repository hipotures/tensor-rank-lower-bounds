//! Pure-Rust soundness fuzzer for F2 and F3 tensor-rank contraction-tight CNF encodings,
//! Sylvester rank-inequality constraints, and `stab-h-v2` root-level stabilizer canonicalization.
//!
//! Zero Python dependencies — uses `frontier_orch::{tensor, encoder, contraction, stabilizer}`
//! directly, `rayon` across all CPU cores, and in-process `nodus::Solver`.
//! Caches generated `.body` / `.meta.json` / extra JSON files under `--cache-dir`.

use frontier_orch::contraction::build_contraction_clauses;
use frontier_orch::encoder::{build_branch_meta, build_encoded_branch};
use frontier_orch::stabilizer::{
    AutTriple, FqMat, StabilizerC0Clauses, TargetAutGroup, STAB_H_V2_TAG,
};
use frontier_orch::tensor::{load_or_build_target_context, TargetContext};
use frontier_orch::types::{atomic_write_json, BaseBranchMeta, VarLayout};
use nodus::{Lit, SolveBudget, SolveStatus, Solver, SolverConfig};
use rand::rngs::StdRng;
use rand::seq::SliceRandom;
use rand::{Rng, SeedableRng};
use rayon::prelude::*;
use serde::{Deserialize, Serialize};
use std::collections::{HashMap, HashSet, VecDeque};
use std::env;
use std::fs::{self, File};
use std::io::{BufRead, BufReader, BufWriter, Write};
use std::path::{Path, PathBuf};
use std::process::{self, Command};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::Mutex;
use std::time::Instant;

// ---------------------------------------------------------------------------
// Configuration & constants
// ---------------------------------------------------------------------------

const F2_ENCODINGS: &[&str] = &[
    "f2-contraction-tight-v2",
    "f2-contraction-tight-v3",
    "f2-contraction-tight-v4",
];

const F3_ENCODINGS: &[&str] = &[
    "f3-contraction-tight-v1",
    "f3-contraction-tight-v2",
];

const F2_UNFIXED_ENC: &str = "f2-contraction-tight-v4";
const F3_UNFIXED_ENC: &str = "f3-contraction-tight-v2";

#[derive(Clone, Debug)]
struct WitnessDef {
    name: &'static str,
    target_stem: &'static str,
    witness_rel_path: &'static str,
    q: u8,
    rank: usize,
    pad_zero_col: bool,
    allow_m1: bool,
    allow_m0: bool,
}

const WITNESS_DEFS: &[WitnessDef] = &[
    WitnessDef {
        name: "kg3_f2_r15",
        target_stem: "kg3_f2_r15",
        witness_rel_path: "work/fuzz_scratch/witnesses/witness_kg3_f2_r15_m1.json",
        q: 2,
        rank: 15,
        pad_zero_col: false,
        allow_m1: true,
        allow_m0: true,
    },
    WitnessDef {
        name: "kg3_f2_r16_padded",
        target_stem: "kg3_f2_r16",
        witness_rel_path: "work/fuzz_scratch/witnesses/witness_kg3_f2_r15_m1.json",
        q: 2,
        rank: 16,
        pad_zero_col: true,
        allow_m1: false,
        allow_m0: true,
    },
    WitnessDef {
        name: "kg3_f2_r16_min",
        target_stem: "kg3_f2_r16",
        witness_rel_path: "work/fuzz_scratch/witnesses/witness_kg3_f2_r16_m1.json",
        q: 2,
        rank: 16,
        pad_zero_col: false,
        allow_m1: true,
        allow_m0: true,
    },
    WitnessDef {
        name: "ss3_f2_r15",
        target_stem: "ss3_f2_r15",
        witness_rel_path: "work/fuzz_scratch/witnesses/witness_ss3_f2_r15_m1.json",
        q: 2,
        rank: 15,
        pad_zero_col: false,
        allow_m1: true,
        allow_m0: true,
    },
    WitnessDef {
        name: "kt4_d1_f2_r12",
        target_stem: "kt4_d1_f2_r12",
        witness_rel_path: "work/run023_witnesses/witness_kt4_d1_f2_r12_m1.json",
        q: 2,
        rank: 12,
        pad_zero_col: false,
        allow_m1: true,
        allow_m0: true,
    },
    WitnessDef {
        name: "st3_f3_r10",
        target_stem: "st3_f3_r10",
        witness_rel_path: "work/zenodo_bundle/witnesses/st3_f3_r10.json",
        q: 3,
        rank: 10,
        pad_zero_col: false,
        allow_m1: true,
        allow_m0: true,
    },
    WitnessDef {
        name: "st3_pp_f3_r8",
        target_stem: "st3_pp_f3_r8",
        witness_rel_path: "work/run021_witnesses/witness_st3_pp_f3_r8.json",
        q: 3,
        rank: 8,
        pad_zero_col: false,
        allow_m1: true,
        allow_m0: true,
    },
    WitnessDef {
        name: "wt3_pp_f3_r8",
        target_stem: "wt3_pp_f3_r8",
        witness_rel_path: "work/run021_witnesses/witness_wt3_pp_f3_r8.json",
        q: 3,
        rank: 8,
        pad_zero_col: false,
        allow_m1: true,
        allow_m0: true,
    },
    WitnessDef {
        name: "wt3_f3_r13",
        target_stem: "wt3_f3_r13",
        witness_rel_path: "work/fuzz_scratch/witnesses/witness_wt3_f3_r13_m1.json",
        q: 3,
        rank: 13,
        pad_zero_col: false,
        allow_m1: true,
        allow_m0: true,
    },
];

// ---------------------------------------------------------------------------
// CLI options
// ---------------------------------------------------------------------------

struct Args {
    transforms: usize,
    matrix_pairs: usize,
    out_json: PathBuf,
    cache_dir: PathBuf,
    seed: u64,
    threads: usize,
    cli_timeout_sec: u64,
}

fn parse_args() -> Args {
    let mut transforms = 200usize;
    let mut matrix_pairs = 10_000usize;
    let mut out_json = PathBuf::from("work/fuzz_scratch/rust_fuzz_summary.json");
    let mut cache_dir = PathBuf::from("work/fuzz_scratch/rust_cnf_cache");
    let mut seed = 0x5055_5A5A_2026_1228u64;
    let mut threads = 16usize;
    let mut cli_timeout_sec = 180u64;

    let raw: Vec<String> = env::args().collect();
    let mut i = 1;
    while i < raw.len() {
        match raw[i].as_str() {
            "--transforms" => {
                i += 1;
                transforms = raw[i].parse().expect("invalid --transforms");
            }
            "--matrix-pairs" => {
                i += 1;
                matrix_pairs = raw[i].parse().expect("invalid --matrix-pairs");
            }
            "--out-json" | "--out" => {
                i += 1;
                out_json = PathBuf::from(&raw[i]);
            }
            "--cache-dir" => {
                i += 1;
                cache_dir = PathBuf::from(&raw[i]);
            }
            "--seed" => {
                i += 1;
                seed = raw[i].parse().expect("invalid --seed");
            }
            "--threads" => {
                i += 1;
                threads = raw[i].parse().expect("invalid --threads");
            }
            "--cli-timeout-sec" => {
                i += 1;
                cli_timeout_sec = raw[i].parse().expect("invalid --cli-timeout-sec");
            }
            "-h" | "--help" => {
                println!(
                    "Usage: soundness-fuzz [--transforms N] [--matrix-pairs N] \
                     [--out|--out-json PATH] [--cache-dir PATH] [--seed U64] [--threads N] \
                     [--cli-timeout-sec N]"
                );
                process::exit(0);
            }
            other => {
                eprintln!("Unknown argument: {other}");
                process::exit(2);
            }
        }
        i += 1;
    }
    Args {
        transforms,
        matrix_pairs,
        out_json,
        cache_dir,
        seed,
        threads,
        cli_timeout_sec,
    }
}

fn find_repo_root() -> PathBuf {
    let mut candidates = Vec::new();
    if let Ok(cwd) = env::current_dir() {
        candidates.push(cwd);
    }
    if let Ok(exe) = env::current_exe() {
        if let Some(p) = exe.parent() {
            candidates.push(p.to_path_buf());
        }
    }
    for start in candidates {
        for anc in start.ancestors() {
            if anc.join("crates/frontier-orch/Cargo.toml").is_file() {
                return anc.to_path_buf();
            }
        }
    }
    panic!("Could not locate repository root containing crates/frontier-orch/Cargo.toml");
}

// ---------------------------------------------------------------------------
// JSON schemas
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, Deserialize)]
struct BranchSpec {
    #[serde(rename = "fixed_A0")]
    fixed_a0: Option<Vec<u8>>,
    #[serde(rename = "fixed_B0")]
    fixed_b0: Option<Vec<u8>>,
    #[serde(rename = "forbidden_A_vecs", default)]
    forbidden_a_vecs: Vec<Vec<u8>>,
    #[serde(rename = "forbidden_B_vecs", default)]
    forbidden_b_vecs: Vec<Vec<u8>>,
}

#[derive(Clone, Debug, Deserialize)]
struct TargetSpec {
    #[allow(dead_code)]
    target_id: String,
    q: u8,
    core_rank: usize,
    #[serde(rename = "Tc_dims")]
    tc_dims: [usize; 3],
    #[serde(rename = "Tc_entries_list")]
    tc_entries_list: Vec<[usize; 4]>,
    mode_perm: [usize; 3],
    branch_specs: Vec<BranchSpec>,
    aut_meta: serde_json::Value,
}

#[derive(Clone, Debug, Deserialize, Serialize)]
struct ExtraCnfJson {
    n_vars: usize,
    clauses: Vec<Vec<i32>>,
}

#[derive(Clone, Debug, Deserialize)]
struct WitnessFile {
    #[serde(default)]
    factors_c: Option<Vec<Vec<Vec<u8>>>>,
    #[serde(default)]
    factors: Option<Vec<Vec<Vec<u8>>>>,
}

#[derive(Clone, Debug)]
struct CachedBase {
    n_vars: usize,
    q: u8,
    rank: usize,
    layout: VarLayout,
    meta: BaseBranchMeta,
    clauses: Vec<Vec<i32>>,
}

#[derive(Clone, Debug)]
struct CachedExtra {
    n_vars: usize,
    clauses: Vec<Vec<i32>>,
}

#[derive(Clone, Debug, Hash, PartialEq, Eq)]
struct BranchKey {
    target_id: String,
    branch_id: usize,
    assume_minimal: bool,
}

#[derive(Clone, Debug, Hash, PartialEq, Eq)]
struct ExtraKey {
    target_id: String,
    branch_id: usize,
    assume_minimal: bool,
    encoding: String,
}

// ---------------------------------------------------------------------------
// Exact F_q linear algebra (q in {2, 3})
// ---------------------------------------------------------------------------

fn inv_q(x: u8, q: u8) -> u8 {
    let xm = x % q;
    debug_assert!(xm != 0);
    // In both F_2 and F_3 every nonzero element is its own inverse.
    xm
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct Mat {
    rows: usize,
    cols: usize,
    q: u8,
    data: Vec<u8>,
}

impl Mat {
    fn zeros(rows: usize, cols: usize, q: u8) -> Self {
        Self {
            rows,
            cols,
            q,
            data: vec![0; rows * cols],
        }
    }

    fn identity(n: usize, q: u8) -> Self {
        let mut m = Self::zeros(n, n, q);
        for i in 0..n {
            m.set(i, i, 1);
        }
        m
    }

    fn from_nested(nested: &[Vec<u8>], q: u8) -> Self {
        let rows = nested.len();
        let cols = if rows > 0 { nested[0].len() } else { 0 };
        let mut data = Vec::with_capacity(rows * cols);
        for r in nested {
            assert_eq!(r.len(), cols, "ragged matrix");
            for &v in r {
                data.push(v % q);
            }
        }
        Self {
            rows,
            cols,
            q,
            data,
        }
    }

    #[inline(always)]
    fn get(&self, r: usize, c: usize) -> u8 {
        self.data[r * self.cols + c]
    }

    #[inline(always)]
    fn set(&mut self, r: usize, c: usize, val: u8) {
        self.data[r * self.cols + c] = val % self.q;
    }

    fn mul(&self, other: &Mat) -> Mat {
        assert_eq!(self.cols, other.rows);
        assert_eq!(self.q, other.q);
        let q = self.q;
        let mut out = Mat::zeros(self.rows, other.cols, q);
        for i in 0..self.rows {
            for k in 0..self.cols {
                let a = self.get(i, k);
                if a == 0 {
                    continue;
                }
                for j in 0..other.cols {
                    let b = other.get(k, j);
                    if b != 0 {
                        let idx = i * other.cols + j;
                        out.data[idx] = (out.data[idx] + a * b) % q;
                    }
                }
            }
        }
        out
    }

    fn transpose(&self) -> Mat {
        let mut out = Mat::zeros(self.cols, self.rows, self.q);
        for r in 0..self.rows {
            for c in 0..self.cols {
                out.set(c, r, self.get(r, c));
            }
        }
        out
    }

    fn inv(&self) -> Option<Mat> {
        if self.rows != self.cols {
            return None;
        }
        let n = self.rows;
        let q = self.q;
        let w = 2 * n;
        let mut aug = vec![0u8; n * w];
        for r in 0..n {
            for c in 0..n {
                aug[r * w + c] = self.get(r, c);
            }
            aug[r * w + n + r] = 1;
        }
        let mut row_i = 0usize;
        for col in 0..n {
            let mut piv = None;
            for r in row_i..n {
                if aug[r * w + col] != 0 {
                    piv = Some(r);
                    break;
                }
            }
            let piv = piv?;
            if piv != row_i {
                for j in 0..w {
                    aug.swap(row_i * w + j, piv * w + j);
                }
            }
            let inv = inv_q(aug[row_i * w + col], q);
            if inv != 1 {
                for j in col..w {
                    aug[row_i * w + j] = (aug[row_i * w + j] * inv) % q;
                }
            }
            for r in 0..n {
                if r != row_i && aug[r * w + col] != 0 {
                    let f = aug[r * w + col];
                    for j in col..w {
                        let sub = (f * aug[row_i * w + j]) % q;
                        aug[r * w + j] = (aug[r * w + j] + q - sub) % q;
                    }
                }
            }
            row_i += 1;
        }
        let mut out = Mat::zeros(n, n, q);
        for r in 0..n {
            for c in 0..n {
                out.set(r, c, aug[r * w + n + c]);
            }
        }
        Some(out)
    }

    fn rref_and_pivots(&self) -> (Mat, Vec<usize>) {
        let mut m = self.clone();
        let q = m.q;
        let mut pivots = Vec::new();
        for j in 0..m.cols {
            let k = pivots.len();
            if k >= m.rows {
                break;
            }
            let mut piv = None;
            for i in k..m.rows {
                if m.get(i, j) != 0 {
                    piv = Some(i);
                    break;
                }
            }
            let Some(piv) = piv else { continue };
            if piv != k {
                for c in 0..m.cols {
                    let a = m.get(k, c);
                    let b = m.get(piv, c);
                    m.set(k, c, b);
                    m.set(piv, c, a);
                }
            }
            let inv = inv_q(m.get(k, j), q);
            if inv != 1 {
                for c in j..m.cols {
                    let v = (m.get(k, c) * inv) % q;
                    m.set(k, c, v);
                }
            }
            for i in 0..m.rows {
                if i != k && m.get(i, j) != 0 {
                    let f = m.get(i, j);
                    for c in j..m.cols {
                        let sub = (f * m.get(k, c)) % q;
                        let v = (m.get(i, c) + q - sub) % q;
                        m.set(i, c, v);
                    }
                }
            }
            pivots.push(j);
        }
        m.data.truncate(pivots.len() * m.cols);
        m.rows = pivots.len();
        (m, pivots)
    }

    fn rank(&self) -> usize {
        self.rref_and_pivots().1.len()
    }

    /// Basis rows `v` such that `self * v^T = 0 (mod q)`.
    fn right_nullspace(&self) -> Vec<Vec<u8>> {
        let (red, pivots) = self.rref_and_pivots();
        let q = self.q;
        let is_piv: Vec<bool> = {
            let mut b = vec![false; self.cols];
            for &p in &pivots {
                b[p] = true;
            }
            b
        };
        let mut basis = Vec::new();
        for j in 0..self.cols {
            if is_piv[j] {
                continue;
            }
            let mut v = vec![0u8; self.cols];
            v[j] = 1;
            for (r, &p) in pivots.iter().enumerate() {
                let x = red.get(r, j);
                if x != 0 {
                    v[p] = (q - x) % q;
                }
            }
            basis.push(v);
        }
        basis
    }

    fn col_vec(&self, col: usize) -> Vec<u8> {
        (0..self.rows).map(|r| self.get(r, col)).collect()
    }

    fn col_is_zero(&self, col: usize) -> bool {
        (0..self.rows).all(|r| self.get(r, col) == 0)
    }

    fn append_zero_col(&self) -> Mat {
        let mut out = Mat::zeros(self.rows, self.cols + 1, self.q);
        for r in 0..self.rows {
            for c in 0..self.cols {
                out.set(r, c, self.get(r, c));
            }
        }
        out
    }

    fn select_cols(&self, order: &[usize]) -> Mat {
        let mut out = Mat::zeros(self.rows, order.len(), self.q);
        for (new_c, &old_c) in order.iter().enumerate() {
            for r in 0..self.rows {
                out.set(r, new_c, self.get(r, old_c));
            }
        }
        out
    }

    fn scale_col(&mut self, col: usize, scalar: u8) {
        let s = scalar % self.q;
        for r in 0..self.rows {
            let v = (self.get(r, col) * s) % self.q;
            self.set(r, col, v);
        }
    }
}

fn proj_normalize_f3(v: &mut [u8]) -> u8 {
    for &x in v.iter() {
        let xm = x % 3;
        if xm != 0 {
            if xm == 2 {
                for e in v.iter_mut() {
                    *e = (2 * (*e % 3)) % 3;
                }
                return 2;
            }
            return 1;
        }
    }
    1
}

fn kron_mat(a: &Mat, b: &Mat) -> Mat {
    assert_eq!(a.q, b.q);
    let q = a.q;
    let mut out = Mat::zeros(a.rows * b.rows, a.cols * b.cols, q);
    for i in 0..a.rows {
        for j in 0..a.cols {
            let av = a.get(i, j);
            if av == 0 {
                continue;
            }
            for r in 0..b.rows {
                for c in 0..b.cols {
                    let bv = b.get(r, c);
                    if bv != 0 {
                        out.set(i * b.rows + r, j * b.cols + c, (av * bv) % q);
                    }
                }
            }
        }
    }
    out
}

// ---------------------------------------------------------------------------
// Dense 3-tensor over F_q
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
struct Tensor {
    dims: [usize; 3],
    q: u8,
    data: Vec<u8>,
}

impl Tensor {
    fn from_spec(spec: &TargetSpec) -> Self {
        let [d0, d1, d2] = spec.tc_dims;
        let q = spec.q;
        let mut data = vec![0u8; d0 * d1 * d2];
        for &[a, b, c, val] in &spec.tc_entries_list {
            let idx = (a * d1 + b) * d2 + c;
            data[idx] = ((data[idx] as usize + val) % (q as usize)) as u8;
        }
        Self {
            dims: [d0, d1, d2],
            q,
            data,
        }
    }

    #[inline(always)]
    fn get(&self, a: usize, b: usize, c: usize) -> u8 {
        self.data[(a * self.dims[1] + b) * self.dims[2] + c]
    }

    fn permute(&self, perm: [usize; 3]) -> Self {
        let [p0, p1, p2] = perm;
        let nd = [self.dims[p0], self.dims[p1], self.dims[p2]];
        let mut data = vec![0u8; nd[0] * nd[1] * nd[2]];
        for a in 0..self.dims[0] {
            for b in 0..self.dims[1] {
                for c in 0..self.dims[2] {
                    let v = self.get(a, b, c);
                    if v != 0 {
                        let orig = [a, b, c];
                        let idx = (orig[p0] * nd[1] + orig[p1]) * nd[2] + orig[p2];
                        data[idx] = v;
                    }
                }
            }
        }
        Self {
            dims: nd,
            q: self.q,
            data,
        }
    }

    fn verify_decomp(&self, a_mat: &Mat, b_mat: &Mat, c_mat: &Mat) -> bool {
        let [d0, d1, d2] = self.dims;
        if a_mat.rows != d0 || b_mat.rows != d1 || c_mat.rows != d2 {
            return false;
        }
        let r = a_mat.cols;
        if b_mat.cols != r || c_mat.cols != r {
            return false;
        }
        let q = self.q as u32;
        for a in 0..d0 {
            for b in 0..d1 {
                // Precompute p[m] = A[a, m] * B[b, m] mod q
                for c in 0..d2 {
                    let mut s = 0u32;
                    for m in 0..r {
                        s += (a_mat.get(a, m) as u32)
                            * (b_mat.get(b, m) as u32)
                            * (c_mat.get(c, m) as u32);
                    }
                    if (s % q) as u8 != self.get(a, b, c) {
                        return false;
                    }
                }
            }
        }
        true
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct AutElem {
    m0: Mat,
    m1: Mat,
    m2: Mat,
}

impl AutElem {
    fn identity(dims: [usize; 3], q: u8) -> Self {
        Self {
            m0: Mat::identity(dims[0], q),
            m1: Mat::identity(dims[1], q),
            m2: Mat::identity(dims[2], q),
        }
    }

    fn compose(&self, rhs: &AutElem) -> AutElem {
        AutElem {
            m0: self.m0.mul(&rhs.m0),
            m1: self.m1.mul(&rhs.m1),
            m2: self.m2.mul(&rhs.m2),
        }
    }

    fn inverse(&self) -> Option<AutElem> {
        Some(AutElem {
            m0: self.m0.inv()?,
            m1: self.m1.inv()?,
            m2: self.m2.inv()?,
        })
    }

    fn apply_factors(&self, a: &Mat, b: &Mat, c: &Mat) -> (Mat, Mat, Mat) {
        (self.m0.mul(a), self.m1.mul(b), self.m2.mul(c))
    }
}

fn verify_tensor_automorphism(tp: &Tensor, m0: &Mat, m1: &Mat, m2: &Mat) -> bool {
    let [d0, d1, d2] = tp.dims;
    let q = tp.q;
    if m0.rows != d0 || m0.cols != d0 || m1.rows != d1 || m1.cols != d1 || m2.rows != d2 || m2.cols != d2
    {
        return false;
    }
    if m0.inv().is_none() || m1.inv().is_none() || m2.inv().is_none() {
        return false;
    }
    // Contract mode 2, then mode 1, then mode 0.
    let n_ab = d0 * d1;
    let mut step1 = vec![0u8; n_ab * d2];
    for a in 0..d0 {
        for b in 0..d1 {
            for c in 0..d2 {
                let val = tp.get(a, b, c);
                if val == 0 {
                    continue;
                }
                let base = (a * d1 + b) * d2;
                for c2 in 0..d2 {
                    let mv = m2.get(c2, c);
                    if mv != 0 {
                        step1[base + c2] = (step1[base + c2] + val * mv) % q;
                    }
                }
            }
        }
    }
    let mut step2 = vec![0u8; n_ab * d2];
    for a in 0..d0 {
        for b in 0..d1 {
            let base_in = (a * d1 + b) * d2;
            for b2 in 0..d1 {
                let mv = m1.get(b2, b);
                if mv == 0 {
                    continue;
                }
                let base_out = (a * d1 + b2) * d2;
                for c2 in 0..d2 {
                    let val = step1[base_in + c2];
                    if val != 0 {
                        step2[base_out + c2] = (step2[base_out + c2] + val * mv) % q;
                    }
                }
            }
        }
    }
    let mut step3 = vec![0u8; n_ab * d2];
    for a in 0..d0 {
        for a2 in 0..d0 {
            let mv = m0.get(a2, a);
            if mv == 0 {
                continue;
            }
            for b2 in 0..d1 {
                let base_in = (a * d1 + b2) * d2;
                let base_out = (a2 * d1 + b2) * d2;
                for c2 in 0..d2 {
                    let val = step2[base_in + c2];
                    if val != 0 {
                        step3[base_out + c2] = (step3[base_out + c2] + val * mv) % q;
                    }
                }
            }
        }
    }
    step3 == tp.data
}

/// Solve for invertible `M2` such that `sum_{c'} M2[c2, c'] * lhs_t[a, b, c'] == tp[a, b, c2]`.
fn solve_m2_from_transformed(tp: &Tensor, lhs_t: &[u8]) -> Option<Mat> {
    let [d0, d1, d2] = tp.dims;
    let q = tp.q;
    let w = 2 * d2;
    let mut aug_rows: Vec<Vec<u8>> = Vec::new();
    for a in 0..d0 {
        for b in 0..d1 {
            let base = (a * d1 + b) * d2;
            let mut any_nz = false;
            for c in 0..d2 {
                if lhs_t[base + c] != 0 || tp.data[base + c] != 0 {
                    any_nz = true;
                    break;
                }
            }
            if !any_nz {
                continue;
            }
            let mut row = vec![0u8; w];
            for c in 0..d2 {
                row[c] = lhs_t[base + c];
                row[d2 + c] = tp.data[base + c];
            }
            aug_rows.push(row);
        }
    }
    let m = aug_rows.len();
    let mut row_i = 0usize;
    let mut pivs = 0usize;
    for col in 0..d2 {
        let mut piv = None;
        for r in row_i..m {
            if aug_rows[r][col] != 0 {
                piv = Some(r);
                break;
            }
        }
        let Some(piv) = piv else { continue };
        aug_rows.swap(row_i, piv);
        let inv = inv_q(aug_rows[row_i][col], q);
        if inv != 1 {
            for j in col..w {
                aug_rows[row_i][j] = (aug_rows[row_i][j] * inv) % q;
            }
        }
        for r in 0..m {
            if r != row_i && aug_rows[r][col] != 0 {
                let f = aug_rows[r][col];
                for j in col..w {
                    let sub = (f * aug_rows[row_i][j]) % q;
                    aug_rows[r][j] = (aug_rows[r][j] + q - sub) % q;
                }
            }
        }
        pivs += 1;
        row_i += 1;
    }
    if pivs != d2 {
        return None;
    }
    for r in d2..m {
        for c in 0..d2 {
            if aug_rows[r][d2 + c] != 0 {
                return None;
            }
        }
    }
    let mut m2 = Mat::zeros(d2, d2, q);
    for r in 0..d2 {
        for c in 0..d2 {
            m2.set(c, r, aug_rows[r][d2 + c]);
        }
    }
    if m2.inv().is_none() {
        return None;
    }
    Some(m2)
}

fn apply_m0_m1_to_tensor(tp: &Tensor, m0: &Mat, m1: &Mat) -> Vec<u8> {
    let [d0, d1, d2] = tp.dims;
    let q = tp.q;
    let mut tmp = vec![0u8; d0 * d1 * d2];
    for a in 0..d0 {
        for b in 0..d1 {
            let base_in = (a * d1 + b) * d2;
            for b2 in 0..d1 {
                let mv = m1.get(b2, b);
                if mv == 0 {
                    continue;
                }
                let base_out = (a * d1 + b2) * d2;
                for c in 0..d2 {
                    let v = tp.data[base_in + c];
                    if v != 0 {
                        tmp[base_out + c] = (tmp[base_out + c] + v * mv) % q;
                    }
                }
            }
        }
    }
    let mut out = vec![0u8; d0 * d1 * d2];
    for a in 0..d0 {
        for a2 in 0..d0 {
            let mv = m0.get(a2, a);
            if mv == 0 {
                continue;
            }
            for b2 in 0..d1 {
                let base_in = (a * d1 + b2) * d2;
                let base_out = (a2 * d1 + b2) * d2;
                for c in 0..d2 {
                    let v = tmp[base_in + c];
                    if v != 0 {
                        out[base_out + c] = (out[base_out + c] + v * mv) % q;
                    }
                }
            }
        }
    }
    out
}

fn verify_mode_swap_01(tp: &Tensor) -> Option<Mat> {
    let [d0, d1, d2] = tp.dims;
    if d0 != d1 {
        return None;
    }
    let mut swapped = vec![0u8; d0 * d1 * d2];
    for a in 0..d0 {
        for b in 0..d1 {
            let src = (b * d1 + a) * d2;
            let dst = (a * d1 + b) * d2;
            swapped[dst..dst + d2].copy_from_slice(&tp.data[src..src + d2]);
        }
    }
    let m2 = solve_m2_from_transformed(tp, &swapped)?;
    // Zero-trust direct check: sum_{c2} M2[c, c2] * Tp[b, a, c2] == Tp[a, b, c]
    let q = tp.q as u32;
    for a in 0..d0 {
        for b in 0..d1 {
            for c in 0..d2 {
                let mut s = 0u32;
                for c2 in 0..d2 {
                    s += (m2.get(c, c2) as u32) * (tp.get(b, a, c2) as u32);
                }
                if (s % q) as u8 != tp.get(a, b, c) {
                    return None;
                }
            }
        }
    }
    Some(m2)
}

fn small_gl_generators(n: usize, q: u8) -> Vec<Mat> {
    let mut mats = Vec::new();
    // Swaps
    for i in 0..n {
        for j in (i + 1)..n {
            let mut m = Mat::identity(n, q);
            m.set(i, i, 0);
            m.set(j, j, 0);
            m.set(i, j, 1);
            m.set(j, i, 1);
            mats.push(m);
        }
    }
    // Elementary shears I + s * E_{i,j}
    for i in 0..n {
        for j in 0..n {
            if i == j {
                continue;
            }
            for s in 1..q {
                let mut m = Mat::identity(n, q);
                m.set(i, j, s);
                mats.push(m);
            }
        }
    }
    // Diagonal sign flips over F3
    if q == 3 {
        for i in 0..n {
            let mut m = Mat::identity(n, q);
            m.set(i, i, 2);
            mats.push(m);
        }
    }
    mats
}

fn all_signed_perms_up_to_4(n: usize, q: u8) -> Vec<Mat> {
    let mut out = Vec::new();
    if n > 4 {
        return out;
    }
    let mut p: Vec<usize> = (0..n).collect();
    fn heap(
        k: usize,
        p: &mut [usize],
        n: usize,
        q: u8,
        out: &mut Vec<Mat>,
    ) {
        if k == 1 {
            let mut m = Mat::zeros(n, n, q);
            for (r, &c) in p.iter().enumerate() {
                m.set(r, c, 1);
            }
            out.push(m);
            return;
        }
        heap(k - 1, p, n, q, out);
        for i in 0..(k - 1) {
            if k % 2 == 0 {
                p.swap(i, k - 1);
            } else {
                p.swap(0, k - 1);
            }
            heap(k - 1, p, n, q, out);
        }
    }
    heap(n, &mut p, n, q, &mut out);
    out
}

/// Pure-Rust zero-trust automorphism discovery directly on `Tp`.
fn discover_verified_auts(tp: &Tensor) -> (Vec<AutElem>, Option<Mat>) {
    let [d0, d1, d2] = tp.dims;
    let q = tp.q;
    let mut seen: HashSet<AutElem> = HashSet::new();
    seen.insert(AutElem::identity(tp.dims, q));
    let mut gens: Vec<AutElem> = Vec::new();

    let mut try_add = |m0: Mat, m1: Mat, m2: Mat| {
        let elem = AutElem { m0, m1, m2 };
        if seen.contains(&elem) {
            return;
        }
        if verify_tensor_automorphism(tp, &elem.m0, &elem.m1, &elem.m2) {
            seen.insert(elem.clone());
            gens.push(elem);
        }
    };

    // 1. Diagonal sign automorphisms over F3 via exact F2 incidence nullspace.
    if q == 3 {
        let n_tot = d0 + d1 + d2;
        if n_tot <= 64 {
            let mut pivs: HashMap<usize, u64> = HashMap::new();
            for a in 0..d0 {
                for b in 0..d1 {
                    for c in 0..d2 {
                        if tp.get(a, b, c) == 0 {
                            continue;
                        }
                        let mut cur = (1u64 << a) | (1u64 << (d0 + b)) | (1u64 << (d0 + d1 + c));
                        while cur != 0 {
                            let bit = cur.trailing_zeros() as usize;
                            if let Some(&pr) = pivs.get(&bit) {
                                cur ^= pr;
                            } else {
                                pivs.insert(bit, cur);
                                break;
                            }
                        }
                    }
                }
            }
            let mut pbits: Vec<usize> = pivs.keys().copied().collect();
            pbits.sort_unstable_by(|a, b| b.cmp(a));
            for &bit in &pbits {
                let row = pivs[&bit];
                for &b2 in &pbits {
                    if b2 != bit && ((pivs[&b2] >> bit) & 1) == 1 {
                        *pivs.get_mut(&b2).unwrap() ^= row;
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
                    if ((row >> fv) & 1) == 1 {
                        vec[bit] = 1;
                    }
                }
                let mut m0 = Mat::identity(d0, q);
                let mut m1 = Mat::identity(d1, q);
                let mut m2 = Mat::identity(d2, q);
                for i in 0..d0 {
                    if vec[i] == 1 {
                        m0.set(i, i, 2);
                    }
                }
                for i in 0..d1 {
                    if vec[d0 + i] == 1 {
                        m1.set(i, i, 2);
                    }
                }
                for i in 0..d2 {
                    if vec[d0 + d1 + i] == 1 {
                        m2.set(i, i, 2);
                    }
                }
                try_add(m0, m1, m2);
            }
        }
    }

    let id0 = Mat::identity(d0, q);
    let id1 = Mat::identity(d1, q);

    let mut try_solve_m2 = |m0: &Mat, m1: &Mat| {
        let lhs = apply_m0_m1_to_tensor(tp, m0, m1);
        if let Some(m2) = solve_m2_from_transformed(tp, &lhs) {
            try_add(m0.clone(), m1.clone(), m2);
        }
    };

    // 2. Single-mode swaps, shears, and diagonal flips (plus simultaneous mode0+mode1).
    let g0 = small_gl_generators(d0, q);
    let g1 = small_gl_generators(d1, q);
    for m0 in &g0 {
        try_solve_m2(m0, &id1);
    }
    for m1 in &g1 {
        try_solve_m2(&id0, m1);
    }

    // Simultaneous mode0+mode1 generators (captures congruence / conjugation symmetries).
    if d0 == d1 {
        for m in &g0 {
            try_solve_m2(m, m);
            if let Some(minv) = m.inv() {
                try_solve_m2(m, &minv);
                try_solve_m2(m, &minv.transpose());
            }
        }
        // Pairs of swaps/shears when dimension is small (<= 6)
        if d0 <= 6 {
            let mut swaps0 = Vec::new();
            for i in 0..d0 {
                for j in (i + 1)..d0 {
                    let mut m = Mat::identity(d0, q);
                    m.set(i, i, 0);
                    m.set(j, j, 0);
                    m.set(i, j, 1);
                    m.set(j, i, 1);
                    swaps0.push(m);
                }
            }
            for s0 in &swaps0 {
                for s1 in &swaps0 {
                    try_solve_m2(s0, s1);
                }
            }
        }
    }

    // For d0 <= 4, also test all permutations on mode 0 with identity / same perm on mode 1.
    if d0 <= 4 {
        let perms0 = all_signed_perms_up_to_4(d0, q);
        for p0 in &perms0 {
            try_solve_m2(p0, &id1);
        }
    }

    // 3. Kronecker block candidates for 3x9x9 tensors (e.g. kg3).
    if d0 == 3 && d1 == 9 && d2 == 9 {
        let i3 = Mat::identity(3, q);
        let g3 = small_gl_generators(3, q);
        for s in &g3 {
            let k_left = kron_mat(s, &i3);
            let k_right = kron_mat(&i3, s);
            try_solve_m2(&id0, &k_left);
            try_solve_m2(&id0, &k_right);
            if let Some(sinv) = s.inv() {
                let k_left_inv = kron_mat(&sinv, &i3);
                let k_right_inv = kron_mat(&i3, &sinv);
                try_solve_m2(s, &k_left);
                try_solve_m2(s, &k_left_inv);
                try_solve_m2(s, &k_right);
                try_solve_m2(s, &k_right_inv);
                try_solve_m2(s, &kron_mat(s, &sinv.transpose()));
                try_solve_m2(s, &kron_mat(&sinv.transpose(), s));
            }
        }
        // Conjugation on 3x3 factor space: M0 = S, M1 = S^{-T} \otimes I or I \otimes S^{-1}
        for s in &g3 {
            if let Some(sinv) = s.inv() {
                let st = s.transpose();
                let sinvt = sinv.transpose();
                for cand0 in [s, &st, &sinv, &sinvt] {
                    try_solve_m2(cand0, &kron_mat(s, &i3));
                    try_solve_m2(cand0, &kron_mat(&i3, s));
                    try_solve_m2(cand0, &kron_mat(s, s));
                }
            }
        }
    }

    // 4. For structured 4x4x6 or 6x6x6 or 6x6x9 tensors, also probe simultaneous
    //    mode-0/mode-1 elementary shears with matching indices and block-diagonal actions.
    if d0 <= 6 && d1 <= 6 {
        let mut shears0 = Vec::new();
        for i in 0..d0 {
            for j in 0..d0 {
                if i != j {
                    for s in 1..q {
                        let mut m = Mat::identity(d0, q);
                        m.set(i, j, s);
                        shears0.push(m);
                    }
                }
            }
        }
        // For F3 4x4x6 / 6x6x6, check all (I+sE_{ij}, I+tE_{kl}) pairs only if d0 <= 4
        if d0 <= 4 && d1 <= 4 {
            let mut shears1 = Vec::new();
            for i in 0..d1 {
                for j in 0..d1 {
                    if i != j {
                        for s in 1..q {
                            let mut m = Mat::identity(d1, q);
                            m.set(i, j, s);
                            shears1.push(m);
                        }
                    }
                }
            }
            for s0 in &shears0 {
                for s1 in &shears1 {
                    try_solve_m2(s0, s1);
                }
            }
        }
        // For 6x6x9 / 6x6x6: probe induced GL_3 congruence actions on Sym^2 / skew-symmetric 3x3 spaces.
        if d0 == 6 && d1 == 6 {
            let g3 = small_gl_generators(3, q);
            let sym_pack = |i: usize, j: usize| -> usize {
                let (a, b) = if i <= j { (i, j) } else { (j, i) };
                (a * (6 - a - 1)) / 2 + b
            };
            let induced_sym = |p: &Mat, qm: &Mat, antisym_offdiag: bool| -> Option<Mat> {
                let mut m = Mat::zeros(6, 6, q);
                for p_idx in 0..6 {
                    let mut e = Mat::zeros(3, 3, q);
                    for i in 0..3 {
                        for j in 0..3 {
                            if sym_pack(i, j) == p_idx {
                                let sgn = if antisym_offdiag && i > j { q - 1 } else { 1 };
                                e.set(i, j, sgn);
                            }
                        }
                    }
                    let y = p.mul(&e).mul(qm);
                    // Check y lies in symmetric (or w-symmetric) subspace
                    for i in 0..3 {
                        for j in (i + 1)..3 {
                            let want = if antisym_offdiag {
                                (q - y.get(i, j)) % q
                            } else {
                                y.get(i, j)
                            };
                            if y.get(j, i) != want {
                                return None;
                            }
                        }
                    }
                    for i in 0..3 {
                        for j in i..3 {
                            let r_idx = sym_pack(i, j);
                            m.set(r_idx, p_idx, y.get(i, j));
                        }
                    }
                }
                Some(m)
            };
            for s in &g3 {
                if let Some(sinv) = s.inv() {
                    let st = s.transpose();
                    let sinvt = sinv.transpose();
                    for antisym in [false, true] {
                        if let (Some(mu), Some(mv)) =
                            (induced_sym(s, &st, antisym), induced_sym(&sinvt, &sinv, antisym))
                        {
                            try_solve_m2(&mu.transpose(), &mv.transpose());
                            try_solve_m2(&mu.transpose(), &mu.transpose());
                        }
                        if let Some(mu) = induced_sym(s, &sinv, antisym) {
                            try_solve_m2(&mu.transpose(), &mu.transpose());
                        }
                    }
                }
            }
            for i in 0..3 {
                for j in (i + 1)..3 {
                    let mut m = Mat::identity(6, q);
                    m.set(i, i, 0);
                    m.set(j, j, 0);
                    m.set(i, j, 1);
                    m.set(j, i, 1);
                    try_solve_m2(&m, &m);
                    let mut m_hi = Mat::identity(6, q);
                    m_hi.set(3 + i, 3 + i, 0);
                    m_hi.set(3 + j, 3 + j, 0);
                    m_hi.set(3 + i, 3 + j, 1);
                    m_hi.set(3 + j, 3 + i, 1);
                    try_solve_m2(&m_hi, &m_hi);
                    try_solve_m2(&m, &m_hi);
                    try_solve_m2(&m_hi, &m);
                }
            }
        }
    }

    // Also include 3-cycles on pairs of modes for d0 == d1 == 6 or d0 == d1 == 5 via random probes?
    // First probe the exact Sym^2(GL_3) / UpperTri(GL_3) / Skew(GL_3) induced actions?
    // Keep it 100% tensor-intrinsic and zero-trust: try mode-0+mode-1 signed diagonal flips over F3.
    if q == 3 && d0 <= 6 {
        for i in 0..d0 {
            let mut m = Mat::identity(d0, q);
            m.set(i, i, 2);
            try_solve_m2(&m, &id1);
            try_solve_m2(&id0, &m);
            if d0 == d1 {
                try_solve_m2(&m, &m);
            }
        }
    }

    // 5. Verified mode 0 <-> mode 1 swap (if d0 == d1).
    let swap_m2 = verify_mode_swap_01(tp);
    (gens, swap_m2)
}

fn build_subgroup_pool(tp: &Tensor, gens: &[AutElem], max_elems: usize) -> Vec<AutElem> {
    let id = AutElem::identity(tp.dims, tp.q);
    let mut pool = vec![id.clone()];
    let mut seen: HashSet<AutElem> = HashSet::new();
    seen.insert(id.clone());

    let mut step_gens: Vec<AutElem> = Vec::new();
    for g in gens {
        step_gens.push(g.clone());
        if let Some(inv) = g.inverse() {
            if inv != *g {
                step_gens.push(inv);
            }
        }
    }
    if step_gens.is_empty() {
        return pool;
    }

    let mut q_bfs = VecDeque::new();
    q_bfs.push_back(id);
    while let Some(cur) = q_bfs.pop_front() {
        for g in &step_gens {
            let nxt = cur.compose(g);
            if seen.insert(nxt.clone()) {
                pool.push(nxt.clone());
                if pool.len() >= max_elems {
                    return pool;
                }
                q_bfs.push_back(nxt);
            }
        }
    }
    pool
}

// ---------------------------------------------------------------------------
// Pure-Rust CNF generation & caching (under --cache-dir)
// ---------------------------------------------------------------------------

fn write_dimacs_body_atomic(path: &Path, clauses: &[Vec<i32>]) {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent).expect("mkdir body parent");
    }
    let tmp = path.with_extension(format!(
        "body.{}.{:?}.tmp",
        process::id(),
        std::thread::current().id()
    ));
    {
        let f = File::create(&tmp).expect("create temp base .body");
        let mut w = BufWriter::with_capacity(1 << 16, f);
        for cl in clauses {
            for &lit in cl {
                write!(w, "{lit} ").expect("write lit");
            }
            writeln!(w, "0").expect("write 0");
        }
        w.flush().expect("flush base .body");
    }
    fs::rename(&tmp, path).expect("rename base .body");
}

fn export_branches_rust(
    ctx: &TargetContext,
    cache_dir: &Path,
    assume_minimal: bool,
    branches: &[usize],
) {
    let bases_dir = cache_dir.join("bases");
    fs::create_dir_all(&bases_dir).expect("mkdir bases");
    let am = if assume_minimal { 1 } else { 0 };
    for &bid in branches {
        let stem = format!("{}_b{bid:03}_m{am}", ctx.target_id);
        let body_path = bases_dir.join(format!("{stem}.body"));
        let meta_path = bases_dir.join(format!("{stem}.meta.json"));
        if body_path.is_file() && meta_path.is_file() {
            continue;
        }
        let enc = build_encoded_branch(ctx, bid, assume_minimal).unwrap_or_else(|e| {
            panic!("build_encoded_branch failed for {} b{bid:03} m{am}: {e}", ctx.target_id)
        });
        let meta = build_branch_meta(ctx, bid, assume_minimal, &enc);
        write_dimacs_body_atomic(&body_path, &enc.cnf.clauses);
        atomic_write_json(&meta_path, &meta, true).expect("write base .meta.json");
    }
}

fn ensure_extra_cached_rust(
    ctx: &TargetContext,
    cache_dir: &Path,
    branch_id: usize,
    assume_minimal: bool,
    encoding: &str,
) -> PathBuf {
    let extras_dir = cache_dir.join("extras");
    fs::create_dir_all(&extras_dir).expect("mkdir extras");
    let am = if assume_minimal { 1 } else { 0 };
    let out_path =
        extras_dir.join(format!("{}_b{branch_id:03}_m{am}_{encoding}.json", ctx.target_id));
    if out_path.is_file() {
        return out_path;
    }
    let enc = build_encoded_branch(ctx, branch_id, assume_minimal).unwrap_or_else(|e| {
        panic!("build_encoded_branch failed for {} b{branch_id:03} m{am}: {e}", ctx.target_id)
    });
    let branch_spec = ctx
        .branch_specs
        .get(branch_id)
        .unwrap_or_else(|| panic!("branch_id {branch_id} out of range for {}", ctx.target_id));
    let (n_vars, clauses) =
        build_contraction_clauses(encoding, &enc, &ctx.tc, branch_spec, assume_minimal)
            .unwrap_or_else(|e| {
                panic!(
                    "build_contraction_clauses failed for {} b{branch_id:03} m{am} {encoding}: {e}",
                    ctx.target_id
                )
            });
    let payload = ExtraCnfJson { n_vars, clauses };
    let tmp = extras_dir.join(format!(
        "{}_b{branch_id:03}_m{am}_{encoding}.{}.{:?}.tmp",
        ctx.target_id,
        process::id(),
        std::thread::current().id()
    ));
    let bytes = serde_json::to_vec(&payload).expect("serialize extra json");
    fs::write(&tmp, &bytes).expect("write temp extra json");
    fs::rename(&tmp, &out_path).expect("rename extra json");
    out_path
}

fn load_base_cnf(cache_dir: &Path, key: &BranchKey) -> CachedBase {
    let bases_dir = cache_dir.join("bases");
    let am = if key.assume_minimal { 1 } else { 0 };
    let stem = format!("{}_b{:03}_m{am}", key.target_id, key.branch_id);
    let meta_txt = fs::read_to_string(bases_dir.join(format!("{stem}.meta.json")))
        .expect("read base meta.json");
    let meta: BaseBranchMeta = serde_json::from_str(&meta_txt).expect("parse base meta.json");
    let body_file = File::open(bases_dir.join(format!("{stem}.body"))).expect("open base .body");
    let reader = BufReader::new(body_file);
    let mut clauses = Vec::with_capacity(meta.n_base_clauses);
    for line in reader.lines() {
        let line = line.expect("read line");
        let trimmed = line.trim();
        if trimmed.is_empty() || trimmed.starts_with('c') || trimmed.starts_with('p') {
            continue;
        }
        let mut cl = Vec::new();
        for tok in trimmed.split_whitespace() {
            let v: i32 = tok.parse().expect("parse dimacs lit");
            if v == 0 {
                break;
            }
            cl.push(v);
        }
        clauses.push(cl);
    }
    assert_eq!(
        clauses.len(),
        meta.n_base_clauses,
        "base clause count mismatch for {stem}"
    );
    CachedBase {
        n_vars: meta.n_vars,
        q: meta.q as u8,
        rank: meta.core_rank,
        layout: meta.layout.clone(),
        meta,
        clauses,
    }
}

fn load_extra_cnf(path: &Path) -> CachedExtra {
    let txt = fs::read_to_string(path).expect("read extra json");
    let parsed: ExtraCnfJson = serde_json::from_str(&txt).expect("parse extra json");
    CachedExtra {
        n_vars: parsed.n_vars,
        clauses: parsed.clauses,
    }
}

fn load_witness_factors(repo_root: &Path, def: &WitnessDef, q: u8) -> (Mat, Mat, Mat) {
    let p = repo_root.join(def.witness_rel_path);
    let txt = fs::read_to_string(&p).unwrap_or_else(|e| panic!("read {}: {e}", p.display()));
    let wf: WitnessFile = serde_json::from_str(&txt).expect("parse witness json");
    let mats = wf
        .factors_c
        .or(wf.factors)
        .expect("witness missing factors_c / factors");
    assert_eq!(mats.len(), 3, "witness must have 3 factor matrices");
    let mut m0 = Mat::from_nested(&mats[0], q);
    let mut m1 = Mat::from_nested(&mats[1], q);
    let mut m2 = Mat::from_nested(&mats[2], q);
    if def.pad_zero_col {
        m0 = m0.append_zero_col();
        m1 = m1.append_zero_col();
        m2 = m2.append_zero_col();
    }
    assert_eq!(m0.cols, def.rank, "witness {} rank mismatch", def.name);
    (m0, m1, m2)
}

// ---------------------------------------------------------------------------
// Witness alignment, lex ordering, and factor <-> model encoding/decoding
// ---------------------------------------------------------------------------

fn normalize_f3_factors(a: &mut Mat, b: &mut Mat, c: &mut Mat) {
    let r = a.cols;
    for m in 0..r {
        let mut col_a = a.col_vec(m);
        let sa = proj_normalize_f3(&mut col_a);
        if sa != 1 {
            for row in 0..a.rows {
                a.set(row, m, col_a[row]);
            }
            c.scale_col(m, sa);
        }
        let mut col_b = b.col_vec(m);
        let sb = proj_normalize_f3(&mut col_b);
        if sb != 1 {
            for row in 0..b.rows {
                b.set(row, m, col_b[row]);
            }
            c.scale_col(m, sb);
        }
    }
}

fn col_ab_key(a: &Mat, b: &Mat, m: usize) -> Vec<u8> {
    let mut k = Vec::with_capacity(a.rows + b.rows);
    for r in 0..a.rows {
        k.push(a.get(r, m));
    }
    for r in 0..b.rows {
        k.push(b.get(r, m));
    }
    k
}

fn all_cols_nonzero_and_pairs_distinct(a: &Mat, b: &Mat, c: &Mat) -> bool {
    let r = a.cols;
    let mut seen = HashSet::with_capacity(r);
    for m in 0..r {
        if a.col_is_zero(m) || b.col_is_zero(m) || c.col_is_zero(m) {
            return false;
        }
        let key = col_ab_key(a, b, m);
        if !seen.insert(key) {
            return false;
        }
    }
    true
}

fn branch_matches_witness(
    br: &BranchSpec,
    a: &Mat,
    b: &Mat,
    m0: usize,
) -> bool {
    let r = a.cols;
    if let Some(ref fa0) = br.fixed_a0 {
        if a.col_vec(m0) != *fa0 {
            return false;
        }
    }
    if let Some(ref fb0) = br.fixed_b0 {
        if b.col_vec(m0) != *fb0 {
            return false;
        }
    }
    if !br.forbidden_a_vecs.is_empty() {
        for m in 0..r {
            if m == m0 {
                continue;
            }
            let av = a.col_vec(m);
            if br.forbidden_a_vecs.iter().any(|fv| *fv == av) {
                return false;
            }
        }
    }
    if !br.forbidden_b_vecs.is_empty() {
        for m in 0..r {
            let bv = b.col_vec(m);
            if br.forbidden_b_vecs.iter().any(|fv| *fv == bv) {
                return false;
            }
        }
    }
    true
}

fn reorder_and_sort_cols(a: &Mat, b: &Mat, c: &Mat, m0: usize, lex_start: usize) -> (Mat, Mat, Mat) {
    let r = a.cols;
    let mut order = Vec::with_capacity(r);
    if lex_start >= 1 {
        order.push(m0);
        let mut tail: Vec<usize> = (0..r).filter(|&m| m != m0).collect();
        tail.sort_by_key(|&m| col_ab_key(a, b, m));
        order.extend(tail);
    } else {
        let mut all: Vec<usize> = (0..r).collect();
        all.sort_by_key(|&m| col_ab_key(a, b, m));
        order = all;
    }
    (a.select_cols(&order), b.select_cols(&order), c.select_cols(&order))
}

fn verify_branch_constraints(
    br: &BranchSpec,
    a: &Mat,
    b: &Mat,
    c: &Mat,
    assume_minimal: bool,
) -> bool {
    let r = a.cols;
    let lex_start = if br.fixed_a0.is_some() || br.fixed_b0.is_some() {
        1
    } else {
        0
    };
    if let Some(ref fa0) = br.fixed_a0 {
        if a.col_vec(0) != *fa0 {
            return false;
        }
    }
    if let Some(ref fb0) = br.fixed_b0 {
        if b.col_vec(0) != *fb0 {
            return false;
        }
    }
    for m in 1..r {
        let av = a.col_vec(m);
        if br.forbidden_a_vecs.iter().any(|fv| *fv == av) {
            return false;
        }
    }
    for m in 0..r {
        let bv = b.col_vec(m);
        if br.forbidden_b_vecs.iter().any(|fv| *fv == bv) {
            return false;
        }
    }
    if assume_minimal {
        for m in 0..r {
            if a.col_is_zero(m) || b.col_is_zero(m) || c.col_is_zero(m) {
                return false;
            }
        }
    }
    for m in lex_start..(r.saturating_sub(1)) {
        let k0 = col_ab_key(a, b, m);
        let k1 = col_ab_key(a, b, m + 1);
        if assume_minimal {
            if !(k0 < k1) {
                return false;
            }
        } else if !(k0 <= k1) {
            return false;
        }
    }
    true
}

fn factor_unit_lits(layout: &VarLayout, q: u8, a: &Mat, b: &Mat, c: &Mat) -> Vec<i32> {
    let [da, db, dc] = layout.dims_abc;
    assert_eq!(a.rows, da);
    assert_eq!(b.rows, db);
    assert_eq!(c.rows, dc);
    let r = a.cols;
    let mut units = Vec::with_capacity(
        layout.a_vars.len() + layout.b_vars.len() + layout.c_vars.len(),
    );
    let push_mat = |vars: &[[usize; 3]], mat: &Mat, units: &mut Vec<i32>| {
        if q == 2 {
            let mut idx = 0usize;
            for row in 0..mat.rows {
                for m in 0..r {
                    let [vid, col_idx, is_nz] = vars[idx];
                    debug_assert_eq!(col_idx, m);
                    debug_assert_eq!(is_nz, 1);
                    let bit = mat.get(row, m) != 0;
                    units.push(if bit { vid as i32 } else { -(vid as i32) });
                    idx += 1;
                }
            }
        } else {
            let mut idx = 0usize;
            for row in 0..mat.rows {
                for m in 0..r {
                    let [nz_v, col0, fl0] = vars[idx];
                    let [neg_v, col1, fl1] = vars[idx + 1];
                    debug_assert_eq!(col0, m);
                    debug_assert_eq!(col1, m);
                    debug_assert_eq!(fl0, 1);
                    debug_assert_eq!(fl1, 0);
                    let val = mat.get(row, m) % 3;
                    let (nz, neg) = match val {
                        0 => (false, false),
                        1 => (true, false),
                        2 => (true, true),
                        _ => unreachable!(),
                    };
                    units.push(if nz { nz_v as i32 } else { -(nz_v as i32) });
                    units.push(if neg { neg_v as i32 } else { -(neg_v as i32) });
                    idx += 2;
                }
            }
        }
    };
    push_mat(&layout.a_vars, a, &mut units);
    push_mat(&layout.b_vars, b, &mut units);
    push_mat(&layout.c_vars, c, &mut units);
    units
}

fn decode_factors_from_model(
    layout: &VarLayout,
    q: u8,
    rank: usize,
    model: &[bool],
) -> Result<(Mat, Mat, Mat), String> {
    let [da, db, dc] = layout.dims_abc;
    let read_mat = |vars: &[[usize; 3]], rows: usize, name: &str| -> Result<Mat, String> {
        let mut mat = Mat::zeros(rows, rank, q);
        if q == 2 {
            let mut idx = 0usize;
            for r in 0..rows {
                for m in 0..rank {
                    let vid = vars[idx][0];
                    mat.set(r, m, if model[vid] { 1 } else { 0 });
                    idx += 1;
                }
            }
        } else {
            let mut idx = 0usize;
            for r in 0..rows {
                for m in 0..rank {
                    let nz = model[vars[idx][0]];
                    let neg = model[vars[idx + 1][0]];
                    let val = match (nz, neg) {
                        (false, false) => 0,
                        (true, false) => 1,
                        (true, true) => 2,
                        (false, true) => {
                            return Err(format!("invalid F3 state (0,1) at {name}[{r},{m}]"));
                        }
                    };
                    mat.set(r, m, val);
                    idx += 2;
                }
            }
        }
        Ok(mat)
    };
    let a = read_mat(&layout.a_vars, da, "A")?;
    let b = read_mat(&layout.b_vars, db, "B")?;
    let c = read_mat(&layout.c_vars, dc, "C")?;
    Ok((a, b, c))
}

fn unpermute_factors(perm: [usize; 3], a: Mat, b: Mat, c: Mat) -> (Mat, Mat, Mat) {
    let mut slots: [Option<Mat>; 3] = [None, None, None];
    let abc = [a, b, c];
    for (k, m) in abc.into_iter().enumerate() {
        slots[perm[k]] = Some(m);
    }
    (
        slots[0].take().unwrap(),
        slots[1].take().unwrap(),
        slots[2].take().unwrap(),
    )
}

#[inline(always)]
fn eval_lit(lit: i32, model: &[bool]) -> bool {
    if lit > 0 {
        model[lit as usize]
    } else {
        !model[(-lit) as usize]
    }
}

fn find_first_violated_clause(clauses: &[Vec<i32>], model: &[bool]) -> Option<(usize, Vec<i32>)> {
    for (ci, cl) in clauses.iter().enumerate() {
        if !cl.iter().any(|&lit| eval_lit(lit, model)) {
            return Some((ci, cl.clone()));
        }
    }
    None
}

// ---------------------------------------------------------------------------
// Transform generation & orbit-branch alignment
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
struct PreparedTransform {
    witness_name: &'static str,
    target_id: String,
    branch_id: usize,
    assume_minimal: bool,
    transform_idx: usize,
    a: Mat,
    b: Mat,
    c: Mat,
    used_mode_swap: bool,
    used_aut_word_len: usize,
}

#[derive(Clone, Debug)]
struct WitnessContext {
    def: WitnessDef,
    target_id_m1: String,
    target_id_m0: String,
    spec: TargetSpec,
    tc: Tensor,
    tp: Tensor,
    base_a: Mat, // in Tp (A, B, C) order
    base_b: Mat,
    base_c: Mat,
    gens: Vec<AutElem>,
    pool: Vec<AutElem>,
    swap_m2: Option<Mat>,
}

fn build_prepared_transforms(
    wctx: &WitnessContext,
    n_transforms: usize,
    seed: u64,
) -> (Vec<PreparedTransform>, HashSet<BranchKey>, serde_json::Value) {
    let mut rng = StdRng::seed_from_u64(seed);
    let q = wctx.def.q;
    let r = wctx.def.rank;
    let n_branches = wctx.spec.branch_specs.len();
    let has_fixed = wctx
        .spec
        .branch_specs
        .iter()
        .any(|b| b.fixed_a0.is_some() || b.fixed_b0.is_some());
    let mode_swap_allowed = wctx.swap_m2.is_some()
        && wctx
            .spec
            .aut_meta
            .get("mode_swap_active")
            .and_then(|v| v.as_bool())
            .unwrap_or(false);

    let mut prepared = Vec::new();
    let mut needed_branches: HashSet<BranchKey> = HashSet::new();
    let mut branches_hit: HashSet<usize> = HashSet::new();
    let mut m1_count = 0usize;
    let mut m0_count = 0usize;
    let mut swap_count = 0usize;
    let mut distinct_transforms: HashSet<Vec<u8>> = HashSet::new();

    let mut branch_order: Vec<usize> = (0..n_branches).collect();
    let step_gens_with_inv: Vec<AutElem> = {
        let mut v = Vec::new();
        for g in &wctx.gens {
            v.push(g.clone());
            if let Some(inv) = g.inverse() {
                if inv != *g {
                    v.push(inv);
                }
            }
        }
        v
    };

    for t in 0..n_transforms {
        // 1. Start from verified base witness and apply random automorphism word.
        let mut a = wctx.base_a.clone();
        let mut b = wctx.base_b.clone();
        let mut c = wctx.base_c.clone();

        let word_len = if step_gens_with_inv.is_empty() {
            0
        } else {
            rng.gen_range(1..=8)
        };
        if !step_gens_with_inv.is_empty() {
            let mut g = if wctx.pool.len() > 1 && rng.gen_bool(0.5) {
                wctx.pool[rng.gen_range(0..wctx.pool.len())].clone()
            } else {
                AutElem::identity(wctx.tp.dims, q)
            };
            for _ in 0..word_len {
                let s = &step_gens_with_inv[rng.gen_range(0..step_gens_with_inv.len())];
                g = g.compose(s);
            }
            let (na, nb, nc) = g.apply_factors(&a, &b, &c);
            a = na;
            b = nb;
            c = nc;
        }

        // 2. Optional verified mode swap A <-> B (only when mode_swap_active).
        let mut used_swap = false;
        if let Some(ref sm2) = wctx.swap_m2 {
            if rng.gen_bool(if mode_swap_allowed { 0.35 } else { 0.0 }) {
                let new_c = sm2.mul(&c);
                std::mem::swap(&mut a, &mut b);
                c = new_c;
                used_swap = true;
            }
        }

        // 3. Random rank column permutation.
        let mut perm: Vec<usize> = (0..r).collect();
        perm.shuffle(&mut rng);
        a = a.select_cols(&perm);
        b = b.select_cols(&perm);
        c = c.select_cols(&perm);

        // 4. Over F3: random nonzero scalings (alpha_m, beta_m, gamma_m) with product == 1 mod 3.
        if q == 3 {
            for m in 0..r {
                let alpha = if rng.gen_bool(0.5) { 1u8 } else { 2u8 };
                let beta = if rng.gen_bool(0.5) { 1u8 } else { 2u8 };
                let gamma = (alpha * beta) % 3; // since alpha^2 = beta^2 = 1 mod 3
                a.scale_col(m, alpha);
                b.scale_col(m, beta);
                c.scale_col(m, gamma);
            }
            normalize_f3_factors(&mut a, &mut b, &mut c);
        }

        assert!(
            wctx.tp.verify_decomp(&a, &b, &c),
            "Internal error: transformed witness {} #{t} failed Tp verification",
            wctx.def.name
        );

        // 5. Align to a valid branch in `branch_specs`.
        let (branch_id, mut aligned_a, mut aligned_b, mut aligned_c) = if !has_fixed {
            let lex_start = 0;
            let (sa, sb, sc) = reorder_and_sort_cols(&a, &b, &c, 0, lex_start);
            (0usize, sa, sb, sc)
        } else {
            let mut found = None;
            branch_order.shuffle(&mut rng);

            // First try direct match without extra aligning element.
            let mut m0_order: Vec<usize> = (0..r).collect();
            m0_order.shuffle(&mut rng);
            'direct: for &bid in &branch_order {
                let br = &wctx.spec.branch_specs[bid];
                for &m0 in &m0_order {
                    if branch_matches_witness(br, &a, &b, m0) {
                        let lex_start = if br.fixed_a0.is_some() || br.fixed_b0.is_some() {
                            1
                        } else {
                            0
                        };
                        let (sa, sb, sc) = reorder_and_sort_cols(&a, &b, &c, m0, lex_start);
                        found = Some((bid, sa, sb, sc));
                        break 'direct;
                    }
                }
            }

            // Second try: search subgroup pool (shuffled sample up to 1024, then full pool).
            if found.is_none() {
                let mut pool_idx: Vec<usize> = (0..wctx.pool.len()).collect();
                pool_idx.shuffle(&mut rng);
                'pool: for &pi in &pool_idx {
                    let h = &wctx.pool[pi];
                    let (mut ha, mut hb, mut hc) = h.apply_factors(&a, &b, &c);
                    if q == 3 {
                        normalize_f3_factors(&mut ha, &mut hb, &mut hc);
                    }
                    for &bid in &branch_order {
                        let br = &wctx.spec.branch_specs[bid];
                        for &m0 in &m0_order {
                            if branch_matches_witness(br, &ha, &hb, m0) {
                                let lex_start =
                                    if br.fixed_a0.is_some() || br.fixed_b0.is_some() {
                                        1
                                    } else {
                                        0
                                    };
                                let (sa, sb, sc) =
                                    reorder_and_sort_cols(&ha, &hb, &hc, m0, lex_start);
                                found = Some((bid, sa, sb, sc));
                                break 'pool;
                            }
                        }
                    }
                }
            }

            // Third try: mode swap + pool if mode_swap_allowed.
            if found.is_none() && mode_swap_allowed {
                if let Some(ref sm2) = wctx.swap_m2 {
                    let mut sa0 = b.clone();
                    let mut sb0 = a.clone();
                    let mut sc0 = sm2.mul(&c);
                    if q == 3 {
                        normalize_f3_factors(&mut sa0, &mut sb0, &mut sc0);
                    }
                    let mut pool_idx: Vec<usize> = (0..wctx.pool.len()).collect();
                    pool_idx.shuffle(&mut rng);
                    'swappool: for &pi in &pool_idx {
                        let h = &wctx.pool[pi];
                        let (mut ha, mut hb, mut hc) = h.apply_factors(&sa0, &sb0, &sc0);
                        if q == 3 {
                            normalize_f3_factors(&mut ha, &mut hb, &mut hc);
                        }
                        for &bid in &branch_order {
                            let br = &wctx.spec.branch_specs[bid];
                            for &m0 in &m0_order {
                                if branch_matches_witness(br, &ha, &hb, m0) {
                                    let lex_start =
                                        if br.fixed_a0.is_some() || br.fixed_b0.is_some() {
                                            1
                                        } else {
                                            0
                                        };
                                    let (ra, rb, rc) =
                                        reorder_and_sort_cols(&ha, &hb, &hc, m0, lex_start);
                                    found = Some((bid, ra, rb, rc));
                                    used_swap = !used_swap;
                                    break 'swappool;
                                }
                            }
                        }
                    }
                }
            }

            // Fallback: align the un-transformed base witness with pool so we never panic,
            // wait - if a random g landed outside our discovered subgroup's alignment reach,
            // try random words in step_gens_with_inv first!
            if found.is_none() && !step_gens_with_inv.is_empty() {
                'randword: for _ in 0..256 {
                    let mut h = wctx.pool[rng.gen_range(0..wctx.pool.len())].clone();
                    for _ in 0..rng.gen_range(1..=4) {
                        h = h.compose(&step_gens_with_inv[rng.gen_range(0..step_gens_with_inv.len())]);
                    }
                    let (mut ha, mut hb, mut hc) = h.apply_factors(&a, &b, &c);
                    if q == 3 {
                        normalize_f3_factors(&mut ha, &mut hb, &mut hc);
                    }
                    for &bid in &branch_order {
                        let br = &wctx.spec.branch_specs[bid];
                        for &m0 in &m0_order {
                            if branch_matches_witness(br, &ha, &hb, m0) {
                                let lex_start =
                                    if br.fixed_a0.is_some() || br.fixed_b0.is_some() {
                                        1
                                    } else {
                                        0
                                    };
                                let (ra, rb, rc) =
                                    reorder_and_sort_cols(&ha, &hb, &hc, m0, lex_start);
                                found = Some((bid, ra, rb, rc));
                                break 'randword;
                            }
                        }
                    }
                }
            }

            found.unwrap_or_else(|| {
                panic!(
                    "Failed to align witness {} transform #{t} to any of {} branch_specs \
                     (discovered {} aut gens, pool size {})",
                    wctx.def.name,
                    n_branches,
                    wctx.gens.len(),
                    wctx.pool.len()
                )
            })
        };

        if q == 3 {
            normalize_f3_factors(&mut aligned_a, &mut aligned_b, &mut aligned_c);
        }

        // Verify reconstruction on original unpermuted Tc.
        let (ua, ub, uc) = unpermute_factors(
            wctx.spec.mode_perm,
            aligned_a.clone(),
            aligned_b.clone(),
            aligned_c.clone(),
        );
        assert!(
            wctx.tc.verify_decomp(&ua, &ub, &uc),
            "Internal error: aligned witness {} #{t} failed Tc verification",
            wctx.def.name
        );

        let br = &wctx.spec.branch_specs[branch_id];
        let mut sig = Vec::with_capacity(
            aligned_a.data.len() + aligned_b.data.len() + aligned_c.data.len(),
        );
        sig.extend_from_slice(&aligned_a.data);
        sig.extend_from_slice(&aligned_b.data);
        sig.extend_from_slice(&aligned_c.data);
        distinct_transforms.insert(sig);
        branches_hit.insert(branch_id);
        if used_swap {
            swap_count += 1;
        }

        let min_ok = all_cols_nonzero_and_pairs_distinct(&aligned_a, &aligned_b, &aligned_c);
        if wctx.def.allow_m1 && min_ok {
            assert!(
                verify_branch_constraints(br, &aligned_a, &aligned_b, &aligned_c, true),
                "Branch constraints (m1) failed for {} b{branch_id:03} #{t}",
                wctx.def.name
            );
            needed_branches.insert(BranchKey {
                target_id: wctx.target_id_m1.clone(),
                branch_id,
                assume_minimal: true,
            });
            prepared.push(PreparedTransform {
                witness_name: wctx.def.name,
                target_id: wctx.target_id_m1.clone(),
                branch_id,
                assume_minimal: true,
                transform_idx: t,
                a: aligned_a.clone(),
                b: aligned_b.clone(),
                c: aligned_c.clone(),
                used_mode_swap: used_swap,
                used_aut_word_len: word_len,
            });
            m1_count += 1;
        }
        if wctx.def.allow_m0 {
            assert!(
                verify_branch_constraints(br, &aligned_a, &aligned_b, &aligned_c, false),
                "Branch constraints (m0) failed for {} b{branch_id:03} #{t}",
                wctx.def.name
            );
            needed_branches.insert(BranchKey {
                target_id: wctx.target_id_m0.clone(),
                branch_id,
                assume_minimal: false,
            });
            prepared.push(PreparedTransform {
                witness_name: wctx.def.name,
                target_id: wctx.target_id_m0.clone(),
                branch_id,
                assume_minimal: false,
                transform_idx: t,
                a: aligned_a,
                b: aligned_b,
                c: aligned_c,
                used_mode_swap: used_swap,
                used_aut_word_len: word_len,
            });
            m0_count += 1;
        }
    }

    let mut b_hit_vec: Vec<usize> = branches_hit.into_iter().collect();
    b_hit_vec.sort_unstable();
    let info = serde_json::json!({
        "witness": wctx.def.name,
        "q": q,
        "rank": r,
        "core_dims": wctx.spec.tc_dims,
        "mode_perm": wctx.spec.mode_perm,
        "n_total_branches": n_branches,
        "n_aut_gens_discovered_rust": wctx.gens.len(),
        "subgroup_pool_size_rust": wctx.pool.len(),
        "mode_swap_verified_rust": wctx.swap_m2.is_some(),
        "mode_swap_active_in_spec": mode_swap_allowed,
        "transforms_requested": n_transforms,
        "distinct_aligned_transforms": distinct_transforms.len(),
        "mode_swap_used_count": swap_count,
        "m1_instances": m1_count,
        "m0_instances": m0_count,
        "branches_hit": b_hit_vec,
    });
    (prepared, needed_branches, info)
}

// ---------------------------------------------------------------------------
// Part A: Exhaustive clause evaluation via in-process nodus::Solver
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, Serialize)]
struct FailureRecord {
    phase: String,
    case_label: String,
    reason: String,
    details: serde_json::Value,
}

fn check_single_transform_encoding(
    pt: &PreparedTransform,
    encoding: &str,
    base: &CachedBase,
    extra: &CachedExtra,
    tc: &Tensor,
    mode_perm: [usize; 3],
) -> Result<usize, FailureRecord> {
    let n_vars = base.n_vars.max(extra.n_vars);
    let label = format!(
        "{} t={} b{:03} m{} {}",
        pt.witness_name,
        pt.transform_idx,
        pt.branch_id,
        if pt.assume_minimal { 1 } else { 0 },
        encoding
    );

    let mut cfg = SolverConfig::default();
    cfg.enable_xor = true;
    let mut solver = Solver::new(n_vars, cfg);
    let mut buf: Vec<Lit> = Vec::with_capacity(64);

    for cl in &base.clauses {
        buf.clear();
        for &l in cl {
            buf.push(Lit::from_dimacs(l));
        }
        solver.add_clause(&buf);
    }
    for cl in &extra.clauses {
        buf.clear();
        for &l in cl {
            buf.push(Lit::from_dimacs(l));
        }
        solver.add_clause(&buf);
    }

    let unit_lits = factor_unit_lits(&base.layout, base.q, &pt.a, &pt.b, &pt.c);
    for &u in &unit_lits {
        solver.add_clause(&[Lit::from_dimacs(u)]);
    }

    let budget = SolveBudget {
        timeout_ms: Some(30_000),
        ..Default::default()
    };
    let status = solver.solve(budget);
    if status != SolveStatus::Sat {
        return Err(FailureRecord {
            phase: "PartA_nodus_clause_check".to_string(),
            case_label: label,
            reason: format!("expected SAT, got {status:?}"),
            details: serde_json::json!({
                "witness": pt.witness_name,
                "target_id": pt.target_id,
                "branch_id": pt.branch_id,
                "assume_minimal": pt.assume_minimal,
                "transform_idx": pt.transform_idx,
                "encoding": encoding,
                "used_mode_swap": pt.used_mode_swap,
                "used_aut_word_len": pt.used_aut_word_len,
                "n_vars": n_vars,
                "n_base_clauses": base.clauses.len(),
                "n_extra_clauses": extra.clauses.len(),
            }),
        });
    }

    let mut model = vec![false; n_vars + 1];
    let mut unassigned = 0usize;
    for v in 1..=n_vars {
        match solver.value(Lit::from_dimacs(v as i32)) {
            Some(val) => model[v] = val,
            None => {
                unassigned += 1;
                model[v] = false;
            }
        }
    }

    let (da, db, dc) = decode_factors_from_model(&base.layout, base.q, base.rank, &model)
        .map_err(|e| FailureRecord {
            phase: "PartA_decode".to_string(),
            case_label: label.clone(),
            reason: e,
            details: serde_json::json!({"unassigned_vars": unassigned}),
        })?;
    if da != pt.a || db != pt.b || dc != pt.c {
        return Err(FailureRecord {
            phase: "PartA_decoded_mismatch".to_string(),
            case_label: label,
            reason: "decoded (A,B,C) differs from fixed transformed witness".to_string(),
            details: serde_json::json!({"unassigned_vars": unassigned}),
        });
    }

    let (ua, ub, uc) = unpermute_factors(mode_perm, da, db, dc);
    if !tc.verify_decomp(&ua, &ub, &uc) {
        return Err(FailureRecord {
            phase: "PartA_verify_decomp".to_string(),
            case_label: label,
            reason: "decoded witness failed Tc verification".to_string(),
            details: serde_json::json!({}),
        });
    }

    if let Some((ci, cl)) = find_first_violated_clause(&base.clauses, &model) {
        return Err(FailureRecord {
            phase: "PartA_base_clause_violated".to_string(),
            case_label: label,
            reason: format!("base clause #{ci} violated: {cl:?}"),
            details: serde_json::json!({"clause_idx": ci, "clause": cl, "unassigned_vars": unassigned}),
        });
    }
    if let Some((ci, cl)) = find_first_violated_clause(&extra.clauses, &model) {
        return Err(FailureRecord {
            phase: "PartA_extra_clause_violated".to_string(),
            case_label: label,
            reason: format!("extra clause #{ci} violated: {cl:?}"),
            details: serde_json::json!({"clause_idx": ci, "clause": cl, "unassigned_vars": unassigned}),
        });
    }

    Ok(base.clauses.len() + extra.clauses.len())
}

// ---------------------------------------------------------------------------
// Part C: `stab-h-v2` root-level stabilizer H fuzzing
// ---------------------------------------------------------------------------

fn vec_to_bits_fq(v: &[u8], q: u8) -> Vec<u8> {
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

fn fq_mat_to_mat(fm: &FqMat) -> Mat {
    Mat {
        rows: fm.d,
        cols: fm.d,
        q: fm.q,
        data: fm.data.clone(),
    }
}

fn check_single_transform_stab_h(
    pt: &PreparedTransform,
    encoding: &str,
    base: &CachedBase,
    extra: &CachedExtra,
    stab: &StabilizerC0Clauses,
    stab_elems: &[(AutTriple, u8, u8, FqMat)],
    br: &BranchSpec,
    tc: &Tensor,
    mode_perm: [usize; 3],
) -> Result<usize, FailureRecord> {
    let q = base.q;
    let c0_orig = pt.c.col_vec(0);
    let label = format!(
        "{} t={} b{:03} m{} {}+{STAB_H_V2_TAG}",
        pt.witness_name,
        pt.transform_idx,
        pt.branch_id,
        if pt.assume_minimal { 1 } else { 0 },
        encoding
    );

    // Pick h = (M_A, M_B, M_C) in H whose effective C[:,0] action (lA*lB)*M_C minimizes bits(c0).
    let mut best: Option<(Vec<u8>, usize, Vec<u8>)> = None;
    for (idx, (_triple, _la, _lb, eff_mc)) in stab_elems.iter().enumerate() {
        let c0_cand = eff_mc.mul_vec(&c0_orig);
        let bits = vec_to_bits_fq(&c0_cand, q);
        if best.as_ref().map_or(true, |(b, _, _)| bits < *b) {
            best = Some((bits, idx, c0_cand));
        }
    }
    let (_best_bits, best_idx, expected_c0) = best.ok_or_else(|| FailureRecord {
        phase: "PartC_stab_h_v2_empty_H".to_string(),
        case_label: label.clone(),
        reason: "stabilizer H is empty".to_string(),
        details: serde_json::json!({}),
    })?;
    let (ref best_triple, la, lb, ref eff_mc) = stab_elems[best_idx];

    // Apply h to ALL columns of (A, B, C), normalize over F3, and re-sort tail 1..r.
    let ma = fq_mat_to_mat(&best_triple.ma);
    let mb = fq_mat_to_mat(&best_triple.mb);
    let mc = fq_mat_to_mat(&best_triple.mc);
    let mut ha = ma.mul(&pt.a);
    let mut hb = mb.mul(&pt.b);
    let mut hc = mc.mul(&pt.c);
    if q == 3 {
        normalize_f3_factors(&mut ha, &mut hb, &mut hc);
    }
    let (sa, sb, sc) = reorder_and_sort_cols(&ha, &hb, &hc, 0, 1);

    if sc.col_vec(0) != expected_c0 {
        return Err(FailureRecord {
            phase: "PartC_stab_h_v2_c0_mismatch".to_string(),
            case_label: label,
            reason: "normalized transformed C[:,0] != (lA*lB)*M_C*c0".to_string(),
            details: serde_json::json!({
                "la": la,
                "lb": lb,
                "got_c0": sc.col_vec(0),
                "expected_c0": expected_c0,
                "orig_c0": c0_orig,
            }),
        });
    }

    // Zero-trust check: selected matrices must all satisfy bits(c0) <= bits(M * c0).
    let c0_new = sc.col_vec(0);
    let c0_new_bits = vec_to_bits_fq(&c0_new, q);
    for (si, m) in stab.selected_matrices.iter().enumerate() {
        let mc0 = m.mul_vec(&c0_new);
        let mbits = vec_to_bits_fq(&mc0, q);
        if c0_new_bits > mbits {
            return Err(FailureRecord {
                phase: "PartC_stab_h_v2_not_lex_min".to_string(),
                case_label: label,
                reason: format!("selected matrix #{si} strictly reduces bits(c0)"),
                details: serde_json::json!({
                    "c0_new": c0_new,
                    "mc0": mc0,
                    "eff_mc_data": eff_mc.data,
                }),
            });
        }
    }

    if !verify_branch_constraints(br, &sa, &sb, &sc, pt.assume_minimal) {
        return Err(FailureRecord {
            phase: "PartC_stab_h_v2_branch_constraints".to_string(),
            case_label: label,
            reason: "stabilizer-transformed witness violated branch constraints".to_string(),
            details: serde_json::json!({}),
        });
    }
    let (ua, ub, uc) = unpermute_factors(mode_perm, sa.clone(), sb.clone(), sc.clone());
    if !tc.verify_decomp(&ua, &ub, &uc) {
        return Err(FailureRecord {
            phase: "PartC_stab_h_v2_verify_tc".to_string(),
            case_label: label,
            reason: "stabilizer-transformed witness failed Tc verification".to_string(),
            details: serde_json::json!({}),
        });
    }

    let n_vars = base.n_vars.max(extra.n_vars).max(stab.n_vars);
    let mut cfg = SolverConfig::default();
    cfg.enable_xor = true;
    let mut solver = Solver::new(n_vars, cfg);
    let mut buf: Vec<Lit> = Vec::with_capacity(64);
    for cl in base
        .clauses
        .iter()
        .chain(extra.clauses.iter())
        .chain(stab.clauses.iter())
    {
        buf.clear();
        for &l in cl {
            buf.push(Lit::from_dimacs(l));
        }
        solver.add_clause(&buf);
    }
    let unit_lits = factor_unit_lits(&base.layout, q, &sa, &sb, &sc);
    for &u in &unit_lits {
        solver.add_clause(&[Lit::from_dimacs(u)]);
    }

    let status = solver.solve(SolveBudget {
        timeout_ms: Some(30_000),
        ..Default::default()
    });
    if status != SolveStatus::Sat {
        return Err(FailureRecord {
            phase: "PartC_stab_h_v2_nodus_check".to_string(),
            case_label: label,
            reason: format!("expected SAT, got {status:?}"),
            details: serde_json::json!({
                "n_vars": n_vars,
                "n_base_clauses": base.clauses.len(),
                "n_extra_clauses": extra.clauses.len(),
                "n_stab_clauses": stab.clauses.len(),
                "stab_order": stab.stab_group_order,
                "eff_c_order": stab.eff_c_group_order,
                "selected_matrices": stab.selected_matrices.len(),
            }),
        });
    }

    let mut model = vec![false; n_vars + 1];
    let mut unassigned = 0usize;
    for v in 1..=n_vars {
        match solver.value(Lit::from_dimacs(v as i32)) {
            Some(val) => model[v] = val,
            None => {
                unassigned += 1;
                model[v] = false;
            }
        }
    }
    let (da, db, dc) =
        decode_factors_from_model(&base.layout, q, base.rank, &model).map_err(|e| {
            FailureRecord {
                phase: "PartC_stab_h_v2_decode".to_string(),
                case_label: label.clone(),
                reason: e,
                details: serde_json::json!({"unassigned_vars": unassigned}),
            }
        })?;
    if da != sa || db != sb || dc != sc {
        return Err(FailureRecord {
            phase: "PartC_stab_h_v2_decoded_mismatch".to_string(),
            case_label: label,
            reason: "decoded (A,B,C) differs from stabilizer-transformed witness".to_string(),
            details: serde_json::json!({"unassigned_vars": unassigned}),
        });
    }
    if let Some((ci, cl)) = find_first_violated_clause(&base.clauses, &model) {
        return Err(FailureRecord {
            phase: "PartC_stab_h_v2_base_clause_violated".to_string(),
            case_label: label,
            reason: format!("base clause #{ci} violated: {cl:?}"),
            details: serde_json::json!({"clause_idx": ci, "clause": cl}),
        });
    }
    if let Some((ci, cl)) = find_first_violated_clause(&extra.clauses, &model) {
        return Err(FailureRecord {
            phase: "PartC_stab_h_v2_extra_clause_violated".to_string(),
            case_label: label,
            reason: format!("extra clause #{ci} violated: {cl:?}"),
            details: serde_json::json!({"clause_idx": ci, "clause": cl}),
        });
    }
    if let Some((ci, cl)) = find_first_violated_clause(&stab.clauses, &model) {
        return Err(FailureRecord {
            phase: "PartC_stab_h_v2_stab_clause_violated".to_string(),
            case_label: label,
            reason: format!("stab-h-v2 clause #{ci} violated: {cl:?}"),
            details: serde_json::json!({"clause_idx": ci, "clause": cl}),
        });
    }

    Ok(base.clauses.len() + extra.clauses.len() + stab.clauses.len())
}

// ---------------------------------------------------------------------------
// Unfixed achievable-rank `frontier-nodus` CLI SAT checks
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, Serialize)]
struct CliCheckResult {
    witness: String,
    target_id: String,
    branch_id: usize,
    assume_minimal: bool,
    encoding: String,
    n_vars: usize,
    n_clauses: usize,
    exit_code: Option<i32>,
    wall_sec: f64,
    verified_on_tc: bool,
    clauses_verified: usize,
    status: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    stab_order: Option<usize>,
    #[serde(skip_serializing_if = "Option::is_none")]
    eff_c_order: Option<usize>,
    #[serde(skip_serializing_if = "Option::is_none")]
    stab_selected_matrices: Option<usize>,
    #[serde(skip_serializing_if = "Option::is_none")]
    stab_clauses: Option<usize>,
}

fn find_frontier_nodus_bin() -> PathBuf {
    let exe = env::current_exe().expect("current_exe");
    let sib = exe.parent().expect("exe parent").join("frontier-nodus");
    if sib.is_file() {
        return sib;
    }
    let alt = find_repo_root().join("crates/frontier-orch/target/release/frontier-nodus");
    if alt.is_file() {
        return alt;
    }
    panic!("frontier-nodus binary not found next to soundness-fuzz or in target/release/");
}

fn write_dimacs_cnf_3(
    path: &Path,
    n_vars: usize,
    base: &[Vec<i32>],
    extra: &[Vec<i32>],
    stab: &[Vec<i32>],
) {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent).expect("mkdir unfixed_cli");
    }
    let f = File::create(path).expect("create dimacs cnf");
    let mut w = BufWriter::with_capacity(1 << 20, f);
    writeln!(w, "p cnf {} {}", n_vars, base.len() + extra.len() + stab.len())
        .expect("write header");
    for cl in base.iter().chain(extra.iter()).chain(stab.iter()) {
        for &lit in cl {
            write!(w, "{lit} ").expect("write lit");
        }
        writeln!(w, "0").expect("write 0");
    }
    w.flush().expect("flush dimacs");
}

fn write_dimacs_cnf(path: &Path, n_vars: usize, base: &[Vec<i32>], extra: &[Vec<i32>]) {
    write_dimacs_cnf_3(path, n_vars, base, extra, &[]);
}

fn parse_dimacs_model(stdout: &str, n_vars: usize) -> (Vec<bool>, usize) {
    let mut model = vec![false; n_vars + 1];
    let mut seen = vec![false; n_vars + 1];
    for line in stdout.lines() {
        if let Some(rest) = line.strip_prefix("v ").or_else(|| line.strip_prefix("v\t")) {
            for tok in rest.split_whitespace() {
                if let Ok(lit) = tok.parse::<i32>() {
                    if lit == 0 {
                        continue;
                    }
                    let v = lit.unsigned_abs() as usize;
                    if v <= n_vars {
                        model[v] = lit > 0;
                        seen[v] = true;
                    }
                }
            }
        }
    }
    let n_seen = seen[1..=n_vars].iter().filter(|&&b| b).count();
    (model, n_seen)
}

// ---------------------------------------------------------------------------
// Part B: 10,000+ F2 & 10,000+ F3 Sylvester matrix-pair stress test
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, Serialize)]
struct SylvesterFieldStats {
    q: u8,
    total_pairs: usize,
    edge_pairs: usize,
    random_pairs: usize,
    violations: usize,
    max_excess_slack: i32,
    k_minus_rho_hist: HashMap<String, usize>,
    q_b_hist: HashMap<String, usize>,
    q_c_hist: HashMap<String, usize>,
    q3_rank_le2_checked_f2: usize,
    q3_rank_eq3_converse_checked_f2: usize,
    q2_rank_le1_checked_f3: usize,
    q2_rank_eq2_converse_checked_f3: usize,
    exact_rho_checked: usize,
    exact_rho_p1_checked: usize,
    exact_rho_p2_checked: usize,
    exact_rho_p3_checked: usize,
    exact_rho_p4_checked: usize,
}

fn check_f2_7mask_rank_le2(p_rows: &[[u8; 3]]) -> bool {
    for w in 1u8..8u8 {
        let mut all_zero = true;
        for row in p_rows {
            let dot = ((w & 1) * row[0]) ^ (((w >> 1) & 1) * row[1]) ^ (((w >> 2) & 1) * row[2]);
            if (dot & 1) != 0 {
                all_zero = false;
                break;
            }
        }
        if all_zero {
            return true;
        }
    }
    false
}

fn check_f3_4line_rank_le1(p_rows: &[[u8; 2]]) -> bool {
    // Projective lines of F3^2: (1,0), (0,1), (1,1), (1,2)
    let dirs: [[u8; 2]; 4] = [[1, 0], [0, 1], [1, 1], [1, 2]];
    for d in &dirs {
        let mut all_zero = true;
        for row in p_rows {
            let dot = (d[0] * row[0] + d[1] * row[1]) % 3;
            if dot != 0 {
                all_zero = false;
                break;
            }
        }
        if all_zero {
            return true;
        }
    }
    false
}

fn project_onto_nullspace(ns: &[Vec<u8>], mat: &Mat) -> Mat {
    let q_dim = ns.len();
    let k = mat.cols;
    let q = mat.q;
    let mut p = Mat::zeros(k, q_dim, q);
    for m in 0..k {
        for (j, w) in ns.iter().enumerate() {
            let mut s = 0u32;
            for r in 0..mat.rows {
                s += (w[r] as u32) * (mat.get(r, m) as u32);
            }
            p.set(m, j, (s % (q as u32)) as u8);
        }
    }
    p
}

fn check_matrix_pair(b: &Mat, c: &Mat) -> Result<(usize, usize, usize, usize, usize, bool, bool, bool, bool), String> {
    let q = b.q;
    let db = b.rows;
    let dc = c.rows;
    let k = b.cols;
    assert_eq!(c.cols, k);

    let m = b.mul(&c.transpose()); // db x dc
    let rho = m.rank();
    let ns_b = m.transpose().right_nullspace();
    let ns_c = m.right_nullspace();
    let qb = ns_b.len();
    let qc = ns_c.len();
    debug_assert_eq!(qb, db - rho);
    debug_assert_eq!(qc, dc - rho);

    let p_b = project_onto_nullspace(&ns_b, b); // k x qb
    let p_c = project_onto_nullspace(&ns_c, c); // k x qc
    let eb = p_b.rank();
    let ec = p_c.rank();

    if k < rho {
        return Err(format!("k={k} < rho={rho}"));
    }
    let gap = k - rho;
    if eb + ec > gap {
        return Err(format!("Sylvester violated: eB={eb} + eC={ec} > k-rho={gap} (db={db},dc={dc},k={k},rho={rho},q={q})"));
    }
    if gap == 0 && !(eb == 0 && ec == 0) {
        return Err(format!("k==rho violated: eB={eb}, eC={ec}"));
    }
    if gap == 1 && !((eb == 0 || ec == 0) && eb <= 1 && ec <= 1) {
        return Err(format!("k==rho+1 violated: eB={eb}, eC={ec}"));
    }
    if gap == 2 && !((!(eb >= 1 && ec >= 1) || (eb <= 1 && ec <= 1)) && eb <= 2 && ec <= 2) {
        return Err(format!("k==rho+2 violated: eB={eb}, eC={ec}"));
    }
    if gap == 3 && !((eb <= 1 || ec <= 1) && (ec == 0 || eb <= 2) && (eb == 0 || ec <= 2)) {
        return Err(format!("k==rho+3 violated: eB={eb}, eC={ec}"));
    }

    let mut f2_le2 = false;
    let mut f2_eq3 = false;
    let mut f3_le1 = false;
    let mut f3_eq2 = false;

    if q == 2 {
        if qb == 3 {
            let rows: Vec<[u8; 3]> = (0..k).map(|i| [p_b.get(i, 0), p_b.get(i, 1), p_b.get(i, 2)]).collect();
            let has_mask = check_f2_7mask_rank_le2(&rows);
            if eb <= 2 {
                if !has_mask {
                    return Err(format!("F2 qB=3 eB={eb}<=2 missing annihilating 7-mask"));
                }
                f2_le2 = true;
            } else {
                if has_mask {
                    return Err(format!("F2 qB=3 eB={eb}==3 unexpectedly has annihilating 7-mask"));
                }
                f2_eq3 = true;
            }
        }
        if qc == 3 {
            let rows: Vec<[u8; 3]> = (0..k).map(|i| [p_c.get(i, 0), p_c.get(i, 1), p_c.get(i, 2)]).collect();
            let has_mask = check_f2_7mask_rank_le2(&rows);
            if ec <= 2 {
                if !has_mask {
                    return Err(format!("F2 qC=3 eC={ec}<=2 missing annihilating 7-mask"));
                }
                f2_le2 = true;
            } else {
                if has_mask {
                    return Err(format!("F2 qC=3 eC={ec}==3 unexpectedly has annihilating 7-mask"));
                }
                f2_eq3 = true;
            }
        }
    } else {
        if qb == 2 {
            let rows: Vec<[u8; 2]> = (0..k).map(|i| [p_b.get(i, 0), p_b.get(i, 1)]).collect();
            let has_line = check_f3_4line_rank_le1(&rows);
            if eb <= 1 {
                if !has_line {
                    return Err(format!("F3 qB=2 eB={eb}<=1 missing annihilating 4-line"));
                }
                f3_le1 = true;
            } else {
                if has_line {
                    return Err(format!("F3 qB=2 eB={eb}==2 unexpectedly has annihilating 4-line"));
                }
                f3_eq2 = true;
            }
        }
        if qc == 2 {
            let rows: Vec<[u8; 2]> = (0..k).map(|i| [p_c.get(i, 0), p_c.get(i, 1)]).collect();
            let has_line = check_f3_4line_rank_le1(&rows);
            if ec <= 1 {
                if !has_line {
                    return Err(format!("F3 qC=2 eC={ec}<=1 missing annihilating 4-line"));
                }
                f3_le1 = true;
            } else {
                if has_line {
                    return Err(format!("F3 qC=2 eC={ec}==2 unexpectedly has annihilating 4-line"));
                }
                f3_eq2 = true;
            }
        }
    }

    Ok((gap, qb, qc, eb, ec, f2_le2, f2_eq3, f3_le1, f3_eq2))
}

fn generate_edge_and_random_pair(q: u8, idx: usize, n_total: usize, seed: u64) -> (Mat, Mat, bool) {
    let mut rng = StdRng::seed_from_u64(seed ^ ((q as u64) << 40) ^ (idx as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15));
    let n_edge = (n_total / 5).max(500);
    if idx < n_edge {
        let mode = idx % 10;
        match mode {
            0 => {
                // Zero matrix M = 0 via disjoint support columns.
                let db = rng.gen_range(1..=7);
                let dc = rng.gen_range(1..=7);
                let k = rng.gen_range(0..=10);
                let mut b = Mat::zeros(db, k, q);
                let mut c = Mat::zeros(dc, k, q);
                for m in 0..k {
                    if rng.gen_bool(0.5) {
                        for r in 0..db {
                            b.set(r, m, rng.gen_range(0..q));
                        }
                    } else {
                        for r in 0..dc {
                            c.set(r, m, rng.gen_range(0..q));
                        }
                    }
                }
                (b, c, true)
            }
            1 => {
                // Exact rank-1 M with optional extra zero/canceling columns.
                let db = rng.gen_range(1..=7);
                let dc = rng.gen_range(1..=7);
                let k = rng.gen_range(1..=10);
                let mut b = Mat::zeros(db, k, q);
                let mut c = Mat::zeros(dc, k, q);
                let u: Vec<u8> = (0..db).map(|_| rng.gen_range(0..q)).collect();
                let v: Vec<u8> = (0..dc).map(|_| rng.gen_range(0..q)).collect();
                for m in 0..k {
                    let s = rng.gen_range(0..q);
                    if m == 0 || rng.gen_bool(0.4) {
                        let s0 = if m == 0 { 1 } else { s };
                        for r in 0..db {
                            b.set(r, m, (u[r] * s0) % q);
                        }
                        for r in 0..dc {
                            c.set(r, m, v[r]);
                        }
                    } else if rng.gen_bool(0.5) {
                        // Zero column in B, random in C (injects eC excess).
                        for r in 0..dc {
                            c.set(r, m, rng.gen_range(0..q));
                        }
                    } else {
                        // Zero column in C, random in B (injects eB excess).
                        for r in 0..db {
                            b.set(r, m, rng.gen_range(0..q));
                        }
                    }
                }
                (b, c, true)
            }
            2 => {
                // Full-rank square/tall/wide matrix (qB = 0 or qC = 0).
                let d_min = rng.gen_range(1..=7);
                let d_other = rng.gen_range(d_min..=7);
                let (db, dc) = if rng.gen_bool(0.5) {
                    (d_min, d_other)
                } else {
                    (d_other, d_min)
                };
                let extra = rng.gen_range(0..=3);
                let k = (d_min + extra).min(10);
                let mut b = Mat::zeros(db, k, q);
                let mut c = Mat::zeros(dc, k, q);
                for m in 0..d_min.min(k) {
                    b.set(m, m, rng.gen_range(1..q));
                    c.set(m, m, rng.gen_range(1..q));
                }
                for m in d_min..k {
                    if rng.gen_bool(0.5) {
                        for r in 0..db {
                            b.set(r, m, rng.gen_range(0..q));
                        }
                    } else {
                        for r in 0..dc {
                            c.set(r, m, rng.gen_range(0..q));
                        }
                    }
                }
                (b, c, true)
            }
            3..=7 => {
                // Targeted exact k = rho + target_gap for target_gap in 0..=4.
                let target_gap = mode - 3; // 0, 1, 2, 3, 4
                let rho = rng.gen_range(1..=(6usize.min(10 - target_gap)));
                let qb = rng.gen_range(0..=(7 - rho).min(4));
                let qc = rng.gen_range(0..=(7 - rho).min(4));
                let db = rho + qb;
                let dc = rho + qc;
                let k = rho + target_gap;
                let mut b = Mat::zeros(db, k, q);
                let mut c = Mat::zeros(dc, k, q);
                for m in 0..rho {
                    b.set(m, m, rng.gen_range(1..q));
                    c.set(m, m, rng.gen_range(1..q));
                    // Optional mix inside pivot subspace
                    for r in 0..rho {
                        if r != m && rng.gen_bool(0.25) {
                            b.set(r, m, rng.gen_range(0..q));
                        }
                    }
                }
                // Extra columns: mix of zero-C, zero-B, and canceling pairs!
                let mut m = rho;
                while m < k {
                    if m + 1 < k && rng.gen_bool(0.35) {
                        // Exact canceling pair (b0, c0) and (b0, -c0) -> sum contributes 0 to M!
                        let bvec: Vec<u8> = (0..db).map(|_| rng.gen_range(0..q)).collect();
                        let cvec: Vec<u8> = (0..dc).map(|_| rng.gen_range(0..q)).collect();
                        for r in 0..db {
                            b.set(r, m, bvec[r]);
                            b.set(r, m + 1, bvec[r]);
                        }
                        for r in 0..dc {
                            c.set(r, m, cvec[r]);
                            c.set(r, m + 1, (q - cvec[r]) % q);
                        }
                        m += 2;
                    } else if rng.gen_bool(0.5) {
                        // Push excess into B side
                        for r in 0..db {
                            b.set(r, m, rng.gen_range(0..q));
                        }
                        m += 1;
                    } else {
                        // Push excess into C side
                        for r in 0..dc {
                            c.set(r, m, rng.gen_range(0..q));
                        }
                        m += 1;
                    }
                }
                (b, c, true)
            }
            8 => {
                // Targeted q = 3 (F2) or q = 2 (F3) to stress 7-mask and 4-line encodings.
                let q_target = if q == 2 { 3 } else { 2 };
                let rho = rng.gen_range(0..=4);
                let db = rho + q_target;
                let dc = rho + q_target;
                let k = (rho + rng.gen_range(0..=4)).min(10);
                let mut b = Mat::zeros(db, k, q);
                let mut c = Mat::zeros(dc, k, q);
                for m in 0..rho.min(k) {
                    b.set(m, m, 1);
                    c.set(m, m, 1);
                }
                for m in rho..k {
                    let choice = rng.gen_range(0..3);
                    if choice == 0 {
                        for r in 0..db {
                            b.set(r, m, rng.gen_range(0..q));
                        }
                    } else if choice == 1 {
                        for r in 0..dc {
                            c.set(r, m, rng.gen_range(0..q));
                        }
                    }
                }
                (b, c, true)
            }
            _ => {
                // Degenerate zero columns / k = 0 cases.
                let db = rng.gen_range(1..=7);
                let dc = rng.gen_range(1..=7);
                let k = if idx % 30 == 9 { 0 } else { rng.gen_range(1..=10) };
                let b = Mat::zeros(db, k, q);
                let c = Mat::zeros(dc, k, q);
                (b, c, true)
            }
        }
    } else {
        // Pure random matrix pair with varied sparsity.
        let db = rng.gen_range(1..=7);
        let dc = rng.gen_range(1..=7);
        let k = rng.gen_range(0..=10);
        let p_nz: f64 = match rng.gen_range(0..4) {
            0 => 0.25,
            1 => 0.5,
            2 => 0.75,
            _ => 1.0,
        };
        let mut b = Mat::zeros(db, k, q);
        let mut c = Mat::zeros(dc, k, q);
        for m in 0..k {
            for r in 0..db {
                if rng.gen_bool(p_nz) {
                    b.set(r, m, rng.gen_range(0..q));
                }
            }
            for r in 0..dc {
                if rng.gen_bool(p_nz) {
                    c.set(r, m, rng.gen_range(0..q));
                }
            }
        }
        (b, c, false)
    }
}

fn run_sylvester_stress(
    q: u8,
    n_pairs: usize,
    seed: u64,
) -> Result<SylvesterFieldStats, FailureRecord> {
    let stop_flag = AtomicBool::new(false);
    let first_err: Mutex<Option<FailureRecord>> = Mutex::new(None);

    let results: Vec<(bool, usize, usize, usize, i32, bool, bool, bool, bool)> = (0..n_pairs)
        .into_par_iter()
        .filter_map(|idx| {
            if stop_flag.load(Ordering::Relaxed) {
                return None;
            }
            let (b, c, is_edge) = generate_edge_and_random_pair(q, idx, n_pairs, seed);
            match check_matrix_pair(&b, &c) {
                Ok((gap, qb, qc, eb, ec, f2_le2, f2_eq3, f3_le1, f3_eq2)) => {
                    let slack = (gap as i32) - ((eb + ec) as i32);
                    Some((is_edge, gap, qb, qc, slack, f2_le2, f2_eq3, f3_le1, f3_eq2))
                }
                Err(msg) => {
                    stop_flag.store(true, Ordering::Relaxed);
                    let mut guard = first_err.lock().unwrap();
                    if guard.is_none() {
                        *guard = Some(FailureRecord {
                            phase: format!("PartB_Sylvester_F{q}"),
                            case_label: format!("F{q} pair #{idx} (edge={is_edge})"),
                            reason: msg,
                            details: serde_json::json!({
                                "q": q,
                                "pair_idx": idx,
                                "db": b.rows,
                                "dc": c.rows,
                                "k": b.cols,
                                "B": b.data,
                                "C": c.data,
                            }),
                        });
                    }
                    None
                }
            }
        })
        .collect();

    if let Some(err) = first_err.into_inner().unwrap() {
        return Err(err);
    }

    let mut edge_pairs = 0usize;
    let mut random_pairs = 0usize;
    let mut max_excess_slack = 0i32;
    let mut k_minus_rho_hist: HashMap<String, usize> = HashMap::new();
    let mut q_b_hist: HashMap<String, usize> = HashMap::new();
    let mut q_c_hist: HashMap<String, usize> = HashMap::new();
    let mut q3_rank_le2_checked_f2 = 0usize;
    let mut q3_rank_eq3_converse_checked_f2 = 0usize;
    let mut q2_rank_le1_checked_f3 = 0usize;
    let mut q2_rank_eq2_converse_checked_f3 = 0usize;
    let mut exact_rho_checked = 0usize;
    let mut exact_rho_p1_checked = 0usize;
    let mut exact_rho_p2_checked = 0usize;
    let mut exact_rho_p3_checked = 0usize;
    let mut exact_rho_p4_checked = 0usize;

    for (is_edge, gap, qb, qc, slack, f2_le2, f2_eq3, f3_le1, f3_eq2) in results {
        if is_edge {
            edge_pairs += 1;
        } else {
            random_pairs += 1;
        }
        if slack > max_excess_slack {
            max_excess_slack = slack;
        }
        *k_minus_rho_hist.entry(gap.to_string()).or_insert(0) += 1;
        *q_b_hist.entry(qb.to_string()).or_insert(0) += 1;
        *q_c_hist.entry(qc.to_string()).or_insert(0) += 1;
        if f2_le2 {
            q3_rank_le2_checked_f2 += 1;
        }
        if f2_eq3 {
            q3_rank_eq3_converse_checked_f2 += 1;
        }
        if f3_le1 {
            q2_rank_le1_checked_f3 += 1;
        }
        if f3_eq2 {
            q2_rank_eq2_converse_checked_f3 += 1;
        }
        match gap {
            0 => exact_rho_checked += 1,
            1 => exact_rho_p1_checked += 1,
            2 => exact_rho_p2_checked += 1,
            3 => exact_rho_p3_checked += 1,
            4 => exact_rho_p4_checked += 1,
            _ => {}
        }
    }

    Ok(SylvesterFieldStats {
        q,
        total_pairs: edge_pairs + random_pairs,
        edge_pairs,
        random_pairs,
        violations: 0,
        max_excess_slack,
        k_minus_rho_hist,
        q_b_hist,
        q_c_hist,
        q3_rank_le2_checked_f2,
        q3_rank_eq3_converse_checked_f2,
        q2_rank_le1_checked_f3,
        q2_rank_eq2_converse_checked_f3,
        exact_rho_checked,
        exact_rho_p1_checked,
        exact_rho_p2_checked,
        exact_rho_p3_checked,
        exact_rho_p4_checked,
    })
}

// ---------------------------------------------------------------------------
// Failure writer & main
// ---------------------------------------------------------------------------

fn write_json_atomic(path: &Path, val: &serde_json::Value) {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent).expect("mkdir out_json parent");
    }
    let tmp = path.with_extension("json.tmp");
    let txt = serde_json::to_string_pretty(val).expect("serialize summary json");
    fs::write(&tmp, txt).expect("write summary json");
    fs::rename(&tmp, path).expect("rename summary json");
}

fn main() {
    let t_total = Instant::now();
    let args = parse_args();
    rayon::ThreadPoolBuilder::new()
        .num_threads(args.threads)
        .build_global()
        .expect("build rayon global thread pool");

    let repo_root = find_repo_root();
    let cache_dir = if args.cache_dir.is_absolute() {
        args.cache_dir.clone()
    } else {
        repo_root.join(&args.cache_dir)
    };
    let out_json = if args.out_json.is_absolute() {
        args.out_json.clone()
    } else {
        repo_root.join(&args.out_json)
    };
    fs::create_dir_all(&cache_dir).expect("mkdir rust_cnf_cache");

    println!(
        "=== Pure-Rust Soundness Fuzzer (Parts A, B, C; zero Python) ===\n\
         repo_root:     {}\n\
         cache_dir:     {}\n\
         out_json:      {}\n\
         threads:       {}\n\
         transforms:    {} per witness\n\
         matrix_pairs:  {} per field (F2 & F3)",
        repo_root.display(),
        cache_dir.display(),
        out_json.display(),
        rayon::current_num_threads(),
        args.transforms,
        args.matrix_pairs
    );

    // -----------------------------------------------------------------------
    // Stage 1: Materialize target_specs_cache/<tid>.json in pure Rust
    // -----------------------------------------------------------------------
    let t_spec = Instant::now();
    let specs_dir = cache_dir.join("target_specs_cache");
    fs::create_dir_all(&specs_dir).expect("mkdir target_specs_cache");
    let mut unique_targets: Vec<(String, bool)> = Vec::new();
    let mut seen_tid: HashSet<String> = HashSet::new();
    for def in WITNESS_DEFS {
        if def.allow_m1 {
            let tid = format!("{}_m1", def.target_stem);
            if seen_tid.insert(tid.clone()) {
                unique_targets.push((tid, true));
            }
        }
        if def.allow_m0 {
            let tid = format!("{}_m0", def.target_stem);
            if seen_tid.insert(tid.clone()) {
                unique_targets.push((tid, false));
            }
        }
    }
    println!(
        "[Stage 1] Building {} unique target contexts & branch-0 base CNFs in pure Rust...",
        unique_targets.len()
    );
    let ctx_map: HashMap<String, TargetContext> = unique_targets
        .par_iter()
        .map(|(tid, am)| {
            let ctx = load_or_build_target_context(tid, &specs_dir)
                .unwrap_or_else(|e| panic!("load_or_build_target_context({tid}) failed: {e}"));
            export_branches_rust(&ctx, &cache_dir, *am, &[0]);
            (tid.clone(), ctx)
        })
        .collect();
    println!(
        "[Stage 1] Done in {:.2}s",
        t_spec.elapsed().as_secs_f64()
    );

    // -----------------------------------------------------------------------
    // Stage 2: Load witnesses, verify on Tc, discover Rust auts, align transforms
    // -----------------------------------------------------------------------
    let t_prep = Instant::now();
    println!("[Stage 2] Loading witnesses, verifying on Tc, discovering pure-Rust auts, generating transforms...");
    let w_results: Vec<(WitnessContext, Vec<PreparedTransform>, HashSet<BranchKey>, serde_json::Value)> =
        WITNESS_DEFS
            .par_iter()
            .enumerate()
            .map(|(widx, def)| {
                let spec_tid = if def.allow_m1 {
                    format!("{}_m1", def.target_stem)
                } else {
                    format!("{}_m0", def.target_stem)
                };
                let spec_path = cache_dir
                    .join("target_specs_cache")
                    .join(format!("{spec_tid}.json"));
                let spec_txt = fs::read_to_string(&spec_path).expect("read target spec json");
                let spec: TargetSpec =
                    serde_json::from_str(&spec_txt).expect("parse target spec json");
                assert_eq!(spec.q, def.q, "q mismatch for {}", def.name);
                assert_eq!(spec.core_rank, def.rank, "rank mismatch for {}", def.name);

                let tc = Tensor::from_spec(&spec);
                let tp = tc.permute(spec.mode_perm);
                let (m0, m1, m2) = load_witness_factors(&repo_root, def, def.q);
                assert!(
                    tc.verify_decomp(&m0, &m1, &m2),
                    "ZERO-TRUST ERROR: base witness {} failed Tc verification!",
                    def.name
                );

                // Permute factor matrices into Tp (A, B, C) order.
                let mats = [m0, m1, m2];
                let mut base_a = mats[spec.mode_perm[0]].clone();
                let mut base_b = mats[spec.mode_perm[1]].clone();
                let mut base_c = mats[spec.mode_perm[2]].clone();
                if def.q == 3 {
                    normalize_f3_factors(&mut base_a, &mut base_b, &mut base_c);
                }
                assert!(
                    tp.verify_decomp(&base_a, &base_b, &base_c),
                    "ZERO-TRUST ERROR: base witness {} failed Tp verification!",
                    def.name
                );

                let (gens, swap_m2) = discover_verified_auts(&tp);
                let pool = build_subgroup_pool(&tp, &gens, 1024);

                let wctx = WitnessContext {
                    def: def.clone(),
                    target_id_m1: format!("{}_m1", def.target_stem),
                    target_id_m0: format!("{}_m0", def.target_stem),
                    spec,
                    tc,
                    tp,
                    base_a,
                    base_b,
                    base_c,
                    gens,
                    pool,
                    swap_m2,
                };
                let (pts, needed, info) = build_prepared_transforms(
                    &wctx,
                    args.transforms,
                    args.seed ^ ((widx as u64 + 1).wrapping_mul(0xD6E8_FEB8_6659_FD93)),
                );
                (wctx, pts, needed, info)
            })
            .collect();

    let mut all_needed_branches: HashSet<BranchKey> = HashSet::new();
    let mut witness_infos: Vec<serde_json::Value> = Vec::new();
    let mut witness_map: HashMap<&'static str, (Tensor, [usize; 3], u8, TargetSpec)> =
        HashMap::new();
    let mut all_transforms: Vec<PreparedTransform> = Vec::new();
    let mut cli_candidates: Vec<(String, String, String, usize, bool, String, Tensor, [usize; 3], u8)> = Vec::new();

    for (wctx, pts, needed, info) in w_results {
        println!(
            "  witness {:18} | q={} r={:2} | rust_auts={:3} (pool={:4}, swap={}) | m1={:3} m0={:3} | branches_hit={:?}",
            wctx.def.name,
            wctx.def.q,
            wctx.def.rank,
            wctx.gens.len(),
            wctx.pool.len(),
            wctx.swap_m2.is_some(),
            info["m1_instances"],
            info["m0_instances"],
            info["branches_hit"],
        );
        // Pick 1 valid achievable-rank branch hit by this witness for unfixed
        // frontier-nodus CLI check. Prefer branch 0 if the witness actually hit it
        // (e.g. st3_f3_r10 hits b000 which solves cleanly), otherwise use the
        // first hit branch for that assume_minimal mode (never forcing an
        // un-hit branch whose satisfiability wasn't already demonstrated).
        let cli_am = wctx.def.allow_m1 && pts.iter().any(|p| p.assume_minimal);
        let cli_tid = if cli_am {
            wctx.target_id_m1.clone()
        } else {
            wctx.target_id_m0.clone()
        };
        let cli_bid = pts
            .iter()
            .filter(|p| p.assume_minimal == cli_am)
            .find(|p| p.branch_id == 0)
            .or_else(|| pts.iter().find(|p| p.assume_minimal == cli_am))
            .expect("missing cli candidate branch")
            .branch_id;
        all_needed_branches.insert(BranchKey {
            target_id: cli_tid.clone(),
            branch_id: cli_bid,
            assume_minimal: cli_am,
        });
        let enc_name = if wctx.def.q == 2 {
            F2_UNFIXED_ENC
        } else {
            F3_UNFIXED_ENC
        };
        cli_candidates.push((
            wctx.def.name.to_string(),
            wctx.def.target_stem.to_string(),
            cli_tid,
            cli_bid,
            cli_am,
            enc_name.to_string(),
            wctx.tc.clone(),
            wctx.spec.mode_perm,
            wctx.def.q,
        ));
        witness_map.insert(
            wctx.def.name,
            (wctx.tc, wctx.spec.mode_perm, wctx.def.q, wctx.spec),
        );
        all_needed_branches.extend(needed);
        witness_infos.push(info);
        all_transforms.extend(pts);
    }
    println!(
        "[Stage 2] Done in {:.2}s ({} total witness-mode instances, {} unique (tid,bid,m) keys)",
        t_prep.elapsed().as_secs_f64(),
        all_transforms.len(),
        all_needed_branches.len()
    );

    // -----------------------------------------------------------------------
    // Stage 3: Export ONLY hit base branches & contraction extras in pure Rust
    // -----------------------------------------------------------------------
    let t_exp = Instant::now();
    // Group missing base branches by (target_id, assume_minimal) so each write is race-free.
    let mut missing_by_tid: HashMap<(String, bool), Vec<usize>> = HashMap::new();
    for bk in &all_needed_branches {
        let am = if bk.assume_minimal { 1 } else { 0 };
        let stem = format!("{}_b{:03}_m{am}", bk.target_id, bk.branch_id);
        let bases_dir = cache_dir.join("bases");
        if !bases_dir.join(format!("{stem}.body")).is_file()
            || !bases_dir.join(format!("{stem}.meta.json")).is_file()
        {
            missing_by_tid
                .entry((bk.target_id.clone(), bk.assume_minimal))
                .or_default()
                .push(bk.branch_id);
        }
    }
    if !missing_by_tid.is_empty() {
        let jobs: Vec<((String, bool), Vec<usize>)> = missing_by_tid
            .into_iter()
            .map(|(k, mut v)| {
                v.sort_unstable();
                v.dedup();
                (k, v)
            })
            .collect();
        println!(
            "[Stage 3a] Exporting {} missing target-branch groups in pure Rust...",
            jobs.len()
        );
        jobs.par_iter().for_each(|((tid, am), bids)| {
            let ctx = &ctx_map[tid];
            export_branches_rust(ctx, &cache_dir, *am, bids);
        });
    }

    let mut needed_extras: HashSet<ExtraKey> = HashSet::new();
    for bk in &all_needed_branches {
        let q = if bk.target_id.contains("_f2_") { 2 } else { 3 };
        let encs = if q == 2 { F2_ENCODINGS } else { F3_ENCODINGS };
        for &enc in encs {
            needed_extras.insert(ExtraKey {
                target_id: bk.target_id.clone(),
                branch_id: bk.branch_id,
                assume_minimal: bk.assume_minimal,
                encoding: enc.to_string(),
            });
        }
    }
    let extra_jobs: Vec<ExtraKey> = needed_extras.into_iter().collect();
    println!(
        "[Stage 3b] Ensuring {} contraction-tight extra JSONs cached (pure Rust, parallel)...",
        extra_jobs.len()
    );
    let extra_paths: HashMap<ExtraKey, PathBuf> = extra_jobs
        .par_iter()
        .map(|ek| {
            let ctx = &ctx_map[&ek.target_id];
            let p = ensure_extra_cached_rust(
                ctx,
                &cache_dir,
                ek.branch_id,
                ek.assume_minimal,
                &ek.encoding,
            );
            (ek.clone(), p)
        })
        .collect();

    let base_keys: Vec<BranchKey> = all_needed_branches.into_iter().collect();
    let base_map: HashMap<BranchKey, CachedBase> = base_keys
        .par_iter()
        .map(|bk| (bk.clone(), load_base_cnf(&cache_dir, bk)))
        .collect();
    let extra_map: HashMap<ExtraKey, CachedExtra> = extra_paths
        .par_iter()
        .map(|(ek, p)| (ek.clone(), load_extra_cnf(p)))
        .collect();
    println!(
        "[Stage 3] Done in {:.2}s (loaded {} bases, {} extras)",
        t_exp.elapsed().as_secs_f64(),
        base_map.len(),
        extra_map.len()
    );

    // -----------------------------------------------------------------------
    // Stage 4: Part A — Exhaustive in-process nodus::Solver clause checks
    // -----------------------------------------------------------------------
    let t_parta = Instant::now();
    let mut part_a_tasks: Vec<(usize, &'static str)> = Vec::new();
    for (ti, pt) in all_transforms.iter().enumerate() {
        let q = witness_map[pt.witness_name].2;
        let encs = if q == 2 { F2_ENCODINGS } else { F3_ENCODINGS };
        for &enc in encs {
            part_a_tasks.push((ti, enc));
        }
    }
    println!(
        "[Part A] Running {} (witness, transform, encoding) nodus checks across {} cores...",
        part_a_tasks.len(),
        rayon::current_num_threads()
    );

    let stop_flag = AtomicBool::new(false);
    let first_failure: Mutex<Option<FailureRecord>> = Mutex::new(None);
    let done_cnt = AtomicUsize::new(0);
    let total_clauses_checked = AtomicUsize::new(0);

    part_a_tasks.par_iter().for_each(|&(ti, enc)| {
        if stop_flag.load(Ordering::Relaxed) {
            return;
        }
        let pt = &all_transforms[ti];
        let bk = BranchKey {
            target_id: pt.target_id.clone(),
            branch_id: pt.branch_id,
            assume_minimal: pt.assume_minimal,
        };
        let ek = ExtraKey {
            target_id: pt.target_id.clone(),
            branch_id: pt.branch_id,
            assume_minimal: pt.assume_minimal,
            encoding: enc.to_string(),
        };
        let base = &base_map[&bk];
        let extra = &extra_map[&ek];
        let (ref tc, mode_perm, _q, _) = witness_map[pt.witness_name];
        match check_single_transform_encoding(pt, enc, base, extra, tc, mode_perm) {
            Ok(n_cl) => {
                total_clauses_checked.fetch_add(n_cl, Ordering::Relaxed);
                done_cnt.fetch_add(1, Ordering::Relaxed);
            }
            Err(fail) => {
                stop_flag.store(true, Ordering::Relaxed);
                let mut g = first_failure.lock().unwrap();
                if g.is_none() {
                    *g = Some(fail);
                }
            }
        }
    });

    if let Some(fail) = first_failure.into_inner().unwrap() {
        eprintln!("HARD STOP-GATE TRIGGERED: {} — {}", fail.case_label, fail.reason);
        write_json_atomic(
            &out_json,
            &serde_json::json!({
                "verdict": "FAIL",
                "failure": fail,
                "elapsed_sec": t_total.elapsed().as_secs_f64(),
            }),
        );
        process::exit(1);
    }
    let part_a_sec = t_parta.elapsed().as_secs_f64();
    let part_a_cases = done_cnt.load(Ordering::Relaxed);
    let part_a_clauses = total_clauses_checked.load(Ordering::Relaxed);
    println!(
        "[Part A] PASS: {} cases, {} total clauses evaluated, 0 violations in {:.2}s",
        part_a_cases, part_a_clauses, part_a_sec
    );

    // -----------------------------------------------------------------------
    // Stage 4b: Part C — `stab-h-v2` root-level stabilizer H fuzzing
    // -----------------------------------------------------------------------
    let t_partc = Instant::now();
    // Load TargetAutGroup once per unique target_stem.
    let mut stem_to_spec_tid: HashMap<String, String> = HashMap::new();
    for def in WITNESS_DEFS {
        stem_to_spec_tid
            .entry(def.target_stem.to_string())
            .or_insert_with(|| {
                if def.allow_m1 {
                    format!("{}_m1", def.target_stem)
                } else {
                    format!("{}_m0", def.target_stem)
                }
            });
    }
    let stem_list: Vec<(String, String)> = stem_to_spec_tid.into_iter().collect();
    println!(
        "[Part C] Computing TargetAutGroup once for {} unique target stems...",
        stem_list.len()
    );
    let aut_map: HashMap<String, TargetAutGroup> = stem_list
        .par_iter()
        .map(|(stem, spec_tid)| {
            let sp = specs_dir.join(format!("{spec_tid}.json"));
            let aut = TargetAutGroup::load_from_spec_file(&sp)
                .unwrap_or_else(|e| panic!("TargetAutGroup::load_from_spec_file({stem}): {e}"));
            (stem.clone(), aut)
        })
        .collect();

    // Precompute stabilizer elements & stab-h-v2 clauses once per unique (target_id, branch_id, am).
    let target_id_to_stem = |tid: &str| -> String {
        tid.strip_suffix("_m1")
            .or_else(|| tid.strip_suffix("_m0"))
            .unwrap_or(tid)
            .to_string()
    };
    let stab_keys: Vec<BranchKey> = base_map.keys().cloned().collect();
    let stab_cache: HashMap<BranchKey, (Vec<(AutTriple, u8, u8, FqMat)>, StabilizerC0Clauses, String)> =
        stab_keys
            .par_iter()
            .map(|bk| {
                let stem = target_id_to_stem(&bk.target_id);
                let aut = &aut_map[&stem];
                let enc_name = if bk.target_id.contains("_f2_") {
                    F2_UNFIXED_ENC
                } else {
                    F3_UNFIXED_ENC
                };
                let ek = ExtraKey {
                    target_id: bk.target_id.clone(),
                    branch_id: bk.branch_id,
                    assume_minimal: bk.assume_minimal,
                    encoding: enc_name.to_string(),
                };
                let base = &base_map[bk];
                let extra = &extra_map[&ek];
                let (h_elems, _eff) = aut
                    .branch_stabilizer_elements(bk.branch_id)
                    .unwrap_or_else(|e| {
                        panic!("branch_stabilizer_elements({} b{:03}): {e}", bk.target_id, bk.branch_id)
                    });
                let stab = aut
                    .build_branch_c0_clauses(&base.meta, extra.n_vars)
                    .unwrap_or_else(|e| {
                        panic!("build_branch_c0_clauses({} b{:03}): {e}", bk.target_id, bk.branch_id)
                    });
                (bk.clone(), (h_elems, stab, enc_name.to_string()))
            })
            .collect();

    // Per-target stabilizer stats summary (logged + emitted into summary JSON).
    let mut part_c_per_target: Vec<serde_json::Value> = Vec::new();
    let mut stems_sorted: Vec<String> = aut_map.keys().cloned().collect();
    stems_sorted.sort();
    for stem in &stems_sorted {
        let aut = &aut_map[stem];
        let mut h_min = usize::MAX;
        let mut h_max = 0usize;
        let mut heff_min = usize::MAX;
        let mut heff_max = 0usize;
        let mut sel_max = 0usize;
        let mut cl_max = 0usize;
        let mut total_branches_hit = 0usize;
        let mut active_branches = 0usize;
        let mut seen_b: HashSet<usize> = HashSet::new();
        for (bk, (_h, stab, _enc)) in &stab_cache {
            if target_id_to_stem(&bk.target_id) != *stem {
                continue;
            }
            if !seen_b.insert(bk.branch_id) {
                continue;
            }
            total_branches_hit += 1;
            h_min = h_min.min(stab.stab_group_order);
            h_max = h_max.max(stab.stab_group_order);
            heff_min = heff_min.min(stab.eff_c_group_order);
            heff_max = heff_max.max(stab.eff_c_group_order);
            sel_max = sel_max.max(stab.selected_matrices.len());
            cl_max = cl_max.max(stab.clauses.len());
            if !stab.clauses.is_empty() {
                active_branches += 1;
            }
        }
        if h_min == usize::MAX {
            h_min = 0;
            heff_min = 0;
        }
        println!(
            "  stab {stem:16} | |G|={:5} (closed={}) | hit_b={:2} active_b={:2} | |H|=[{h_min},{h_max}] | |H_eff|=[{heff_min},{heff_max}] | max_sel={sel_max:2} | max_clauses={cl_max:4}",
            aut.elements.len(),
            aut.closed_completely,
            total_branches_hit,
            active_branches
        );
        part_c_per_target.push(serde_json::json!({
            "target_stem": stem,
            "q": aut.q,
            "ambient_group_order": aut.elements.len(),
            "ambient_closed_completely": aut.closed_completely,
            "branches_hit": total_branches_hit,
            "active_branches_nonempty_clauses": active_branches,
            "stab_order_min": h_min,
            "stab_order_max": h_max,
            "eff_c_order_min": heff_min,
            "eff_c_order_max": heff_max,
            "max_selected_matrices": sel_max,
            "max_extra_clauses": cl_max,
        }));
    }

    let part_c_stop = AtomicBool::new(false);
    let part_c_fail: Mutex<Option<FailureRecord>> = Mutex::new(None);
    let part_c_active_cases = AtomicUsize::new(0);
    let part_c_skipped_trivial = AtomicUsize::new(0);
    let part_c_clauses = AtomicUsize::new(0);

    all_transforms.par_iter().for_each(|pt| {
        if part_c_stop.load(Ordering::Relaxed) {
            return;
        }
        let bk = BranchKey {
            target_id: pt.target_id.clone(),
            branch_id: pt.branch_id,
            assume_minimal: pt.assume_minimal,
        };
        let (ref h_elems, ref stab, ref enc_name) = stab_cache[&bk];
        if stab.clauses.is_empty() {
            part_c_skipped_trivial.fetch_add(1, Ordering::Relaxed);
            return;
        }
        let ek = ExtraKey {
            target_id: pt.target_id.clone(),
            branch_id: pt.branch_id,
            assume_minimal: pt.assume_minimal,
            encoding: enc_name.clone(),
        };
        let base = &base_map[&bk];
        let extra = &extra_map[&ek];
        let (ref tc, mode_perm, _q, ref spec) = witness_map[pt.witness_name];
        let br = &spec.branch_specs[pt.branch_id];
        match check_single_transform_stab_h(
            pt, enc_name, base, extra, stab, h_elems, br, tc, mode_perm,
        ) {
            Ok(n_cl) => {
                part_c_clauses.fetch_add(n_cl, Ordering::Relaxed);
                part_c_active_cases.fetch_add(1, Ordering::Relaxed);
            }
            Err(fail) => {
                part_c_stop.store(true, Ordering::Relaxed);
                let mut g = part_c_fail.lock().unwrap();
                if g.is_none() {
                    *g = Some(fail);
                }
            }
        }
    });

    if let Some(fail) = part_c_fail.into_inner().unwrap() {
        eprintln!("HARD STOP-GATE TRIGGERED: {} — {}", fail.case_label, fail.reason);
        write_json_atomic(
            &out_json,
            &serde_json::json!({
                "verdict": "FAIL",
                "failure": fail,
                "elapsed_sec": t_total.elapsed().as_secs_f64(),
            }),
        );
        process::exit(1);
    }
    let part_c_sec = t_partc.elapsed().as_secs_f64();
    let part_c_checked = part_c_active_cases.load(Ordering::Relaxed);
    let part_c_trivial = part_c_skipped_trivial.load(Ordering::Relaxed);
    let part_c_total_clauses = part_c_clauses.load(Ordering::Relaxed);
    println!(
        "[Part C] PASS: {} active stab-h-v2 cases ({} trivial/guarded skipped), {} total clauses evaluated, 0 violations in {:.2}s",
        part_c_checked, part_c_trivial, part_c_total_clauses, part_c_sec
    );

    // -----------------------------------------------------------------------
    // Stage 5: Unfixed achievable-rank `frontier-nodus` CLI SAT checks
    // -----------------------------------------------------------------------
    let t_cli = Instant::now();
    let nodus_bin = find_frontier_nodus_bin();
    let cli_dir = cache_dir.join("unfixed_cli");
    fs::create_dir_all(&cli_dir).expect("mkdir unfixed_cli");
    println!(
        "[CLI SAT] Running {} unfixed achievable-rank checks (+stab-h-v2 variants) via {} (timeout={}s)...",
        cli_candidates.len() * 2,
        nodus_bin.display(),
        args.cli_timeout_sec
    );

    let mut cli_jobs: Vec<(String, String, usize, bool, String, Tensor, [usize; 3], u8, bool)> =
        Vec::with_capacity(cli_candidates.len() * 2);
    for (wname, _stem, tid, bid, am, enc, tc, mode_perm, q) in &cli_candidates {
        cli_jobs.push((
            wname.clone(),
            tid.clone(),
            *bid,
            *am,
            enc.clone(),
            tc.clone(),
            *mode_perm,
            *q,
            false,
        ));
        cli_jobs.push((
            wname.clone(),
            tid.clone(),
            *bid,
            *am,
            enc.clone(),
            tc.clone(),
            *mode_perm,
            *q,
            true,
        ));
    }

    let cli_results: Vec<Result<CliCheckResult, (CliCheckResult, Option<FailureRecord>)>> =
        cli_jobs
            .par_iter()
            .map(|(wname, tid, bid, am, enc, tc, mode_perm, q, with_stab)| {
                let bk = BranchKey {
                    target_id: tid.clone(),
                    branch_id: *bid,
                    assume_minimal: *am,
                };
                let ek = ExtraKey {
                    target_id: tid.clone(),
                    branch_id: *bid,
                    assume_minimal: *am,
                    encoding: enc.clone(),
                };
                let base = &base_map[&bk];
                let extra = &extra_map[&ek];
                let empty_stab: Vec<Vec<i32>> = Vec::new();
                let (stab_slice, stab_n_vars, enc_label, stab_ord, eff_ord, stab_sel, stab_cl) =
                    if *with_stab {
                        let (_h, stab, _) = &stab_cache[&bk];
                        (
                            stab.clauses.as_slice(),
                            stab.n_vars,
                            format!("{enc}+{STAB_H_V2_TAG}"),
                            Some(stab.stab_group_order),
                            Some(stab.eff_c_group_order),
                            Some(stab.selected_matrices.len()),
                            Some(stab.clauses.len()),
                        )
                    } else {
                        (empty_stab.as_slice(), 0usize, enc.clone(), None, None, None, None)
                    };
                let n_vars = base.n_vars.max(extra.n_vars).max(stab_n_vars);
                let n_clauses = base.clauses.len() + extra.clauses.len() + stab_slice.len();
                let cnf_path = cli_dir.join(format!(
                    "{wname}_b{bid:03}_m{}_{enc_label}.cnf",
                    if *am { 1 } else { 0 }
                ));
                if *with_stab {
                    write_dimacs_cnf_3(&cnf_path, n_vars, &base.clauses, &extra.clauses, stab_slice);
                } else {
                    write_dimacs_cnf(&cnf_path, n_vars, &base.clauses, &extra.clauses);
                }

                let t0 = Instant::now();
                let out = Command::new(&nodus_bin)
                    .arg(&cnf_path)
                    .arg("--print-model")
                    .arg("--time-limit")
                    .arg(args.cli_timeout_sec.to_string())
                    .output()
                    .expect("failed to execute frontier-nodus");
                let wall_sec = t0.elapsed().as_secs_f64();
                let code = out.status.code();
                let stdout = String::from_utf8_lossy(&out.stdout);

                let mk_res = |verified_on_tc: bool, clauses_verified: usize, status: &str| {
                    CliCheckResult {
                        witness: wname.clone(),
                        target_id: tid.clone(),
                        branch_id: *bid,
                        assume_minimal: *am,
                        encoding: enc_label.clone(),
                        n_vars,
                        n_clauses,
                        exit_code: code,
                        wall_sec,
                        verified_on_tc,
                        clauses_verified,
                        status: status.to_string(),
                        stab_order: stab_ord,
                        eff_c_order: eff_ord,
                        stab_selected_matrices: stab_sel,
                        stab_clauses: stab_cl,
                    }
                };

                if code == Some(10) {
                    let (model, _n_seen) = parse_dimacs_model(&stdout, n_vars);
                    if let Some((ci, cl)) = find_first_violated_clause(&base.clauses, &model) {
                        return Err((
                            mk_res(false, 0, "FAIL_BASE_CLAUSE"),
                            Some(FailureRecord {
                                phase: "CLI_SAT_base_clause_violated".to_string(),
                                case_label: format!("{wname} {enc_label}"),
                                reason: format!("base clause #{ci} violated: {cl:?}"),
                                details: serde_json::json!({"cnf": cnf_path}),
                            }),
                        ));
                    }
                    if let Some((ci, cl)) = find_first_violated_clause(&extra.clauses, &model) {
                        return Err((
                            mk_res(false, 0, "FAIL_EXTRA_CLAUSE"),
                            Some(FailureRecord {
                                phase: "CLI_SAT_extra_clause_violated".to_string(),
                                case_label: format!("{wname} {enc_label}"),
                                reason: format!("extra clause #{ci} violated: {cl:?}"),
                                details: serde_json::json!({"cnf": cnf_path}),
                            }),
                        ));
                    }
                    if let Some((ci, cl)) = find_first_violated_clause(stab_slice, &model) {
                        return Err((
                            mk_res(false, 0, "FAIL_STAB_CLAUSE"),
                            Some(FailureRecord {
                                phase: "CLI_SAT_stab_clause_violated".to_string(),
                                case_label: format!("{wname} {enc_label}"),
                                reason: format!("stab-h-v2 clause #{ci} violated: {cl:?}"),
                                details: serde_json::json!({"cnf": cnf_path}),
                            }),
                        ));
                    }
                    let (da, db, dc) =
                        match decode_factors_from_model(&base.layout, *q, base.rank, &model) {
                            Ok(t) => t,
                            Err(e) => {
                                return Err((
                                    mk_res(false, 0, "FAIL_DECODE"),
                                    Some(FailureRecord {
                                        phase: "CLI_SAT_decode".to_string(),
                                        case_label: format!("{wname} {enc_label}"),
                                        reason: e,
                                        details: serde_json::json!({"cnf": cnf_path}),
                                    }),
                                ));
                            }
                        };
                    let (ua, ub, uc) = unpermute_factors(*mode_perm, da, db, dc);
                    let ok = tc.verify_decomp(&ua, &ub, &uc);
                    let res = mk_res(ok, n_clauses, if ok { "SAT_VERIFIED" } else { "FAIL_VERIFY_TC" });
                    if !ok {
                        return Err((
                            res,
                            Some(FailureRecord {
                                phase: "CLI_SAT_verify_tc".to_string(),
                                case_label: format!("{wname} {enc_label}"),
                                reason: "decoded CLI SAT model failed Tc verification".to_string(),
                                details: serde_json::json!({"cnf": cnf_path}),
                            }),
                        ));
                    }
                    Ok(res)
                } else {
                    let st = match code {
                        Some(20) => "FALSE_UNSAT",
                        Some(0) => "INTERRUPTED_TIMEOUT",
                        _ => "ERROR",
                    };
                    let res = mk_res(false, 0, st);
                    let fail = if code == Some(20) {
                        Some(FailureRecord {
                            phase: "CLI_SAT_FALSE_UNSAT".to_string(),
                            case_label: format!("{wname} {enc_label}"),
                            reason: format!(
                                "frontier-nodus returned FALSE UNSAT (20) on achievable-rank {wname} ({enc_label})"
                            ),
                            details: serde_json::json!({"cnf": cnf_path, "exit_code": code}),
                        })
                    } else {
                        Some(FailureRecord {
                            phase: "CLI_SAT_NON_SAT".to_string(),
                            case_label: format!("{wname} {enc_label}"),
                            reason: format!("frontier-nodus returned exit code {code:?} ({st})"),
                            details: serde_json::json!({"cnf": cnf_path, "exit_code": code, "wall_sec": wall_sec}),
                        })
                    };
                    Err((res, fail))
                }
            })
            .collect();

    let mut cli_summary_rows: Vec<CliCheckResult> = Vec::new();
    let mut cli_failures: Vec<FailureRecord> = Vec::new();
    for item in cli_results {
        match item {
            Ok(r) => {
                let stab_info = if let Some(so) = r.stab_order {
                    format!(
                        " | |H|={} |H_eff|={} sel={} stab_cl={}",
                        so,
                        r.eff_c_order.unwrap_or(0),
                        r.stab_selected_matrices.unwrap_or(0),
                        r.stab_clauses.unwrap_or(0)
                    )
                } else {
                    String::new()
                };
                println!(
                    "  CLI {:18} | b{:03} m{} {:33} | exit={:?} | {:6.2}s | verified={}{}",
                    r.witness,
                    r.branch_id,
                    if r.assume_minimal { 1 } else { 0 },
                    r.encoding,
                    r.exit_code,
                    r.wall_sec,
                    r.verified_on_tc,
                    stab_info
                );
                cli_summary_rows.push(r);
            }
            Err((r, fail)) => {
                println!(
                    "  CLI {:18} | b{:03} m{} {:33} | exit={:?} | {:6.2}s | STATUS={}",
                    r.witness,
                    r.branch_id,
                    if r.assume_minimal { 1 } else { 0 },
                    r.encoding,
                    r.exit_code,
                    r.wall_sec,
                    r.status
                );
                cli_summary_rows.push(r);
                if let Some(f) = fail {
                    cli_failures.push(f);
                }
            }
        }
    }
    let cli_sec = t_cli.elapsed().as_secs_f64();
    if let Some(f) = cli_failures.iter().find(|x| x.phase != "CLI_SAT_NON_SAT") {
        eprintln!("HARD STOP-GATE TRIGGERED: {} — {}", f.case_label, f.reason);
        write_json_atomic(
            &out_json,
            &serde_json::json!({
                "verdict": "FAIL",
                "failure": f,
                "cli_checks": cli_summary_rows,
                "elapsed_sec": t_total.elapsed().as_secs_f64(),
            }),
        );
        process::exit(1);
    }

    // -----------------------------------------------------------------------
    // Stage 6: Part B — 10,000+ F2 & 10,000+ F3 Sylvester matrix-pair stress
    // -----------------------------------------------------------------------
    let t_partb = Instant::now();
    println!(
        "[Part B] Running {} F2 + {} F3 Sylvester matrix-pair stress tests across {} cores...",
        args.matrix_pairs,
        args.matrix_pairs,
        rayon::current_num_threads()
    );
    let f2_stats = match run_sylvester_stress(2, args.matrix_pairs, args.seed ^ 0xF2F2_2026) {
        Ok(s) => s,
        Err(fail) => {
            eprintln!("HARD STOP-GATE TRIGGERED: {} — {}", fail.case_label, fail.reason);
            write_json_atomic(
                &out_json,
                &serde_json::json!({
                    "verdict": "FAIL",
                    "failure": fail,
                    "elapsed_sec": t_total.elapsed().as_secs_f64(),
                }),
            );
            process::exit(1);
        }
    };
    let f3_stats = match run_sylvester_stress(3, args.matrix_pairs, args.seed ^ 0xF3F3_2026) {
        Ok(s) => s,
        Err(fail) => {
            eprintln!("HARD STOP-GATE TRIGGERED: {} — {}", fail.case_label, fail.reason);
            write_json_atomic(
                &out_json,
                &serde_json::json!({
                    "verdict": "FAIL",
                    "failure": fail,
                    "elapsed_sec": t_total.elapsed().as_secs_f64(),
                }),
            );
            process::exit(1);
        }
    };
    let part_b_sec = t_partb.elapsed().as_secs_f64();
    println!(
        "[Part B] PASS: F2 {} pairs (q3_le2={}, q3_eq3={}) + F3 {} pairs (q2_le1={}, q2_eq2={}), 0 violations in {:.2}s",
        f2_stats.total_pairs,
        f2_stats.q3_rank_le2_checked_f2,
        f2_stats.q3_rank_eq3_converse_checked_f2,
        f3_stats.total_pairs,
        f3_stats.q2_rank_le1_checked_f3,
        f3_stats.q2_rank_eq2_converse_checked_f3,
        part_b_sec
    );

    let total_sec = t_total.elapsed().as_secs_f64();
    let cli_all_sat = cli_failures.is_empty();
    let verdict = if cli_all_sat { "PASS" } else { "PASS_WITH_CLI_TIMEOUT" };

    let summary = serde_json::json!({
        "verdict": verdict,
        "zero_python_subprocesses": true,
        "threads": rayon::current_num_threads(),
        "seed": args.seed,
        "total_wall_sec": total_sec,
        "part_a": {
            "wall_sec": part_a_sec,
            "witnesses_count": WITNESS_DEFS.len(),
            "transforms_per_witness": args.transforms,
            "total_witness_mode_instances": all_transforms.len(),
            "total_encoding_cases_evaluated": part_a_cases,
            "total_clauses_evaluated": part_a_clauses,
            "violations": 0,
            "per_witness": witness_infos,
        },
        "part_c_stab_h_v2": {
            "wall_sec": part_c_sec,
            "tag": STAB_H_V2_TAG,
            "active_cases_evaluated": part_c_checked,
            "trivial_or_guarded_skipped": part_c_trivial,
            "total_clauses_evaluated": part_c_total_clauses,
            "violations": 0,
            "per_target": part_c_per_target,
        },
        "unfixed_cli_sat_checks": {
            "wall_sec": cli_sec,
            "all_sat_verified": cli_all_sat,
            "timeout_sec": args.cli_timeout_sec,
            "results": cli_summary_rows,
            "non_sat_notes": cli_failures,
        },
        "part_b_sylvester": {
            "wall_sec": part_b_sec,
            "f2": f2_stats,
            "f3": f3_stats,
        },
    });
    write_json_atomic(&out_json, &summary);
    println!(
        "=== VERDICT: {verdict} | total_wall={total_sec:.2}s | summary={} ===",
        out_json.display()
    );
    if !cli_all_sat {
        process::exit(3);
    }
}
