#!/usr/bin/env python3
"""Phase 2: Dual-Kernel Reduction, Symmetry Gauge Count, and Near-Miss Obstruction Analysis.

1. Verifies exact U- and V-eliminated Dual-Kernel Reduction on valid decompositions:
   - tau (r=7, d=3)
   - S_3 (r=14, d=6) [explicit + Phase 1 homotopy]
   - S_4 (r=15, d=7) [newly discovered Phase 1] and S_4 (r=16, d=8) [explicit]
   - S_5 (r=16, d=8) [newly discovered Phase 1]
   Inspects the rank-drop locus {w in RP^{k-1} : rank(Psi(w)) <= d - 1}.
2. Computes exact Lie group dimensions and gauge-fixed parameter counts for Q under
   GL_d (left) x Aut(S_k) (right) x SO(k) (slices).
3. Diagnoses the best near-miss endpoints from Phase 1 for S_3 (r=13, d=5),
   S_4 (r=14, d=6), and S_5 (r=15, d=7):
   - sigma_{d+1}(E)
   - smallest principal angle between im(A_0) and im(E_d) (top-d subspace of E)
   - Koszul flattening bounds on S_3, S_4, S_5.
"""

import json
import os
import sys
import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from verify_clifford_slices import (
    canonical_sk_slices,
    build_tau_rank7,
    build_s3_rank14,
    build_s4_rank16,
    de_groote_quat_rank8,
)
from falsify_sk import unpack_factors


def build_A_and_E(W: np.ndarray, V: np.ndarray, slices: np.ndarray):
    """Given W (k, r), V (n, r), slices (k, n, n) with slices[0] = I_n, return A_list, E."""
    k, n, _ = slices.shape
    r = W.shape[1]
    A_list = [W[a, :, None] * V.T for a in range(k)]  # each (r, n)
    E_blocks = [A_list[a] - A_list[0] @ slices[a] for a in range(1, k)]
    E = np.hstack(E_blocks)  # (r, n*(k-1))
    return A_list, E


def psi_matrix(Q_blocks: list[np.ndarray], Js: list[np.ndarray], w: np.ndarray):
    """Evaluate stacked Psi(w) = [Psi_2(w) | ... | Psi_{k-1}(w)] of shape (d, n*(k-2))."""
    w0, w1 = w[0], w[1]
    n = Js[0].shape[0]
    I_n = np.eye(n)
    M1_adj = w1 * I_n + w0 * Js[0]
    denom = w0 * w0 + w1 * w1
    Q1 = Q_blocks[0]
    blocks = []
    for idx in range(1, len(Q_blocks)):
        wa = w[idx + 1]
        Ja = Js[idx]
        Ma = wa * I_n - w0 * Ja
        Psi_a = Q1 @ (M1_adj @ Ma) - denom * Q_blocks[idx]
        blocks.append(Psi_a)
    return np.hstack(blocks)


def verify_dual_kernel(name: str, W: np.ndarray, U: np.ndarray, V: np.ndarray, slices: np.ndarray):
    """Verify U- and V-elimination on an exact decomposition."""
    k, n, _ = slices.shape
    r = W.shape[1]
    d = r - n
    Js = [slices[a] for a in range(1, k)]
    A_list, E = build_A_and_E(W, V, slices)

    # Check U A_0 = I and U E = 0
    err_UA0 = float(np.linalg.norm(U @ A_list[0] - np.eye(n)))
    err_UE = float(np.linalg.norm(U @ E))

    # SVD of E to factor E = P Q with P in R^{r x d}, Q in R^{d x n(k-1)}
    Ue, se, Vte = np.linalg.svd(E, full_matrices=False)
    rank_E = int(np.sum(se > 1e-10))
    P = Ue[:, :d] * se[:d]  # (r, d)
    Q = Vte[:d, :]          # (d, n*(k-1))
    E_rec_err = float(np.linalg.norm(E - P @ Q))

    Q_blocks = [Q[:, a*n:(a+1)*n] for a in range(k - 1)]

    # Check p_m^T Psi(w_m) = 0 for every active row where (w0, w1) != (0, 0)
    max_psi_res = 0.0
    n_active = 0
    n_w01_zero = 0
    n_p_zero = 0
    term_psi_smin = []
    for m in range(r):
        wm = W[:, m]
        pm = P[m, :]
        if np.linalg.norm(pm) < 1e-12:
            n_p_zero += 1
            continue
        if wm[0]**2 + wm[1]**2 < 1e-14:
            n_w01_zero += 1
            continue
        n_active += 1
        Psi_m = psi_matrix(Q_blocks, Js, wm)
        res_m = np.linalg.norm(pm @ Psi_m) / (np.linalg.norm(pm) * max(np.linalg.norm(Psi_m), 1e-15))
        max_psi_res = max(max_psi_res, float(res_m))
        sv = np.linalg.svd(Psi_m, compute_uv=False)
        term_psi_smin.append(float(sv[-1]))

    # Sample RP^{k-1} (unit sphere S^{k-1}) to inspect rank-drop locus geometry
    rng = np.random.default_rng(42)
    W_rand = rng.standard_normal((1000, k))
    W_rand /= np.linalg.norm(W_rand, axis=1, keepdims=True)
    rand_smin = []
    for w in W_rand:
        Psi_w = psi_matrix(Q_blocks, Js, w)
        sv = np.linalg.svd(Psi_w, compute_uv=False)
        rand_smin.append(float(sv[-1]))
    rand_smin = np.array(rand_smin)

    return {
        "name": name,
        "k": k, "n": n, "r": r, "d": d,
        "err_UA0": err_UA0,
        "err_UE": err_UE,
        "rank_E": rank_E,
        "sigma_d_E": float(se[d-1]) if d <= se.size else 0.0,
        "sigma_dplus1_E": float(se[d]) if d < se.size else 0.0,
        "E_rec_err": E_rec_err,
        "n_active_terms": n_active,
        "n_w01_zero": n_w01_zero,
        "n_p_zero": n_p_zero,
        "max_rel_pPsi_err": max_psi_res,
        "max_term_psi_smin": float(max(term_psi_smin)) if term_psi_smin else 0.0,
        "rand_RP_psi_smin_min": float(np.min(rand_smin)),
        "rand_RP_psi_smin_median": float(np.median(rand_smin)),
        "rand_RP_frac_lt_1e-6": float(np.mean(rand_smin < 1e-6)),
    }


def compute_automorphism_dim(slices: np.ndarray):
    """Numerically compute dim of Lie algebra of Aut_fixed(S_k) = {(X, Y) in gl_n x gl_n : X J_a + J_a Y = 0 for all a}
    and also the full slice-preserving symmetry dim including SO(k) slice rotations.
    Wait: for S_k = (I_n, J_1, ..., J_{k-1}), a symmetry (g_U, g_V) fixing each slice satisfies:
      g_U I_n g_V = I_n  =>  g_V = g_U^{-1}, and g_U J_a g_U^{-1} = J_a for all a=1..k-1.
    In Lie algebra: [X, J_a] = 0 for all a=1..k-1 (the centralizer of Cl_{0,k-1} in gl_n(R)!).
    Also allowing GL_k(R) (or O(k)) on slices: X J_a - J_a Y = sum_b c_{ab} J_b (with J_0 = I_n).
    """
    k, n, _ = slices.shape
    # 1. Fixed-slice centralizer: X J_a - J_a X = 0 for a=1..k-1
    eqs_cent = []
    for a in range(1, k):
        Ja = slices[a]
        # vec(X Ja - Ja X) = (Ja^T (x) I - I (x) Ja) vec(X)
        M = np.kron(Ja.T, np.eye(n)) - np.kron(np.eye(n), Ja)
        eqs_cent.append(M)
    M_cent = np.vstack(eqs_cent)
    sv_cent = np.linalg.svd(M_cent, compute_uv=False)
    dim_cent = int(n * n - np.sum(sv_cent > 1e-10))

    # 2. Full tensor automorphism Lie algebra:
    #    X J_a + J_a Y + sum_{b=0}^{k-1} C_{a, b} J_b = 0 for all a=0..k-1
    # Variables: X (n^2), Y (n^2), C (k^2) -> total 2*n^2 + k^2
    # Note: scaling (X, Y, C) = (I, -I, 0) and (I, 0, -I) are trivial scaling symmetries
    # acting trivially on the tensor? No, (I, -I, 0) acts trivially on S_k!
    # Wait: (X, Y, C) -> X + Y + C = 0 on scalar:
    #   X=I, Y=-I, C=0 gives I J_a - J_a I = 0 (1D trivial kernel of action on tensor, acts trivially on Q?
    #   Wait: on Q, right action is by g_V (which is Y) and slice action is by g_W (which is C)!
    #   Let's compute the exact dimension of the full Lie algebra of Aut(S_k) (modulo the 2D trivial scaling of (U, V, W))!
    n_vars = 2 * n * n + k * k
    rows = []
    for a in range(k):
        Ja = slices[a]
        # X Ja -> (Ja^T (x) I) vec(X)
        # Ja Y -> (I (x) Ja) vec(Y)
        # sum_b C_{a,b} J_b -> for row a of C
        row = np.zeros((n * n, n_vars), dtype=np.float64)
        row[:, :n*n] = np.kron(Ja.T, np.eye(n))
        row[:, n*n:2*n*n] = np.kron(np.eye(n), Ja)
        for b in range(k):
            # C_{a, b} is at index 2*n*n + a*k + b
            # Note: vec in C-order matches kron(B.T, A) vec(X) = vec(A X B) when using C-order?
            # Let's check: in row-major (C-order), vec(A X B) = (A (x) B^T) vec(X)!
            # So let's use exact row-major: vec(X Ja) = (I (x) Ja^T) vec(X), vec(Ja Y) = (Ja (x) I) vec(Y)!
            pass
        rows.append(row)

    # Recompute cleanly in row-major (C-order): vec(A X B) = (A (x) B^T) vec(X)
    rows = []
    for a in range(k):
        Ja = slices[a]
        row = np.zeros((n * n, n_vars), dtype=np.float64)
        row[:, :n*n] = np.kron(np.eye(n), Ja.T)       # X Ja
        row[:, n*n:2*n*n] = np.kron(Ja, np.eye(n))    # Ja Y
        for b in range(k):
            row[:, 2*n*n + a*k + b] = slices[b].reshape(-1)
        rows.append(row)
    M_aut = np.vstack(rows)
    sv_aut = np.linalg.svd(M_aut, compute_uv=False)
    dim_aut_raw = int(n_vars - np.sum(sv_aut > 1e-10))
    # Subtract 2D trivial scaling kernel: (X, Y, C) = (I, -I, 0) and (I, 0, -I)
    # Wait: on Q = [Q_1 | ... | Q_{k-1}], scaling V by c and W by 1/c leaves A_a = diag(w^a) V^T invariant,
    # and scaling U by c and V by 1/c scales E by 1/c which is absorbed into GL_d!
    # So the effective group acting on Q is: GL_d (d^2) x (Aut(S_k) / scalars)!
    # Let's also check the dimension of the induced action on Q directly via numerical Jacobian!
    return {
        "dim_centralizer_in_gl_n": dim_cent,
        "dim_aut_lie_alg_raw": dim_aut_raw,
        "dim_aut_effective_on_tensor": dim_aut_raw - 2,
    }


def diagnose_near_miss(name: str, k: int, r: int, slices: np.ndarray, npz_path: str):
    """Diagnose near-miss endpoint from Phase 1: rank(E) vs im(A_0) cap im(E)."""
    n = slices.shape[1]
    d = r - n
    data = np.load(npz_path)
    x = data["x_bal"]
    W, U, V = unpack_factors(x, k, r)
    A_list, E = build_A_and_E(W, V, slices)

    # Normalize A_0 and E rows/scales for clean conditioning metrics
    sA0 = np.linalg.svd(A_list[0], compute_uv=False)
    sE = np.linalg.svd(E, compute_uv=False)
    sA0E = np.linalg.svd(np.hstack([A_list[0], E]), compute_uv=False)

    # Principal angles between im(A_0) (dim n) and top-d left singular subspace of E
    QA0, _ = np.linalg.qr(A_list[0])
    Ue, _, _ = np.linalg.svd(E, full_matrices=False)
    QEd = Ue[:, :d]
    cos_angles = np.linalg.svd(QA0.T @ QEd, compute_uv=False)
    cos_angles = np.clip(cos_angles, 0.0, 1.0)
    min_angle_deg = float(np.degrees(np.arccos(cos_angles[0])))

    # Also check: if we project E onto ker(U) (i.e. best rank-d approx aligned with U),
    # how big is ||U E|| vs sigma_{d+1}(E)?
    U_orth, _ = np.linalg.qr(U.T)  # (r, n) orthonormal basis of rowspace(U)
    proj_UE = U_orth.T @ E
    err_UA0 = float(np.linalg.norm(U @ A_list[0] - np.eye(n)))
    err_UE = float(np.linalg.norm(U @ E))

    return {
        "name": name,
        "k": k, "r": r, "d": d,
        "phase1_res_norm": float(data["res_norm"]),
        "phase1_bal_norm": float(data["bal_max_norm"]),
        "err_UA0": err_UA0,
        "err_UE": err_UE,
        "sigma_min_A0": float(sA0[-1]),
        "cond_A0": float(sA0[0] / max(sA0[-1], 1e-15)),
        "sigma_d_E": float(sE[d-1]),
        "sigma_dplus1_E": float(sE[d]) if d < sE.size else 0.0,
        "ratio_s_dplus1_to_s1_E": float(sE[d] / sE[0]) if d < sE.size else 0.0,
        "sigma_min_A0_E": float(sA0E[-1]),
        "min_principal_angle_A0_Ed_deg": min_angle_deg,
        "proj_rowU_E_norm": float(np.linalg.norm(proj_UE)),
    }


def koszul_flattening_bounds(slices: np.ndarray):
    """Compute Koszul flattening ranks K_p: Lambda^p(R^k) (x) R^n -> Lambda^{p+1}(R^k) (x) R^n.

    For any tensor of border rank R, rank(K_p) <= binom(k-1, p) * R,
    so R >= ceil(rank(K_p) / binom(k-1, p)).
    """
    from itertools import combinations
    from math import comb, ceil
    k, n, _ = slices.shape
    bounds = {}
    for p in range(1, k - 1):
        dom_basis = list(combinations(range(k), p))
        cod_basis = list(combinations(range(k), p + 1))
        cod_idx = {c: i for i, c in enumerate(cod_basis)}
        M = np.zeros((len(cod_basis) * n, len(dom_basis) * n), dtype=np.float64)
        for j_idx, I in enumerate(dom_basis):
            for a in range(k):
                if a in I:
                    continue
                # Compute sign of inserting a into sorted tuple I
                pos = sum(1 for x in I if x < a)
                sign = -1.0 if (pos % 2 == 1) else 1.0
                J = tuple(sorted(I + (a,)))
                i_idx = cod_idx[J]
                M[i_idx*n:(i_idx+1)*n, j_idx*n:(j_idx+1)*n] += sign * slices[a]
        sv = np.linalg.svd(M, compute_uv=False)
        rk = int(np.sum(sv > 1e-10))
        denom = comb(k - 1, p)
        lb = int(ceil(rk / denom))
        bounds[f"p={p}"] = {
            "matrix_shape": list(M.shape),
            "rank": rk,
            "denom_binom": denom,
            "border_rank_lb": lb,
        }
    return bounds


def main():
    out_dir = os.path.join(os.path.dirname(os.path.abspath(__file__)), "results")
    best_dir = os.path.join(out_dir, "phase1_best_factors")

    # Build slices
    _, _, _, T_H = de_groote_quat_rank8()
    tau = T_H[:3]
    S3 = canonical_sk_slices(3)
    S4 = canonical_sk_slices(4)
    S5 = canonical_sk_slices(5)

    # 1. Verify Dual-Kernel Reduction on valid decompositions
    print("=== 1. Dual-Kernel Verification on Valid Decompositions ===")
    dk_verifications = []

    W, U, V, _ = build_tau_rank7()
    dk_verifications.append(verify_dual_kernel("tau_r7_explicit", W, U, V, tau))

    W, U, V, _ = build_s3_rank14()
    dk_verifications.append(verify_dual_kernel("S3_r14_explicit", W, U, V, S3))

    d_s3_14 = np.load(os.path.join(best_dir, "S_3_r14_best_bounded.npz"))
    W, U, V = unpack_factors(d_s3_14["x_bal"], 3, 14)
    dk_verifications.append(verify_dual_kernel("S3_r14_phase1_homotopy", W, U, V, S3))

    d_s4_15 = np.load(os.path.join(best_dir, "S_4_r15_best_bounded.npz"))
    W, U, V = unpack_factors(d_s4_15["x_bal"], 4, 15)
    dk_verifications.append(verify_dual_kernel("S4_r15_phase1_discovered", W, U, V, S4))

    W, U, V, _ = build_s4_rank16()
    dk_verifications.append(verify_dual_kernel("S4_r16_explicit", W, U, V, S4))

    d_s5_16 = np.load(os.path.join(best_dir, "S_5_r16_best_bounded.npz"))
    W, U, V = unpack_factors(d_s5_16["x_bal"], 5, 16)
    dk_verifications.append(verify_dual_kernel("S5_r16_phase1_discovered", W, U, V, S5))

    for rec in dk_verifications:
        print(
            f"  {rec['name']:26s} | d={rec['d']} | rank(E)={rec['rank_E']} | "
            f"max|p^T Psi|={rec['max_rel_pPsi_err']:.2e} | "
            f"active={rec['n_active_terms']}/{rec['r']} (w01=0:{rec['n_w01_zero']}, p=0:{rec['n_p_zero']}) | "
            f"RP_smin_med={rec['rand_RP_psi_smin_median']:.3e} (frac<1e-6: {rec['rand_RP_frac_lt_1e-6']:.3f})"
        )

    # 2. Symmetry & Gauge-Fixed Parameter Counts
    print("\n=== 2. Symmetry Group & Gauge-Fixed Parameter Counts for Q ===")
    sym_counts = {}
    cases = [
        ("tau_r6_d2", tau, 6, 2),
        ("S3_r13_d5", S3, 13, 5),
        ("S4_r14_d6", S4, 14, 6),
        ("S5_r15_d7", S5, 15, 7),
    ]
    for cname, sl, r, d in cases:
        k, n, _ = sl.shape
        aut = compute_automorphism_dim(sl)
        raw_Q_params = d * n * (k - 1)
        # Left GL_d has dim d^2; right fixed-slice centralizer has dim_cent (with 1D scalar overlap with GL_d);
        # Full Aut(S_k) effective dim has 1D overlap with GL_d (scaling V & U^{-1}).
        # Let's report both fixed-slice gauge count and full-Aut gauge count!
        fixed_slice_gauge = d * d + aut["dim_centralizer_in_gl_n"] - 1
        full_aut_gauge = d * d + aut["dim_aut_effective_on_tensor"] - 1
        sym_counts[cname] = {
            "k": k, "n": n, "r": r, "d": d,
            "raw_Q_params": raw_Q_params,
            "GL_d_dim": d * d,
            **aut,
            "free_Q_params_fixed_slices": raw_Q_params - fixed_slice_gauge,
            "free_Q_params_full_Aut": raw_Q_params - full_aut_gauge,
        }
        print(
            f"  {cname:12s} | raw Q={raw_Q_params:3d} | GL_d={d*d:2d} | "
            f"cent={aut['dim_centralizer_in_gl_n']:2d} | Aut_eff={aut['dim_aut_effective_on_tensor']:2d} | "
            f"free(fixed)={raw_Q_params - fixed_slice_gauge:3d} | free(full)={raw_Q_params - full_aut_gauge:3d}"
        )

    # 3. Near-Miss Obstruction Diagnostics
    print("\n=== 3. Near-Miss Obstruction Diagnostics (Phase 1 Best Endpoints) ===")
    near_misses = []
    for cname, k, r, sl in [
        ("S3_r13_d5", 3, 13, S3),
        ("S4_r14_d6", 4, 14, S4),
        ("S5_r15_d7", 5, 15, S5),
    ]:
        npz_path = os.path.join(best_dir, f"S_{k}_r{r}_best_bounded.npz")
        nm = diagnose_near_miss(cname, k, r, sl, npz_path)
        near_misses.append(nm)
        print(
            f"  {cname:10s} | res={nm['phase1_res_norm']:.3e} | "
            f"s_d(E)={nm['sigma_d_E']:.3e}, s_{{d+1}}(E)={nm['sigma_dplus1_E']:.3e} (ratio={nm['ratio_s_dplus1_to_s1_E']:.3e}) | "
            f"cond(A0)={nm['cond_A0']:.1f} | min_angle(A0,E_d)={nm['min_principal_angle_A0_Ed_deg']:.3f} deg"
        )

    # 4. Koszul Flattening Bounds
    print("\n=== 4. Koszul Flattening Border-Rank Lower Bounds ===")
    koszul = {
        "tau": koszul_flattening_bounds(tau),
        "S3": koszul_flattening_bounds(S3),
        "S4": koszul_flattening_bounds(S4),
        "S5": koszul_flattening_bounds(S5),
    }
    for tname, kb in koszul.items():
        print(f"  {tname}: {kb}")

    out = {
        "dual_kernel_verifications": dk_verifications,
        "symmetry_and_gauge_counts": sym_counts,
        "near_miss_diagnostics": near_misses,
        "koszul_flattening_bounds": koszul,
    }
    out_path = os.path.join(out_dir, "phase2_dual_kernel.json")
    with open(out_path, "w") as f:
        json.dump(out, f, indent=2)
    print(f"\nSaved Phase 2 results to {out_path}")


if __name__ == "__main__":
    main()
