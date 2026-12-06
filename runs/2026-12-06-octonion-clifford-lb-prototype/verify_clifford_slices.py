#!/usr/bin/env python3
"""Phase 0.5: Zero-Trust Algebraic Sanity Check for Octonion Clifford Slice-Peeling.

Independently verifies:
1. Over 100 random orthonormal k-frames (k=3,4,5) in O, J_a = L_{conj(u_0)} L_{u_a}
   satisfies ||J_a^2 + I_8|| < 1e-14 and ||J_a J_b + J_b J_a|| < 1e-14.
2. Over 100 random orthonormal 4-frames in O, tr(J_1 J_2 J_3) = 0 and eigenvalues
   of J_1 J_2 J_3 are (+1)^4 and (-1)^4 to machine precision (S_4 = T_H + T_H^opp).
3. Explicit verified real decompositions of baseline upper bounds:
   S_2 (r=12), S_3 (r=14), S_4 (r=16).
"""

import json
import os
import sys
import numpy as np


# --- 1. Octonion algebra via Cayley-Dickson from Quaternions ---

def quat_mul(a: np.ndarray, b: np.ndarray) -> np.ndarray:
    a0, a1, a2, a3 = a
    b0, b1, b2, b3 = b
    return np.array([
        a0*b0 - a1*b1 - a2*b2 - a3*b3,
        a0*b1 + a1*b0 + a2*b3 - a3*b2,
        a0*b2 - a1*b3 + a2*b0 + a3*b1,
        a0*b3 + a1*b2 - a2*b1 + a3*b0,
    ], dtype=np.float64)


def quat_conj(a: np.ndarray) -> np.ndarray:
    return np.array([a[0], -a[1], -a[2], -a[3]], dtype=np.float64)


def oct_mul(x: np.ndarray, y: np.ndarray) -> np.ndarray:
    """Cayley-Dickson multiplication: (a, b)(c, d) = (ac - d* b, d a + b c*)."""
    a, b = x[:4], x[4:]
    c, d = y[:4], y[4:]
    r0 = quat_mul(a, c) - quat_mul(quat_conj(d), b)
    r1 = quat_mul(d, a) + quat_mul(b, quat_conj(c))
    return np.concatenate([r0, r1])


def oct_conj(x: np.ndarray) -> np.ndarray:
    out = -x.copy()
    out[0] = x[0]
    return out


def oct_left_matrix(x: np.ndarray) -> np.ndarray:
    """Return 8x8 matrix L_x such that L_x @ y = x * y."""
    M = np.zeros((8, 8), dtype=np.float64)
    for j in range(8):
        ej = np.zeros(8, dtype=np.float64)
        ej[j] = 1.0
        M[:, j] = oct_mul(x, ej)
    return M


def build_octonion_basis_matrices() -> list[np.ndarray]:
    """Return [L_{e_0}, ..., L_{e_7}]."""
    mats = []
    for i in range(8):
        ei = np.zeros(8, dtype=np.float64)
        ei[i] = 1.0
        mats.append(oct_left_matrix(ei))
    return mats


def canonical_sk_slices(k: int) -> np.ndarray:
    """Return canonical k-slice tensor S_k of shape (k, 8, 8) using e_0..e_{k-1}.

    Since L_{conj(e_0)} = I_8, the slices are (I_8, L_{e_1}, ..., L_{e_{k-1}}).
    """
    L = build_octonion_basis_matrices()
    return np.stack(L[:k], axis=0)


# --- 2. Explicit baseline decompositions ---

def de_groote_quat_rank8():
    """Exact rank-8 real decomposition of quaternion multiplication T_H (4x4x4).

    Convention: T_H[s, i, j] = (L_{e_s})_{i, j} so sum_s a_s L_{e_s} b = a * b.
    Equivalently T_H = sum_{m=1}^8 w_m (x) u_m (x) v_m where:
      (a * b)_i = sum_m u_{i,m} * (w_m . a) * (v_m . b)
    Returns (W, U, V) with shapes (4, 8), (4, 8), (4, 8) such that
      T_H[s, i, j] = sum_m W[s, m] * U[i, m] * V[j, m].
    """
    # Classic 8-multiplication quaternion scheme (Howell-Lafon 1975 / Makarov 1977):
    # p0 = (a0 + a1)(b0 + b1)
    # p1 = (a3 - a2)(b2 - b3)
    # p2 = (a0 - a1)(b2 + b3)
    # p3 = (a2 + a3)(b0 - b1)
    # p4 = (a0 + a3)(b1 + b2)
    # p5 = (a0 - a3)(b1 - b2)
    # p6 = (a1 + a2)(b0 - b3)
    # p7 = (a1 - a2)(b0 + b3)
    # Let's express c0, c1, c2, c3 in terms of p0..p7 (verified numerically below):
    # Actually:
    # c0 = a0 b0 - a1 b1 - a2 b2 - a3 b3
    #    Notice:
    #    p0 + p1 = a0b0 + a0b1 + a1b0 + a1b1 + a3b2 - a3b3 - a2b2 + a2b3
    #    Let's solve for U exactly using the exact linear system for the 8 products,
    #    or use the well-known exact rational coefficients!
    W = np.array([
        [ 1,  0,  1,  0,  1,  1,  0,  0],  # a0
        [ 1,  0, -1,  0,  0,  0,  1,  1],  # a1
        [ 0, -1,  0,  1,  0,  0,  1, -1],  # a2
        [ 0,  1,  0,  1,  1, -1,  0,  0],  # a3
    ], dtype=np.float64)

    V = np.array([
        [ 1,  0,  0,  1,  0,  0,  1,  1],  # b0
        [ 1,  0,  0, -1,  1,  1,  0,  0],  # b1
        [ 0,  1,  1,  0,  1, -1,  0,  0],  # b2
        [ 0, -1,  1,  0,  0,  0, -1,  1],  # b3
    ], dtype=np.float64)

    # Check if products p_m = (W[:,m].a)(V[:,m].b) span c0, c1, c2, c3:
    # Build T_H (4, 4, 4)
    T_H = np.zeros((4, 4, 4), dtype=np.float64)
    for s in range(4):
        es = np.zeros(4); es[s] = 1.0
        for j in range(4):
            ej = np.zeros(4); ej[j] = 1.0
            T_H[s, :, j] = quat_mul(es, ej)

    # M has columns vec(W[:,m] outer V[:,m]) of length 16, shape (16, 8)
    M = np.zeros((16, 8), dtype=np.float64)
    for m in range(8):
        M[:, m] = np.outer(W[:, m], V[:, m]).reshape(16)

    # Solve M @ U.T = T_H_mat where T_H_mat[:, i] = vec(T_H[:, i, :])
    U = np.zeros((4, 8), dtype=np.float64)
    for i in range(4):
        rhs = T_H[:, i, :].reshape(16)
        sol, res, rank, _ = np.linalg.lstsq(M, rhs, rcond=None)
        U[i, :] = sol

    # Verify exactness
    T_rec = np.einsum("sm,im,jm->sij", W, U, V)
    err = np.linalg.norm(T_H - T_rec)
    if err > 1e-12:
        # Use Howell-Lafon 1975 exact 8-mult scheme (with exact signs):
        # p0 = (a0 + a1)(b0 + b1)
        # p1 = (a2 - a3)(b2 - b3)
        # p2 = (a0 - a1)(b2 + b3) ... let's use the exact textbook 8-mult scheme:
        # Ref: de Groote (1975) / Howell & Lafon (1975):
        # m1 = (a0 + a1 + a2 + a3)(b0 + b1 + b2 + b3) -- no, that's 9.
        # Exact 8-mult (Kaledin / Wikipedia "Quaternion#Hamilton_product" 8-mult):
        # q1 = (a0 + a2)(b0 + b2)
        # q2 = (a1 + a3)(b1 + b3)
        # q3 = (a0 - a2)(b0 - b2) -- wait, let's test the exact standard one:
        # m1 = (a0 + a1)(b0 + b1)
        # m2 = (a3 - a2)(b2 - b3)
        # m3 = (a0 - a1)(b2 + b3)
        # m4 = (a2 + a3)(b0 - b1)
        # m5 = (a1 + a3)(b1 + b2)  <-- notice a1+a3!
        # m6 = (a1 - a3)(b1 - b2)
        # m7 = (a0 + a2)(b0 - b3)
        # m8 = (a0 - a2)(b0 + b3)
        W = np.array([
            [ 1,  0,  1,  0,  0,  0,  1,  1],  # a0
            [ 1,  0, -1,  0,  1,  1,  0,  0],  # a1
            [ 0, -1,  0,  1,  0,  0,  1, -1],  # a2
            [ 0,  1,  0,  1,  1, -1,  0,  0],  # a3
        ], dtype=np.float64)
        V = np.array([
            [ 1,  0,  0,  1,  0,  0,  1,  1],  # b0
            [ 1,  0,  0, -1,  1,  1,  0,  0],  # b1
            [ 0,  1,  1,  0,  1, -1,  0,  0],  # b2
            [ 0, -1,  1,  0,  0,  0, -1,  1],  # b3
        ], dtype=np.float64)
        for m in range(8):
            M[:, m] = np.outer(W[:, m], V[:, m]).reshape(16)
        for i in range(4):
            rhs = T_H[:, i, :].reshape(16)
            sol, _, _, _ = np.linalg.lstsq(M, rhs, rcond=None)
            U[i, :] = sol
        T_rec = np.einsum("sm,im,jm->sij", W, U, V)
        err = np.linalg.norm(T_H - T_rec)
    assert err < 1e-13, f"T_H rank-8 construction failed: err={err}"
    return W, U, V, T_H


def build_s2_rank12():
    """Exact rank-12 real decomposition of S_2 = (I_8, L_{e_1}) ~ C^4."""
    S2 = canonical_sk_slices(2)
    # L_{e_1} decomposes R^8 into 4 orthogonal 2D invariant planes.
    # For each 2x2 complex multiplication block:
    # [[a0, -a1], [a1, a0]] @ [b0, b1] = [a0 b0 - a1 b1, a1 b0 + a0 b1]
    # Gauss 3-mult:
    #   m0 = a0 * b0
    #   m1 = a1 * b1
    #   m2 = (a0 + a1) * (b0 + b1)
    #   c0 = m0 - m1, c1 = m2 - m0 - m1
    W_c = np.array([[1, 0, 1], [0, 1, 1]], dtype=np.float64)
    U_c = np.array([[1, -1, 0], [-1, -1, 1]], dtype=np.float64)
    V_c = np.array([[1, 0, 1], [0, 1, 1]], dtype=np.float64)

    # Find orthogonal basis Q putting L_{e_1} into 4 standard 2x2 J blocks
    J1 = S2[1]
    basis = []
    remaining = np.eye(8)
    used = np.zeros((8, 0))
    for _ in range(4):
        # pick first unit vector orthogonal to used
        for col in range(8):
            v = remaining[:, col].copy()
            if used.shape[1] > 0:
                v -= used @ (used.T @ v)
            if np.linalg.norm(v) > 0.1:
                v /= np.linalg.norm(v)
                jv = J1 @ v
                basis.append(v)
                basis.append(jv)
                used = np.column_stack(basis)
                break
    Q = np.column_stack(basis)  # Q^T J1 Q = block_diag([[0,-1],[1,0]] x 4)
    assert np.linalg.norm(Q.T @ Q - np.eye(8)) < 1e-14

    W = np.zeros((2, 12), dtype=np.float64)
    U_loc = np.zeros((8, 12), dtype=np.float64)
    V_loc = np.zeros((8, 12), dtype=np.float64)
    for b in range(4):
        W[:, 3*b:3*b+3] = W_c
        U_loc[2*b:2*b+2, 3*b:3*b+3] = U_c
        V_loc[2*b:2*b+2, 3*b:3*b+3] = V_c
    U = Q @ U_loc
    V = Q @ V_loc
    S2_rec = np.einsum("sm,im,jm->sij", W, U, V)
    err = np.linalg.norm(S2 - S2_rec)
    assert err < 1e-13, f"S_2 rank-12 failed: err={err}"
    return W, U, V, err


def build_tau_rank7():
    """Exact rank-7 real decomposition of 3-slice quaternion tensor tau (3x4x4).

    Obtained from the rank-8 decomposition of T_H by restricting a to the 3D
    hyperplane orthogonal to W[:, 1] (so multiplication #1 vanishes identically),
    then left-multiplying by L_{conj(u_0)} to restore standard (I_4, L_i, L_j).
    """
    W8, U8, V8, T_H = de_groote_quat_rank8()
    # Pick an orthonormal basis of the 3D hyperplane ker(W8[:, 1]^T):
    # W8[:, 1] = [0, 0, -1, 1]^T -> hyperplane is a2 == a3.
    # Orthonormal basis: u0 = e0, u1 = e1, u2 = (e2 + e3) / sqrt(2)
    B = np.array([
        [1, 0, 0, 0],
        [0, 1, 0, 0],
        [0, 0, 1/np.sqrt(2), 1/np.sqrt(2)],
    ], dtype=np.float64)  # (3, 4), rows are u0, u1, u2

    # Restricted W: W_sub = B @ W8 -> column 1 is identically 0!
    W_sub = B @ W8
    assert np.linalg.norm(W_sub[:, 1]) < 1e-15
    keep = [0, 2, 3, 4, 5, 6, 7]
    W7 = W_sub[:, keep]
    U7_rot = U8[:, keep]
    V7_rot = V8[:, keep]

    # T_sub[s] = sum_t B[s, t] T_H[t] has slices (I_4, L_i, L_{(j+k)/sqrt(2)}).
    # Rotate b-space / output-space by the quaternion automorphism mapping
    # (1, i, (j+k)/sqrt(2)) -> (1, i, j): namely rotation in (j, k)-plane by -pi/4.
    c = 1.0 / np.sqrt(2.0)
    R = np.array([
        [1, 0, 0, 0],
        [0, 1, 0, 0],
        [0, 0, c, c],
        [0, 0, -c, c],
    ], dtype=np.float64)
    # Check: R L_{(j+k)/sqrt(2)} R^T == L_j and R L_i R^T == L_i
    U7 = R @ U7_rot
    V7 = R @ V7_rot

    tau = T_H[:3]
    tau_rec = np.einsum("sm,im,jm->sij", W7, U7, V7)
    err = np.linalg.norm(tau - tau_rec)
    assert err < 1e-13, f"tau rank-7 failed: err={err}"
    return W7, U7, V7, err


def build_s3_rank14():
    """Exact rank-14 real decomposition of S_3 = (I_8, L_{e_1}, L_{e_2}) ~ tau + tau."""
    S3 = canonical_sk_slices(3)
    W7, U7, V7, _ = build_tau_rank7()
    # In Cayley-Dickson octonions, e_0..e_3 is H and e_4..e_7 is H*e_4.
    # For x in H (so x_4..x_7 = 0), x * (c, d) = (x*c, d*x) = (L_x c, R_x d).
    # Note: for x in span(1, i, j), L_x on first 4 coords is tau,
    # and R_x on last 4 coords is tau^opp, which is isomorphic to tau via conjugation C = diag(1,-1,-1,-1)!
    # Because conj(d * x) = conj(x) * conj(d):
    #   R_x d = C L_{conj(x)} C d.
    # Since x = a0 + a1 i + a2 j, conj(x) = a0 - a1 i - a2 j.
    # So on the second 4 coords, negate W rows 1, 2 and conjugate U, V by C!
    C = np.diag([1.0, -1.0, -1.0, -1.0])
    W7_opp = W7.copy()
    W7_opp[1:, :] *= -1.0
    U7_opp = C @ U7
    V7_opp = C @ V7

    W = np.concatenate([W7, W7_opp], axis=1)  # (3, 14)
    U = np.zeros((8, 14), dtype=np.float64)
    V = np.zeros((8, 14), dtype=np.float64)
    U[:4, :7] = U7
    V[:4, :7] = V7
    U[4:, 7:] = U7_opp
    V[4:, 7:] = V7_opp

    S3_rec = np.einsum("sm,im,jm->sij", W, U, V)
    err = np.linalg.norm(S3 - S3_rec)
    assert err < 1e-13, f"S_3 rank-14 failed: err={err}"
    return W, U, V, err


def build_s4_rank16():
    """Exact rank-16 real decomposition of S_4 = (I_8, L_{e_1}, L_{e_2}, L_{e_3}) = T_H + T_H^opp."""
    S4 = canonical_sk_slices(4)
    W8, U8, V8, _ = de_groote_quat_rank8()
    C = np.diag([1.0, -1.0, -1.0, -1.0])
    W8_opp = W8.copy()
    W8_opp[1:, :] *= -1.0
    U8_opp = C @ U8
    V8_opp = C @ V8

    W = np.concatenate([W8, W8_opp], axis=1)  # (4, 16)
    U = np.zeros((8, 16), dtype=np.float64)
    V = np.zeros((8, 16), dtype=np.float64)
    U[:4, :8] = U8
    V[:4, :8] = V8
    U[4:, 8:] = U8_opp
    V[4:, 8:] = V8_opp

    S4_rec = np.einsum("sm,im,jm->sij", W, U, V)
    err = np.linalg.norm(S4 - S4_rec)
    assert err < 1e-13, f"S_4 rank-16 failed: err={err}"
    return W, U, V, err


def main():
    rng = np.random.default_rng(20261206)
    results = {}

    # 0. Sanity check octonion normed division algebra & alternativity
    max_norm_err = 0.0
    max_alt_err = 0.0
    for _ in range(50):
        x = rng.standard_normal(8)
        y = rng.standard_normal(8)
        max_norm_err = max(max_norm_err, abs(np.linalg.norm(oct_mul(x, y)) - np.linalg.norm(x)*np.linalg.norm(y)))
        Lx = oct_left_matrix(x)
        Ly = oct_left_matrix(y)
        Lx_bar = oct_left_matrix(oct_conj(x))
        Ly_bar = oct_left_matrix(oct_conj(y))
        alt = Lx_bar @ Ly + Ly_bar @ Lx - 2.0 * np.dot(x, y) * np.eye(8)
        max_alt_err = max(max_alt_err, np.linalg.norm(alt, ord="fro"))
    results["octonion_norm_err"] = float(max_norm_err)
    results["octonion_alternativity_err"] = float(max_alt_err)
    assert max_norm_err < 1e-13 and max_alt_err < 1e-13

    # 1. Check 100 random orthonormal k-frames for k=3,4,5
    clifford_checks = {}
    for k in [3, 4, 5]:
        max_sq_err = 0.0
        max_anticomm_err = 0.0
        for _ in range(100):
            Q, _ = np.linalg.qr(rng.standard_normal((8, k)))
            L0_bar = oct_left_matrix(oct_conj(Q[:, 0]))
            Js = [L0_bar @ oct_left_matrix(Q[:, a]) for a in range(1, k)]
            for a in range(k - 1):
                sq_err = np.linalg.norm(Js[a] @ Js[a] + np.eye(8), ord="fro")
                max_sq_err = max(max_sq_err, sq_err)
                for b in range(a + 1, k - 1):
                    ac_err = np.linalg.norm(Js[a] @ Js[b] + Js[b] @ Js[a], ord="fro")
                    max_anticomm_err = max(max_anticomm_err, ac_err)
        clifford_checks[f"k={k}"] = {
            "trials": 100,
            "max_sq_err": float(max_sq_err),
            "max_anticomm_err": float(max_anticomm_err),
            "pass": bool(max_sq_err < 1e-14 and max_anticomm_err < 1e-14),
        }
        assert max_sq_err < 1e-14 and max_anticomm_err < 1e-14, f"Clifford check failed for k={k}"
    results["clifford_checks"] = clifford_checks

    # 2. Check 100 random orthonormal 4-frames: tr(J1 J2 J3) = 0 and eigenvalues (+1)^4, (-1)^4
    max_trace_err = 0.0
    max_eig_err = 0.0
    target_eigs = np.array([-1.0]*4 + [1.0]*4)
    for _ in range(100):
        Q, _ = np.linalg.qr(rng.standard_normal((8, 4)))
        L0_bar = oct_left_matrix(oct_conj(Q[:, 0]))
        J1 = L0_bar @ oct_left_matrix(Q[:, 1])
        J2 = L0_bar @ oct_left_matrix(Q[:, 2])
        J3 = L0_bar @ oct_left_matrix(Q[:, 3])
        P = J1 @ J2 @ J3
        max_trace_err = max(max_trace_err, abs(np.trace(P)))
        # P is symmetric orthogonal (since J_a are skew-symmetric and pairwise anticommute:
        # (J1 J2 J3)^T = J3^T J2^T J1^T = (-J3)(-J2)(-J1) = -J3 J2 J1 = +J1 J2 J3!)
        eigs = np.sort(np.linalg.eigvalsh(P))
        max_eig_err = max(max_eig_err, float(np.max(np.abs(eigs - target_eigs))))
    results["s4_volume_element_check"] = {
        "trials": 100,
        "max_trace_err": float(max_trace_err),
        "max_eig_err": float(max_eig_err),
        "pass": bool(max_trace_err < 1e-13 and max_eig_err < 1e-13),
    }
    assert max_trace_err < 1e-13 and max_eig_err < 1e-13

    # 3. Construct and verify explicit baseline decompositions
    _, _, _, err_s2 = build_s2_rank12()
    _, _, _, err_tau = build_tau_rank7()
    _, _, _, err_s3 = build_s3_rank14()
    _, _, _, err_s4 = build_s4_rank16()
    results["baseline_decompositions"] = {
        "S_2_r12_fro_err": float(err_s2),
        "tau_r7_fro_err": float(err_tau),
        "S_3_r14_fro_err": float(err_s3),
        "S_4_r16_fro_err": float(err_s4),
        "all_pass": bool(max(err_s2, err_tau, err_s3, err_s4) < 1e-13),
    }

    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "results", "phase05_verify.json")
    os.makedirs(os.path.dirname(out_path), exist_ok=True)
    with open(out_path, "w") as f:
        json.dump(results, f, indent=2)

    print(json.dumps(results, indent=2))
    print("\nALL PHASE 0.5 CHECKS PASSED!")


if __name__ == "__main__":
    main()
