#!/usr/bin/env python3
"""Phase 1: High-Precision Numerical Falsification & Landscape Mapping (CPU FP64).

Runs parallel FP64 Levenberg-Marquardt with analytic Jacobian across 12 CPU workers
for:
  - Controls: (S_3, r=14), (S_4, r=16)
  - Targets:  (S_3, r=13), (S_4, r=14), (S_4, r=15), (S_5, r=15), (S_5, r=16), (S_5, r=17)

Two regimes per target (>= 200 independent random starts each):
  (a) Unregularized FP64 LM
  (b) Homotopy norm-regularized LM (lambda annealed from 1e-2 down to 0)

Any start hitting residual < 1e-10 with bounded balanced norm (< 1e3) is polished
in 100-digit arithmetic (mpmath) to strictly distinguish exact real solutions from
border-rank swamps.
"""

import json
import os
import sys
import time
from concurrent.futures import ProcessPoolExecutor, as_completed

# Force single-threaded BLAS per worker before importing numpy
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"
os.environ["NUMEXPR_NUM_THREADS"] = "1"

import numpy as np
import mpmath as mp

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from verify_clifford_slices import canonical_sk_slices


def unpack_factors(x: np.ndarray, k: int, r: int):
    """Unpack flat vector x into W (k, r), U (8, r), V (8, r)."""
    nW = k * r
    nU = 8 * r
    W = x[:nW].reshape(k, r)
    U = x[nW:nW + nU].reshape(8, r)
    V = x[nW + nU:].reshape(8, r)
    return W, U, V


def balance_factors(W: np.ndarray, U: np.ndarray, V: np.ndarray):
    """Gauge-balance each rank-1 term so ||w_m|| = ||u_m|| = ||v_m|| = (||w_m||||u_m||||v_m||)^{1/3}."""
    W = W.copy()
    U = U.copy()
    V = V.copy()
    nw = np.linalg.norm(W, axis=0)
    nu = np.linalg.norm(U, axis=0)
    nv = np.linalg.norm(V, axis=0)
    g = np.cbrt(nw * nu * nv)
    eps = 1e-30
    mask = g > eps
    W[:, mask] *= (g[mask] / np.maximum(nw[mask], eps))
    U[:, mask] *= (g[mask] / np.maximum(nu[mask], eps))
    V[:, mask] *= (g[mask] / np.maximum(nv[mask], eps))
    return W, U, V


def residual_and_jacobian(x: np.ndarray, T_flat: np.ndarray, k: int, r: int):
    """Compute residual r = vec(T_hat - T) of shape (64*k,) and analytic Jacobian J of shape (64*k, (k+16)*r)."""
    W, U, V = unpack_factors(x, k, r)
    # T_hat[s, i, j] = sum_m W[s, m] U[i, m] V[j, m]
    # Compute UV_m[i, j] = U[i, m] V[j, m] -> shape (8, 8, r)
    UV = U[:, None, :] * V[None, :, :]  # (8, 8, r)
    # T_hat = tensordot(W, UV, axes=([1], [2])) -> (k, 8, 8)
    T_hat = np.tensordot(W, UV, axes=([1], [2]))
    res = T_hat.reshape(-1) - T_flat

    m_eq = 64 * k
    nW = k * r
    nU = 8 * r
    nV = 8 * r
    J = np.zeros((m_eq, nW + nU + nV), dtype=np.float64)

    # dT_hat[s, i, j] / dW[s', m] = delta_{s, s'} * U[i, m] * V[j, m]
    UV_flat = UV.reshape(64, r)
    for s in range(k):
        J[64*s:64*(s+1), s*r:(s+1)*r] = UV_flat

    # dT_hat[s, i, j] / dU[i', m] = delta_{i, i'} * W[s, m] * V[j, m]
    # Vectorized via reshaped view of J_U: shape (k, 8, 8, 8, r)
    # Simpler and fast: loop over i in range(8)
    WV = W[:, None, :] * V[None, :, :]  # (k, 8, r) -> (s, j, m)
    J_U = J[:, nW:nW + nU].reshape(k, 8, 8, 8, r)
    for i in range(8):
        J_U[:, i, :, i, :] = WV

    # dT_hat[s, i, j] / dV[j', m] = delta_{j, j'} * W[s, m] * U[i, m]
    WU = W[:, None, :] * U[None, :, :]  # (k, 8, r) -> (s, i, m)
    J_V = J[:, nW + nU:].reshape(k, 8, 8, 8, r)
    for j in range(8):
        J_V[:, :, j, j, :] = WU

    return res, J


def lm_stage(x0: np.ndarray, T_flat: np.ndarray, k: int, r: int,
             lam: float = 0.0, max_iter: int = 250, tol: float = 1e-14):
    """Run damped Gauss-Newton / Levenberg-Marquardt minimizing ||res||^2 + lam * ||x||^2."""
    x = x0.copy()
    n = x.size
    mu = 1e-3
    res, J = residual_and_jacobian(x, T_flat, k, r)
    cost = float(np.dot(res, res) + lam * np.dot(x, x))
    eye_n = np.eye(n, dtype=np.float64)

    for it in range(max_iter):
        res_norm = float(np.linalg.norm(res))
        if lam == 0.0 and res_norm < tol:
            break
        JTJ = J.T @ J
        g = J.T @ res
        if lam > 0.0:
            JTJ_reg = JTJ + lam * eye_n
            g_reg = g + lam * x
        else:
            JTJ_reg = JTJ
            g_reg = g

        # Check gradient norm
        if np.linalg.norm(g_reg) < 1e-13 and (lam > 0.0 or res_norm < 1e-12):
            break

        # Adaptive LM damping
        accepted = False
        for _ in range(12):
            A = JTJ_reg + mu * eye_n
            try:
                L = np.linalg.cholesky(A)
                y = np.linalg.solve(L, -g_reg)
                dx = np.linalg.solve(L.T, y)
            except np.linalg.LinAlgError:
                mu = min(mu * 10.0, 1e12)
                continue

            x_new = x + dx
            W_n, U_n, V_n = unpack_factors(x_new, k, r)
            T_hat_n = np.tensordot(W_n, U_n[:, None, :] * V_n[None, :, :], axes=([1], [2]))
            res_new = T_hat_n.reshape(-1) - T_flat
            cost_new = float(np.dot(res_new, res_new) + lam * np.dot(x_new, x_new))

            if cost_new < cost:
                x = x_new
                cost = cost_new
                res, J = residual_and_jacobian(x, T_flat, k, r)
                mu = max(mu * 0.3, 1e-14)
                accepted = True
                if np.linalg.norm(dx) < 1e-14 * (1.0 + np.linalg.norm(x)):
                    return x, res, J, it + 1
                break
            else:
                mu = min(mu * 5.0, 1e12)

        if not accepted:
            break

    return x, res, J, max_iter


def run_single_start(args):
    """Worker function for a single (target, regime, seed) start."""
    k, r, regime, seed = args
    T = canonical_sk_slices(k)
    T_flat = T.reshape(-1)
    rng = np.random.default_rng(seed)

    # Balanced random initialization ~ N(0, 0.5)
    n = (k + 16) * r
    x = rng.normal(0.0, 0.5, size=n)

    if regime == "unreg":
        x, res, J, iters = lm_stage(x, T_flat, k, r, lam=0.0, max_iter=350, tol=1e-14)
    elif regime == "homotopy":
        # Anneal lambda from 1e-2 down to 0
        schedule = [
            (1e-2, 60),
            (1e-3, 60),
            (1e-4, 60),
            (1e-5, 60),
            (1e-6, 60),
            (0.0, 250),
        ]
        iters = 0
        for lam, mi in schedule:
            x, res, J, it = lm_stage(x, T_flat, k, r, lam=lam, max_iter=mi, tol=1e-14)
            iters += it
            # Balance factors between stages to prevent gauge drift
            W, U, V = balance_factors(*unpack_factors(x, k, r))
            x = np.concatenate([W.reshape(-1), U.reshape(-1), V.reshape(-1)])
        res, J = residual_and_jacobian(x, T_flat, k, r)
    else:
        raise ValueError(f"Unknown regime: {regime}")

    res_norm = float(np.linalg.norm(res))
    W, U, V = unpack_factors(x, k, r)
    raw_max_norm = float(max(np.linalg.norm(W), np.linalg.norm(U), np.linalg.norm(V)))
    Wb, Ub, Vb = balance_factors(W, U, V)
    bal_max_norm = float(max(np.linalg.norm(Wb), np.linalg.norm(Ub), np.linalg.norm(Vb)))
    bal_max_col = float(max(
        np.max(np.linalg.norm(Wb, axis=0)),
        np.max(np.linalg.norm(Ub, axis=0)),
        np.max(np.linalg.norm(Vb, axis=0)),
    ))

    # Compute smallest 15 singular values of J at balanced point
    xb = np.concatenate([Wb.reshape(-1), Ub.reshape(-1), Vb.reshape(-1)])
    _, Jb = residual_and_jacobian(xb, T_flat, k, r)
    svals = np.linalg.svd(Jb, compute_uv=False)
    smallest_15 = [float(v) for v in svals[-15:][::-1]] if svals.size >= 15 else [float(v) for v in svals[::-1]]

    return {
        "seed": seed,
        "res_norm": res_norm,
        "raw_max_norm": raw_max_norm,
        "bal_max_norm": bal_max_norm,
        "bal_max_col": bal_max_col,
        "iters": iters,
        "smallest_15_sv": smallest_15,
        "x_bal": xb,
    }


def polish_mpmath(x_init: np.ndarray, k: int, r: int, dps: int = 100, steps: int = 8):
    """Polish candidate solution in high-precision mpmath arithmetic via minimum-norm Gauss-Newton."""
    mp.mp.dps = dps
    T = canonical_sk_slices(k)
    m_eq = 64 * k
    n_var = (k + 16) * r
    nW = k * r
    nU = 8 * r

    T_mp = [mp.mpf(float(v)) for v in T.reshape(-1)]
    x = [mp.mpf(float(v)) for v in x_init]

    def eval_res_jac(xv):
        # Extract W, U, V
        W = [[xv[s*r + m] for m in range(r)] for s in range(k)]
        U = [[xv[nW + i*r + m] for m in range(r)] for i in range(8)]
        V = [[xv[nW + nU + j*r + m] for m in range(r)] for j in range(8)]

        res = [mp.mpf(0)] * m_eq
        J = mp.matrix(m_eq, n_var)
        idx = 0
        for s in range(k):
            Ws = W[s]
            for i in range(8):
                Ui = U[i]
                for j in range(8):
                    Vj = V[j]
                    val = mp.mpf(0)
                    for m in range(r):
                        u_v = Ui[m] * Vj[m]
                        val += Ws[m] * u_v
                        J[idx, s*r + m] = u_v
                        J[idx, nW + i*r + m] = Ws[m] * Vj[m]
                        J[idx, nW + nU + j*r + m] = Ws[m] * Ui[m]
                    res[idx] = val - T_mp[idx]
                    idx += 1
        return res, J

    history = []
    for step in range(steps):
        res, J = eval_res_jac(x)
        rnorm = mp.sqrt(sum(v*v for v in res))
        xnorm = mp.sqrt(sum(v*v for v in x))
        history.append((step, float(rnorm), float(xnorm)))
        if rnorm < mp.mpf("1e-80"):
            break
        # Minimum-norm Gauss-Newton step: dx = -J^T (J J^T + eps I)^{-1} r
        # Wait: m_eq <= n_var usually, or use (J^T J + reg I) dx = -J^T r
        # Here m_eq (192..320) < n_var (247..357), so J J^T is smaller AND
        # solves the exact underdetermined Newton system!
        # Use small Tikhonov reg = max(rnorm^2, 1e-180) for safety
        JT = J.T
        JJT = J * JT
        reg = max(rnorm * rnorm * mp.mpf("1e-2"), mp.mpf("1e-170"))
        for i in range(m_eq):
            JJT[i, i] += reg
        r_vec = mp.matrix(res)
        try:
            y = mp.lu_solve(JJT, r_vec)
        except Exception:
            break
        dx = JT * y
        x = [x[i] - dx[i] for i in range(n_var)]

    res, _ = eval_res_jac(x)
    rnorm = mp.sqrt(sum(v*v for v in res))
    xnorm = mp.sqrt(sum(v*v for v in x))
    history.append((steps, float(rnorm), float(xnorm)))
    return float(rnorm), float(xnorm), history


def main():
    n_workers = 12
    n_starts = 200

    targets = [
        # Controls
        (3, 14, "control"),
        (4, 16, "control"),
        # Falsification targets
        (3, 13, "target"),
        (4, 14, "target"),
        (4, 15, "target"),
        (5, 15, "target"),
        (5, 16, "target"),
        (5, 17, "target"),
    ]

    out_dir = os.path.join(os.path.dirname(os.path.abspath(__file__)), "results")
    os.makedirs(out_dir, exist_ok=True)
    saved_factors_dir = os.path.join(out_dir, "phase1_best_factors")
    os.makedirs(saved_factors_dir, exist_ok=True)

    summary = {}
    t_global = time.time()

    with ProcessPoolExecutor(max_workers=n_workers) as pool:
        for k, r, kind in targets:
            t0 = time.time()
            key = f"S_{k}_r{r}"
            print(f"\n=== Running {key} ({kind}) | {n_starts} starts x 2 regimes on {n_workers} cores ===", flush=True)
            target_res = {"k": k, "r": r, "kind": kind, "regimes": {}}

            best_exact_candidate = None
            best_overall = None

            for regime_idx, regime in enumerate(["unreg", "homotopy"]):
                base_seed = 100000 * k + 1000 * r + 500 * regime_idx
                jobs = [(k, r, regime, base_seed + s) for s in range(n_starts)]
                runs = list(pool.map(run_single_start, jobs))

                res_norms = np.array([d["res_norm"] for d in runs])
                bal_norms = np.array([d["bal_max_norm"] for d in runs])
                bal_cols = np.array([d["bal_max_col"] for d in runs])

                # Classify each start:
                # exact_cand: res < 1e-10 and bal_max_norm < 1e3
                # swamp: res < 1e-4 and bal_max_norm >= 1e2 (or bal_max_norm >= 1e3)
                exact_mask = (res_norms < 1e-10) & (bal_norms < 1e3)
                swamp_mask = (bal_norms >= 1e2) & (~exact_mask)
                near_zero_high_norm = (res_norms < 1e-6) & (bal_norms >= 1e2)

                # Best bounded-norm start (bal_max_norm < 1e3)
                bounded_idx = np.where(bal_norms < 1e3)[0]
                if bounded_idx.size > 0:
                    best_b_i = int(bounded_idx[np.argmin(res_norms[bounded_idx])])
                else:
                    best_b_i = int(np.argmin(res_norms))
                best_b = runs[best_b_i]

                best_any_i = int(np.argmin(res_norms))
                best_any = runs[best_any_i]

                if best_overall is None or best_b["res_norm"] < best_overall["res_norm"]:
                    best_overall = best_b
                if exact_mask.any():
                    cand_i = int(np.where(exact_mask)[0][np.argmin(res_norms[exact_mask])])
                    cand = runs[cand_i]
                    if best_exact_candidate is None or cand["res_norm"] < best_exact_candidate["res_norm"]:
                        best_exact_candidate = cand

                regime_summary = {
                    "n_starts": n_starts,
                    "n_exact_cand": int(np.sum(exact_mask)),
                    "n_swamp_norm_ge_100": int(np.sum(swamp_mask)),
                    "n_near_zero_high_norm": int(np.sum(near_zero_high_norm)),
                    "best_bounded_res": float(best_b["res_norm"]),
                    "best_bounded_bal_norm": float(best_b["bal_max_norm"]),
                    "best_bounded_seed": int(best_b["seed"]),
                    "best_bounded_sv15": best_b["smallest_15_sv"],
                    "best_any_res": float(best_any["res_norm"]),
                    "best_any_bal_norm": float(best_any["bal_max_norm"]),
                    "median_res": float(np.median(res_norms)),
                    "median_bal_norm": float(np.median(bal_norms)),
                    "max_bal_norm": float(np.max(bal_norms)),
                    "p10_res": float(np.percentile(res_norms, 10)),
                }
                target_res["regimes"][regime] = regime_summary
                print(
                    f"  [{regime:8s}] exact_cand={regime_summary['n_exact_cand']:3d} | "
                    f"swamp(>1e2)={regime_summary['n_swamp_norm_ge_100']:3d} | "
                    f"best_bounded_res={regime_summary['best_bounded_res']:.3e} (norm={regime_summary['best_bounded_bal_norm']:.2f}) | "
                    f"best_any_res={regime_summary['best_any_res']:.3e} (norm={regime_summary['best_any_bal_norm']:.2f}) | "
                    f"med_res={regime_summary['median_res']:.3e}",
                    flush=True,
                )

            # Save best bounded factor vector for Phase 2 diagnostics
            if best_overall is not None:
                np.savez_compressed(
                    os.path.join(saved_factors_dir, f"{key}_best_bounded.npz"),
                    x_bal=best_overall["x_bal"],
                    res_norm=best_overall["res_norm"],
                    bal_max_norm=best_overall["bal_max_norm"],
                    seed=best_overall["seed"],
                )

            # 100-digit mpmath polish if any candidate hit residual < 1e-10 with bounded norm
            if best_exact_candidate is not None:
                print(f"  -> Candidate hit res={best_exact_candidate['res_norm']:.3e}, running 100-digit mpmath polish...", flush=True)
                mp_res, mp_xnorm, mp_hist = polish_mpmath(best_exact_candidate["x_bal"], k, r, dps=100, steps=6)
                target_res["mpmath_polish"] = {
                    "final_res": mp_res,
                    "final_xnorm": mp_xnorm,
                    "history": mp_hist,
                }
                if mp_res < 1e-50 and mp_xnorm < 1e4:
                    verdict = "EXACT REAL SOLUTION FOUND -> LOWER BOUND FALSIFIED" if kind == "target" else "CONTROL PASSED (EXACT)"
                else:
                    verdict = "BORDER-RANK SWAMP -> NORMS DIVERGING AS RESIDUAL -> 0"
                print(f"  -> mpmath polish: res={mp_res:.3e}, xnorm={mp_xnorm:.2f} => {verdict}", flush=True)
            else:
                # Check if any start had very small residual with high norm (swamp)
                any_swamp_zero = any(
                    target_res["regimes"][reg]["n_near_zero_high_norm"] > 0
                    for reg in ["unreg", "homotopy"]
                )
                if kind == "control":
                    verdict = "CONTROL FAILED"
                elif any_swamp_zero:
                    verdict = "SURVIVES FALSIFICATION (BORDER-RANK SWAMP DETECTED)"
                else:
                    verdict = "SURVIVES FALSIFICATION (BOUNDED FLOOR)"
                print(f"  -> Verdict: {verdict}", flush=True)

            target_res["verdict"] = verdict
            target_res["elapsed_s"] = round(time.time() - t0, 2)
            summary[key] = target_res

    total_s = round(time.time() - t_global, 2)
    out = {"total_elapsed_s": total_s, "n_workers": n_workers, "n_starts_per_regime": n_starts, "targets": summary}
    out_path = os.path.join(out_dir, "phase1_falsification.json")
    with open(out_path, "w") as f:
        json.dump(out, f, indent=2)
    print(f"\nPhase 1 complete in {total_s}s. Saved to {out_path}", flush=True)


if __name__ == "__main__":
    main()
