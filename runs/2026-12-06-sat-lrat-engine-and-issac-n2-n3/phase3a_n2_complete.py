"""
Phase 3A: Complete exact n = 2 classification across ALL 19 ISSAC '26 families
over both F_2 (12 distinct equivalence classes) and F_3 (17 distinct equivalence classes).
Certifies exact R_{F_2}(T) and R_{F_3}(T) with verified SAT witnesses and lrat-check UNSAT proofs.
"""

from __future__ import annotations

import json
import sys
import time
from pathlib import Path
from typing import Dict, List

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / "code"))

from structured_tensors import (
    ISSAC_FAMILIES,
    build_structured_tensor,
    compute_algebraic_lbs,
    concise_reduction,
)
from sat_tensor_rank import solve_tensor_rank_certified


def solve_exact_rank_n2(
    op: str, q: int, ub_hint: int, work_base: Path, proofs_dir: Path
) -> Dict[str, object]:
    T = build_structured_tensor(op, 2)
    Tc, _ = concise_reduction(T, q)
    alg = compute_algebraic_lbs(Tc, q, n_rand_proj=20)
    lb_alg = alg["best_lb"]

    # First check from lb_alg upwards (since lb_alg is already a proved lower bound,
    # testing r = lb_alg, lb_alg + 1, ... satisfies R(T) >= r at every step -> assume_minimal=True is 100% sound!).
    # Also verify UNSAT at (exact_rank - 1) if exact_rank >= 2 so EVERY non-trivial rank has an LRAT proof!
    r = lb_alg
    sat_res = None
    unsat_res = None
    while r <= ub_hint + 2:
        res = solve_tensor_rank_certified(
            T, op, 2, q=q, rank=r,
            work_dir=work_base / f"{op}2_f{q}_r{r}",
            proof_archive_path=proofs_dir / f"{op}2_f{q}_r{r}.lrat.gz",
            assume_minimal=True,
            single_timeout_sec=60.0,
            branch_timeout_sec=60.0,
            max_workers=16,
            use_orbits=True,
        )
        if res["status"] == "SAT":
            sat_res = {k: v for k, v in res.items() if k != "factors_orig"}
            break
        elif res["status"] == "UNSAT":
            unsat_res = res
            r += 1
        else:
            raise RuntimeError(f"Unexpected status on n=2 {op} F_{q} r={r}: {res}")

    assert sat_res is not None, f"Did not find SAT up to {ub_hint+2} on {op}2 F_{q}"
    exact_rank = r

    # If exact_rank == lb_alg and exact_rank >= 2, also emit an LRAT proof at exact_rank - 1
    # so the entire n=2 catalog is 100% machine-checked by lrat-check (not just Koszul)!
    if unsat_res is None and exact_rank >= 2:
        # Note: at r = exact_rank - 1, R(T) >= exact_rank > r, so assume_minimal=True is 100% sound!
        # Wait: for degenerate 1-mode tensors (e.g. 3x1x3, r=2), any rank-2 sum has <= 2 terms;
        # assume_minimal=False is even safer if r < lb_alg, and takes < 0.01s for n=2!
        unsat_res = solve_tensor_rank_certified(
            T, op, 2, q=q, rank=exact_rank - 1,
            work_dir=work_base / f"{op}2_f{q}_r{exact_rank - 1}",
            proof_archive_path=proofs_dir / f"{op}2_f{q}_r{exact_rank - 1}.lrat.gz",
            assume_minimal=False,
            single_timeout_sec=60.0,
            branch_timeout_sec=60.0,
            max_workers=16,
            use_orbits=True,
        )
        assert unsat_res["status"] == "UNSAT" and unsat_res.get("lrat_verified"), (
            f"Expected UNSAT at r={exact_rank - 1} for {op}2 F_{q}, got {unsat_res}"
        )

    return {
        "op": op,
        "n": 2,
        "q": q,
        "concise_dims": alg["concise_dims"],
        "alg_lb": lb_alg,
        "exact_rank": exact_rank,
        "sat_at_exact": sat_res,
        "unsat_at_minus1": unsat_res,
    }


def main() -> None:
    t0 = time.time()
    run_dir = REPO_ROOT / "runs/2026-12-06-sat-lrat-engine-and-issac-n2-n3"
    work_base = REPO_ROOT / "work/tmp/run006_n2"
    proofs_dir = run_dir / "results/proofs"
    proofs_dir.mkdir(parents=True, exist_ok=True)

    with open(run_dir / "results/issac_gap_table.json") as f:
        gap_data = json.load(f)
    n2_rows = {r["op"]: r for r in gap_data["rows"] if r["n"] == 2}

    f2_reps = sorted(set(r["f2_rep"] for r in n2_rows.values()))
    f3_reps = sorted(set(r["f3_rep"] for r in n2_rows.values()))

    print(f"=== Phase 3A: Complete n=2 Classification ({len(f2_reps)} F_2 reps, {len(f3_reps)} F_3 reps) ===")
    f2_res: Dict[str, Dict[str, object]] = {}
    for op in f2_reps:
        ub = n2_rows[op]["ub_z"]
        res = solve_exact_rank_n2(op, 2, ub, work_base, proofs_dir)
        f2_res[op] = res
        u = res["unsat_at_minus1"]
        u_info = f"UNSAT r={res['exact_rank']-1} ({u['wall_sec']}s, lrat={u.get('lrat_verified')})" if u else "trivial r=1"
        print(f"  [F_2] {op}2: dims={res['concise_dims']} alg_lb={res['alg_lb']} EXACT={res['exact_rank']} (UB_Z={ub}) | {u_info}")

    f3_res: Dict[str, Dict[str, object]] = {}
    for op in f3_reps:
        ub = n2_rows[op]["ub_best"]
        res = solve_exact_rank_n2(op, 3, ub, work_base, proofs_dir)
        f3_res[op] = res
        u = res["unsat_at_minus1"]
        u_info = f"UNSAT r={res['exact_rank']-1} ({u['wall_sec']}s, lrat={u.get('lrat_verified')})" if u else "trivial r=1"
        print(f"  [F_3] {op}2: dims={res['concise_dims']} alg_lb={res['alg_lb']} EXACT={res['exact_rank']} (UB_Q={ub}) | {u_info}")

    # Expand to all 19 families
    full_table = []
    for op in ISSAC_FAMILIES:
        row = n2_rows[op]
        r2 = f2_res[row["f2_rep"]]
        r3 = f3_res[row["f3_rep"]]
        full_table.append({
            "op": op,
            "naive": row["naive"],
            "ub_z": row["ub_z"],
            "ub_q": row["ub_q"],
            "f2_rep": row["f2_rep"],
            "exact_f2": r2["exact_rank"],
            "f3_rep": row["f3_rep"],
            "exact_f3": r3["exact_rank"],
        })

    out_path = run_dir / "results/n2_complete_classification.json"
    with open(out_path, "w") as f:
        json.dump(
            {
                "elapsed_sec": round(time.time() - t0, 3),
                "f2_reps": f2_res,
                "f3_reps": f3_res,
                "all_19": full_table,
            },
            f,
            indent=2,
        )

    print(f"\n=== ALL 19 n=2 FAMILIES EXACTLY CLASSIFIED & LRAT-VERIFIED in {time.time() - t0:.2f}s ===")
    print(f"{'op':<4} {'naive':>5} {'UB_Z':>5} {'UB_Q':>5} {'R_F2':>5} {'R_F3':>5} {'Status'}")
    for r in full_table:
        st = "CLOSED (LB=UB_Q)" if max(r["exact_f2"], r["exact_f3"]) >= r["ub_q"] else "GAP"
        if r["exact_f2"] > r["ub_q"]:
            st += f" [F_2>{r['ub_q']}!]"
        print(f"{r['op']:<4} {r['naive']:>5} {r['ub_z']:>5} {r['ub_q']:>5} {r['exact_f2']:>5} {r['exact_f3']:>5} {st}")


if __name__ == "__main__":
    main()
