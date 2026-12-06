"""
Phase 1: Run Verified Zero-Garbage Corner Peeling + Base-Core Recognition + Peeled Koszul
across ALL 19 ISSAC '26 structured matrix multiplication families for n = 2, 3, 4 over F_2 and F_3.
Saves `results/peeled_issac_gap_table.json` and prints the updated algebraic scorecard.
"""

from __future__ import annotations

import json
import sys
import time
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / "code"))

from structured_tensors import ISSAC_FAMILIES, build_structured_tensor
from peeling import analyze_tensor_with_peeling


def main() -> None:
    t0 = time.time()
    run_dir = REPO_ROOT / "runs/2026-12-06-peeling-and-cubing-issac-n3-n4"
    out_dir = run_dir / "results"
    out_dir.mkdir(parents=True, exist_ok=True)

    # Reuse exact UB catalog from Run 006 gap table
    r006_gap_path = REPO_ROOT / "runs/2026-12-06-sat-lrat-engine-and-issac-n2-n3/results/issac_gap_table.json"
    with open(r006_gap_path) as f:
        r006_rows = {(r["op"], r["n"]): r for r in json.load(f)["rows"]}

    results = []
    for n in (2, 3, 4):
        for op in ISSAC_FAMILIES:
            T = build_structured_tensor(op, n)
            old = r006_rows[(op, n)]
            p2 = analyze_tensor_with_peeling(T, q=2, try_lossy=True, n_rand_proj=30)
            p3 = analyze_tensor_with_peeling(T, q=3, try_lossy=True, n_rand_proj=30)

            old_lb2 = old["f2"]["best_lb"]
            old_lb3 = old["f3"]["best_lb"]
            new_lb2 = max(old_lb2, p2["best_peeled_lb"])
            new_lb3 = max(old_lb3, p3["best_peeled_lb"])

            results.append({
                "op": op,
                "n": n,
                "raw_dims": old["raw_dims"],
                "naive": old["naive"],
                "ub_z": old["ub_z"],
                "ub_q": old["ub_q"],
                "ub_best": old["ub_best"],
                "f2_rep": old["f2_rep"],
                "f3_rep": old["f3_rep"],
                "old_alg_lb2": old_lb2,
                "old_alg_lb3": old_lb3,
                "new_alg_lb2": new_lb2,
                "new_alg_lb3": new_lb3,
                "jump_lb2": new_lb2 - old_lb2,
                "jump_lb3": new_lb3 - old_lb3,
                "peel_f2": p2,
                "peel_f3": p3,
            })

    out_path = out_dir / "peeled_issac_gap_table.json"
    with open(out_path, "w") as f:
        json.dump(
            {"elapsed_sec": round(time.time() - t0, 2), "rows": results},
            f,
            indent=2,
        )

    for n in (3, 4):
        print(f"\n=== PEELED ALGEBRAIC SCORECARD (n = {n}) ===")
        print(
            f"{'op':<4} {'UB_Z':>4} {'UB_Q':>4} | {'peel2':>5} {'core2':<10} {'old2->new2':<11} | "
            f"{'peel3':>5} {'core3':<10} {'old3->new3':<11} | {'Status / Method'}"
        )
        print("-" * 112)
        closed_q = 0
        sub = [r for r in results if r["n"] == n]
        sub.sort(key=lambda r: (r["ub_best"] - max(r["new_alg_lb2"], r["new_alg_lb3"]), r["ub_best"], r["op"]))
        for r in sub:
            p2, p3 = r["peel_f2"], r["peel_f3"]
            c2 = "x".join(map(str, p2["core_dims"]))
            c3 = "x".join(map(str, p3["core_dims"]))
            j2 = f"{r['old_alg_lb2']}->{r['new_alg_lb2']}" + (f"(+{r['jump_lb2']})" if r["jump_lb2"] > 0 else "")
            j3 = f"{r['old_alg_lb3']}->{r['new_alg_lb3']}" + (f"(+{r['jump_lb3']})" if r["jump_lb3"] > 0 else "")
            is_closed_q = (r["new_alg_lb3"] >= r["ub_q"])
            if is_closed_q:
                closed_q += 1
            tag = "CLOSED(Q)" if is_closed_q else f"gapQ={r['ub_q'] - r['new_alg_lb3']}"
            meth = p3["best_method"] if r["new_alg_lb3"] >= r["new_alg_lb2"] else p2["best_method"]
            print(
                f"{r['op']:<4} {r['ub_z']:>4} {r['ub_q']:>4} | {p2['lossless_peel_cost']:>5} {c2:<10} {j2:<11} | "
                f"{p3['lossless_peel_cost']:>5} {c3:<10} {j3:<11} | {tag:<10} {meth}"
            )
        print(f"--> n={n} algebraically CLOSED over F_3/Q: {closed_q} / 19")

    print(f"\nSaved {out_path} in {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()
