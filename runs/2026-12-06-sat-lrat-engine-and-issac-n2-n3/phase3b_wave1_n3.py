"""
Phase 3B (Wave 1): Certified SAT / LRAT sweep on the smallest & tightest n = 3
ISSAC '26 structured matrix multiplication families over F_2 and F_3.
Saves incremental JSON after every job.
"""

from __future__ import annotations

import json
import sys
import time
from pathlib import Path
from typing import Dict, List, Tuple

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / "code"))

from structured_tensors import build_structured_tensor
from sat_tensor_rank import solve_tensor_rank_certified


def main() -> None:
    t0 = time.time()
    run_dir = REPO_ROOT / "runs/2026-12-06-sat-lrat-engine-and-issac-n2-n3"
    work_base = REPO_ROOT / "work/tmp/run006_n3_w1"
    proofs_dir = run_dir / "results/proofs"
    proofs_dir.mkdir(parents=True, exist_ok=True)
    out_path = run_dir / "results/n3_wave1_results.json"

    # Ordered list of (op, q, start_r, max_r, single_to, branch_to)
    # Every start_r == LB_alg (so R(T) >= r holds unconditionally at start_r,
    # and increments only after certified UNSAT -> assume_minimal=True is 100% sound!).
    jobs: List[Tuple[str, int, int, int, float, float]] = [
        ("kt", 2, 5, 5, 20.0, 60.0),   # LB2=5, UB_Z=6
        ("kk", 2, 8, 8, 20.0, 60.0),   # LB2=8, UB_Z=9
        ("uu", 2, 8, 9, 20.0, 90.0),   # LB2=8, UB=10 (14 orbits)
        ("uk", 2, 9, 10, 20.0, 90.0),  # LB2=9, UB_Q=10, UB_Z=11 (7 orbits)
        ("sk", 2, 9, 10, 20.0, 90.0),  # LB2=9, UB=11 (3 orbits)
        ("st", 2, 9, 10, 20.0, 60.0),  # LB2=9, UB_Q=10, UB_Z=11 (63 orbits)
        ("uu", 3, 8, 9, 20.0, 90.0),   # LB3=8, UB=10 (14 orbits)
        ("uk", 3, 9, 9, 20.0, 90.0),   # LB3=9, UB_Q=10 (7 orbits)
        ("sk", 3, 9, 10, 20.0, 90.0),  # LB3=9, UB=11 (3 orbits)
        ("st", 3, 9, 9, 20.0, 60.0),   # LB3=9, UB_Q=10 (124 orbits)
        ("wt", 3, 9, 10, 20.0, 60.0),  # LB3=9, UB=11 (124 orbits)
    ]

    records: List[Dict[str, object]] = []

    for op, q, start_r, max_r, single_to, branch_to in jobs:
        T = build_structured_tensor(op, 3)
        for r in range(start_r, max_r + 1):
            label = f"{op}3_f{q}_r{r}"
            print(f"\n>>> [{label}] starting (single={single_to}s, branch={branch_to}s) ...", flush=True)
            res = solve_tensor_rank_certified(
                T, op, 3, q=q, rank=r,
                work_dir=work_base / label,
                proof_archive_path=proofs_dir / f"{label}.lrat.gz",
                assume_minimal=True,
                single_timeout_sec=single_to,
                branch_timeout_sec=branch_to,
                max_workers=16,
                use_orbits=True,
            )
            rec = {"label": label, "op": op, "n": 3, "q": q, "r": r}
            for k, v in res.items():
                if k != "factors_orig":
                    rec[k] = v
            if res["status"] == "SAT":
                # Save compact witness factors in a separate compact file or inline (small for n=3!)
                rec["witness_saved"] = True
                wpath = run_dir / f"results/witness_{label}.json"
                with open(wpath, "w") as wf:
                    json.dump({"op": op, "n": 3, "q": q, "r": r, "factors_orig": res["factors_orig"]}, wf)
            records.append(rec)
            print(f"<<< [{label}] {rec['status']} | mode={rec.get('mode')} | wall={rec.get('wall_sec')}s | conflicts={rec.get('conflicts')} | lrat={rec.get('lrat_verified')}", flush=True)

            # Save incrementally
            with open(out_path, "w") as f:
                json.dump({"elapsed_sec": round(time.time() - t0, 2), "records": records}, f, indent=2)

            # Stop ascending r for this (op, q) if SAT or TIMEOUT
            if res["status"] != "UNSAT":
                break

    print(f"\n=== Wave 1 complete in {time.time() - t0:.2f}s ===")


if __name__ == "__main__":
    main()
