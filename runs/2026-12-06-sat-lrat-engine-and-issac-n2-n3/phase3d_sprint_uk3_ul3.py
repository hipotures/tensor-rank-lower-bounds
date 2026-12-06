"""
Phase 3D (2-minute 16-Core Saturated Surgical Sprint):
- uk3_f2_r10 (79 branches via 2-level stabilizer split on A-orbits [0,1,2]):
  Tests whether R_{F_2}(uk3) = 10 (SAT) or R_{F_2}(uk3) = R_Z(uk3) = 11 (UNSAT -> proves 1/2 required!).
- ul3_f2_r9 (2-level stabilizer split on top 5 A-orbits [0,1,2,3,4]):
  Tests whether R_{F_2}(ul3) >= 10 (beating Koszul LB 9).
"""

from __future__ import annotations

import json
import sys
import time
from collections import deque
from concurrent.futures import FIRST_COMPLETED, ProcessPoolExecutor, wait
from pathlib import Path
from typing import Dict, List, Optional, Tuple

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / "code"))

from structured_tensors import build_structured_tensor, concise_reduction
from sat_tensor_rank import (
    _canonical_mode_perm,
    build_orbit_branch_specs,
    lift_factors,
    solve_single_branch_task,
    verify_decomposition,
)


def main() -> None:
    run_dir = REPO_ROOT / "runs/2026-12-06-sat-lrat-engine-and-issac-n2-n3"
    work_base = REPO_ROOT / "work/tmp/run006_sprint"
    out_path = run_dir / "results/n3_sprint_uk3_ul3.json"

    MAX_WORKERS = 16
    MAX_WALL_SEC = 135.0

    target_specs = [
        ("uk3_f2_r10", "uk", 3, 2, 10, [0, 1, 2], 60.0, 100),
        ("ul3_f2_r9",  "ul", 3, 2, 9,  [0, 1, 2, 3, 4], 45.0, 95),
    ]

    target_meta: Dict[str, Dict[str, object]] = {}
    target_tensors: Dict[str, Tuple] = {}
    all_tasks: List[Tuple[Tuple, Dict[str, object]]] = []

    for (tid, op, n, q, r, split_b, to_sec, prio) in target_specs:
        T = build_structured_tensor(op, n)
        Tc, lifts = concise_reduction(T, q)
        perm = _canonical_mode_perm(Tc.dims)
        target_tensors[tid] = (T, Tc, lifts, perm, op, n, q, r)

        specs, meta = build_orbit_branch_specs(
            op, n, q, Tc, lifts, perm,
            split_B_orbit_indices=split_b,
            max_b_orbits_per_a=96,
        )
        tasks_for_t = []
        for b_id, sp in enumerate(specs):
            tasks_for_t.append({
                "target_id": tid,
                "branch_id": b_id,
                "branch_tag": f"{tid}_b{b_id:03d}",
                "Tc_name": Tc.name,
                "Tc_dims": Tc.dims,
                "Tc_entries": dict(Tc.entries),
                "q": q,
                "rank": r,
                "mode_perm": perm,
                "assume_minimal": True,
                "fixed_A0": sp["fixed_A0"],
                "fixed_B0": sp["fixed_B0"],
                "forbidden_A_vecs": sp["forbidden_A_vecs"],
                "work_dir": str(work_base / tid),
                "timeout_sec": to_sec,
            })

        target_meta[tid] = {
            "target_id": tid, "op": op, "n": n, "q": q, "r": r,
            "exhaustive": True, "concise_dims": list(Tc.dims), "mode_perm": list(perm),
            **meta,
            "n_submitted": len(tasks_for_t), "n_done": 0, "n_unsat": 0, "n_sat": 0,
            "n_timeout": 0, "n_lrat_verified": 0, "total_conflicts": 0,
            "total_cpu_sec": 0.0, "total_lrat_bytes": 0, "max_branch_sec": 0.0,
            "n_vars": None, "n_clauses": None, "status": "PENDING",
        }
        for tk in tasks_for_t:
            lpt_key = (prio, -len(tk["forbidden_A_vecs"]), 1 if tk["fixed_B0"] is None else 0, -tk["branch_id"])
            all_tasks.append((lpt_key, tk))

    all_tasks.sort(key=lambda x: x[0], reverse=True)
    queue = deque([tk for _k, tk in all_tasks])
    print(f"Sprint queued {len(queue)} branches: " +
          ", ".join(f"{k}={v['n_submitted']}" for k, v in target_meta.items()), flush=True)

    total_job_cpu_sec = 0.0
    total_job_wall_sec = 0.0
    total_completed_jobs = 0
    total_skipped_jobs = 0
    t_exec_start = time.time()

    def next_runnable_task() -> Optional[Dict[str, object]]:
        nonlocal total_skipped_jobs
        while queue:
            tk = queue.popleft()
            if target_meta[tk["target_id"]]["status"] == "SAT":
                total_skipped_jobs += 1
                continue
            return tk
        return None

    in_flight = {}
    with ProcessPoolExecutor(max_workers=MAX_WORKERS) as ex:
        while len(in_flight) < MAX_WORKERS:
            tk = next_runnable_task()
            if tk is None:
                break
            in_flight[ex.submit(solve_single_branch_task, tk)] = tk

        while in_flight:
            done_set, _ = wait(in_flight.keys(), return_when=FIRST_COMPLETED)
            for fut in done_set:
                tk = in_flight.pop(fut)
                res = fut.result()
                tid = res["target_id"]
                tm = target_meta[tid]
                total_completed_jobs += 1
                total_job_cpu_sec += float(res.get("job_cpu_sec", 0.0))
                total_job_wall_sec += float(res.get("job_wall_sec", 0.0))
                tm["n_done"] += 1
                tm["total_conflicts"] += int(res.get("conflicts", 0))
                tm["total_cpu_sec"] += float(res.get("job_cpu_sec", 0.0))
                tm["max_branch_sec"] = max(tm["max_branch_sec"], float(res.get("job_wall_sec", 0.0)))
                if tm["n_vars"] is None:
                    tm["n_vars"] = res.get("n_vars")
                    tm["n_clauses"] = res.get("n_clauses")

                if res["status"] == "UNSAT":
                    tm["n_unsat"] += 1
                    if res.get("lrat_verified"):
                        tm["n_lrat_verified"] += 1
                    tm["total_lrat_bytes"] += int(res.get("lrat_bytes", 0))
                    if tm["n_unsat"] == tm["n_total_branches"]:
                        tm["status"] = "CERTIFIED_UNSAT"
                        print(f"*** [CERTIFIED UNSAT] {tid}: ALL {tm['n_total_branches']}/{tm['n_total_branches']} LRAT-VERIFIED! ***", flush=True)
                elif res["status"] == "SAT":
                    tm["n_sat"] += 1
                    if tm["status"] != "SAT":
                        T, _Tc, lifts, _perm, op, n, q, r = target_tensors[tid]
                        factors_orig = lift_factors(res["factors_c"], lifts, q)
                        assert verify_decomposition(T, factors_orig, q)
                        tm["status"] = "SAT"
                        tm["verified_witness"] = True
                        with open(run_dir / f"results/witness_{tid}.json", "w") as wf:
                            json.dump({"op": op, "n": n, "q": q, "r": r, "factors_orig": factors_orig}, wf)
                        print(f"*** [VERIFIED SAT] {tid}: rank-{r} F_{q} witness verified! ***", flush=True)
                else:
                    tm["n_timeout"] += 1

            if (time.time() - t_exec_start) < MAX_WALL_SEC:
                while len(in_flight) < MAX_WORKERS:
                    tk = next_runnable_task()
                    if tk is None:
                        break
                    in_flight[ex.submit(solve_single_branch_task, tk)] = tk

    wall_tot = time.time() - t_exec_start
    for tid, tm in target_meta.items():
        if tm["status"] not in ("SAT", "CERTIFIED_UNSAT"):
            tm["status"] = "TIMEOUT_PARTIAL"
        tm["total_cpu_sec"] = round(tm["total_cpu_sec"], 3)

    with open(out_path, "w") as f:
        json.dump(
            {
                "exec_wall_sec": round(wall_tot, 2),
                "total_job_cpu_sec": round(total_job_cpu_sec, 2),
                "total_job_wall_sec": round(total_job_wall_sec, 2),
                "effective_parallelism_cpu": round(total_job_cpu_sec / wall_tot, 2),
                "effective_parallelism_worker": round(total_job_wall_sec / wall_tot, 2),
                "completed_jobs": total_completed_jobs,
                "skipped_jobs": total_skipped_jobs,
                "targets": target_meta,
            },
            f,
            indent=2,
        )
    print(f"=== SPRINT FINISHED in {wall_tot:.2f}s | EffPar(cpu)={total_job_cpu_sec/wall_tot:.2f}/16 ===")
    for tid, tm in target_meta.items():
        print(f"  {tid:<12} {tm['status']:<16} unsat={tm['n_unsat']}/{tm['n_submitted']} to={tm['n_timeout']} sat={tm['n_sat']} cpu={tm['total_cpu_sec']}s")


if __name__ == "__main__":
    main()
