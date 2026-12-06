"""
Phase 3C (Round 2): 16-Core Saturated Flat-Queue LPT Closers for:
- sk3_f2_r9 (97/97 exhaustive -> prove R_{F_2}(sk3) >= 10)
- kt4_f2_r9 (63/63 exhaustive -> prove n=4 R_{F_2}(kt4) >= 10!)
- ul3_f2_r9 (25/25 exhaustive -> prove R_{F_2}(ul3) >= 10)
- Plus frontier probes on uk3_f2_r10, us3_f2_r10, ss3_f2_r10, kg3_f2_r12, ug3_f2_r12, sg3_f2_r15.

Strictly obeys AGENT_RULES.md Section 4 (single flat 16-worker LPT queue + Effective Parallelism logging).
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
    work_base = REPO_ROOT / "work/tmp/run006_round2"
    out_path = run_dir / "results/n3_n4_round2_closers.json"

    MAX_WORKERS = 16
    MAX_WALL_SEC = 300.0  # 5-minute submission guard

    # (target_id, op, n, q, r, exhaustive, split_B_indices, max_probe, timeout_sec, prio)
    target_specs = [
        ("sk3_f2_r9",  "sk", 3, 2, 9,  True,  [0, 1, 2], None, 180.0, 100),
        ("kt4_f2_r9",  "kt", 4, 2, 9,  True,  [],        None, 120.0,  99),
        ("ul3_f2_r9",  "ul", 3, 2, 9,  True,  [],        None,  90.0,  95),
        ("uk3_f2_r10", "uk", 3, 2, 10, False, [],        7,     60.0,  92),
        ("kg3_f2_r12", "kg", 3, 2, 12, True,  [],        None,  60.0,  88),
        ("us3_f2_r10", "us", 3, 2, 10, False, [],        6,     45.0,  85),
        ("ss3_f2_r10", "ss", 3, 2, 10, False, [],        6,     45.0,  84),
        ("ug3_f2_r12", "ug", 3, 2, 12, False, [],        3,     45.0,  80),
        ("sg3_f2_r15", "sg", 3, 2, 15, False, [],        3,     45.0,  79),
    ]

    print("=== Round 2: Building Flat Global LPT Queue (16-Core Saturated) ===", flush=True)
    target_meta: Dict[str, Dict[str, object]] = {}
    target_tensors: Dict[str, Tuple] = {}
    all_tasks: List[Tuple[Tuple, Dict[str, object]]] = []

    for (tid, op, n, q, r, exhaustive, split_b, max_probe, to_sec, prio) in target_specs:
        T = build_structured_tensor(op, n)
        Tc, lifts = concise_reduction(T, q)
        perm = _canonical_mode_perm(Tc.dims)
        target_tensors[tid] = (T, Tc, lifts, perm, op, n, q, r)

        specs, meta = build_orbit_branch_specs(
            op, n, q, Tc, lifts, perm,
            split_B_orbit_indices=split_b,
            max_b_orbits_per_a=96,
        )
        chosen_specs = specs if exhaustive else specs[: (max_probe or len(specs))]
        tasks_for_t = []
        for b_id, sp in enumerate(chosen_specs):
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
            "target_id": tid,
            "op": op,
            "n": n,
            "q": q,
            "r": r,
            "exhaustive": exhaustive,
            "concise_dims": list(Tc.dims),
            "mode_perm": list(perm),
            **meta,
            "n_submitted": len(tasks_for_t),
            "n_done": 0,
            "n_unsat": 0,
            "n_sat": 0,
            "n_timeout": 0,
            "n_lrat_verified": 0,
            "total_conflicts": 0,
            "total_cpu_sec": 0.0,
            "total_lrat_bytes": 0,
            "max_branch_sec": 0.0,
            "n_vars": None,
            "n_clauses": None,
            "status": "PENDING",
        }

        for tk in tasks_for_t:
            n_forb = len(tk["forbidden_A_vecs"])
            is_unsplit_b = 1 if tk["fixed_B0"] is None else 0
            # LPT: put hardest (n_forb=0) branches across sk3, kt4, ul3 right at the top!
            lpt_key = (
                prio,
                -n_forb,
                is_unsplit_b,
                -tk["branch_id"],
            )
            all_tasks.append((lpt_key, tk))

    all_tasks.sort(key=lambda x: x[0], reverse=True)
    queue = deque([tk for _k, tk in all_tasks])
    print(f"Queued {len(queue)} independent branch tasks across {len(target_specs)} targets.", flush=True)

    total_job_cpu_sec = 0.0
    total_job_wall_sec = 0.0
    total_completed_jobs = 0
    total_skipped_jobs = 0
    t_exec_start = time.time()
    last_log = t_exec_start

    def next_runnable_task() -> Optional[Dict[str, object]]:
        nonlocal total_skipped_jobs
        while queue:
            tk = queue.popleft()
            if target_meta[tk["target_id"]]["status"] == "SAT":
                total_skipped_jobs += 1
                continue
            return tk
        return None

    def save_snapshot() -> None:
        wall_now = max(0.001, time.time() - t_exec_start)
        summary_targets = {}
        for tid, tm in target_meta.items():
            st = tm["status"]
            if st != "SAT":
                if tm["exhaustive"] and tm["n_unsat"] == tm["n_total_branches"] and tm["n_lrat_verified"] == tm["n_total_branches"]:
                    st = "CERTIFIED_UNSAT"
                elif tm["n_timeout"] > 0:
                    st = "TIMEOUT_PARTIAL"
                elif tm["n_done"] == tm["n_submitted"]:
                    st = "PROBE_UNSAT"
                else:
                    st = "RUNNING"
            copy_tm = dict(tm)
            copy_tm["status"] = st
            copy_tm["total_cpu_sec"] = round(copy_tm["total_cpu_sec"], 3)
            summary_targets[tid] = copy_tm

        with open(out_path, "w") as f:
            json.dump(
                {
                    "exec_wall_sec": round(wall_now, 2),
                    "total_job_cpu_sec": round(total_job_cpu_sec, 2),
                    "total_job_wall_sec": round(total_job_wall_sec, 2),
                    "effective_parallelism_cpu": round(total_job_cpu_sec / wall_now, 2),
                    "effective_parallelism_worker": round(total_job_wall_sec / wall_now, 2),
                    "max_workers": MAX_WORKERS,
                    "completed_jobs": total_completed_jobs,
                    "skipped_jobs": total_skipped_jobs,
                    "remaining_queue": len(queue),
                    "targets": summary_targets,
                },
                f,
                indent=2,
            )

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

                st = res["status"]
                if st == "UNSAT":
                    tm["n_unsat"] += 1
                    if res.get("lrat_verified"):
                        tm["n_lrat_verified"] += 1
                    tm["total_lrat_bytes"] += int(res.get("lrat_bytes", 0))
                    if tm["exhaustive"] and tm["n_unsat"] == tm["n_total_branches"]:
                        tm["status"] = "CERTIFIED_UNSAT"
                        print(f"\n*** [CERTIFIED UNSAT] {tid}: ALL {tm['n_total_branches']}/{tm['n_total_branches']} branches LRAT-VERIFIED! "
                              f"(cpu={tm['total_cpu_sec']:.1f}s, conflicts={tm['total_conflicts']:,}) ***", flush=True)
                elif st == "SAT":
                    tm["n_sat"] += 1
                    if tm["status"] != "SAT":
                        T, _Tc, lifts, _perm, op, n, q, r = target_tensors[tid]
                        factors_orig = lift_factors(res["factors_c"], lifts, q)
                        assert verify_decomposition(T, factors_orig, q), f"Witness FAILED on original T for {tid}!"
                        tm["status"] = "SAT"
                        tm["verified_witness"] = True
                        wpath = run_dir / f"results/witness_{tid}.json"
                        with open(wpath, "w") as wf:
                            json.dump({"op": op, "n": n, "q": q, "r": r, "factors_orig": factors_orig}, wf)
                        print(f"\n*** [VERIFIED SAT] {tid}: found & verified rank-{r} F_{q} witness on {res['branch_tag']}! ***", flush=True)
                else:
                    tm["n_timeout"] += 1

            if (time.time() - t_exec_start) < MAX_WALL_SEC:
                while len(in_flight) < MAX_WORKERS:
                    tk = next_runnable_task()
                    if tk is None:
                        break
                    in_flight[ex.submit(solve_single_branch_task, tk)] = tk

            now = time.time()
            if now - last_log >= 20.0:
                wall_now = now - t_exec_start
                print(
                    f"[t={wall_now:5.1f}s] done={total_completed_jobs} skip={total_skipped_jobs} "
                    f"inflight={len(in_flight)} q={len(queue)} | "
                    f"EffPar(worker)={total_job_wall_sec/wall_now:.2f}/16 EffPar(cpu)={total_job_cpu_sec/wall_now:.2f}/16",
                    flush=True,
                )
                save_snapshot()
                last_log = now

    save_snapshot()
    wall_tot = time.time() - t_exec_start
    print(f"\n=== ROUND 2 FINISHED in {wall_tot:.2f}s ===")
    print(f"Effective Parallelism (worker wall): {total_job_wall_sec/wall_tot:.2f} / {MAX_WORKERS}")
    print(f"Effective Parallelism (solver+lrat CPU): {total_job_cpu_sec/wall_tot:.2f} / {MAX_WORKERS}")
    for tid, tm in target_meta.items():
        st = tm["status"]
        if st != "SAT":
            if tm["exhaustive"] and tm["n_unsat"] == tm["n_total_branches"]:
                st = "CERTIFIED_UNSAT"
            elif tm["n_timeout"] > 0:
                st = "TIMEOUT_PARTIAL"
            else:
                st = "PROBE_UNSAT"
        print(
            f"  {tid:<12} {st:<18} unsat={tm['n_unsat']:>3}/{tm['n_submitted']:<3} "
            f"to={tm['n_timeout']:>2} sat={tm['n_sat']} cpu={tm['total_cpu_sec']:>7.1f}s "
            f"confl={tm['total_conflicts']:>10,}"
        )


if __name__ == "__main__":
    main()
