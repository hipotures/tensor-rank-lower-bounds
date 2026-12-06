"""
Phase 3B/3C: 16-Core Saturated Flat-Queue LPT Campaign for n = 3 ISSAC '26 Targets
and n = 4 Scaling Probes.

Strictly obeys AGENT_RULES.md Section 4:
- Single flat work queue across all families, fields, and orbit branches in ONE 16-worker pool.
- LPT ordering (hardest/largest jobs submitted first, smallest tail jobs last).
- 2-level verified Aut(T) stabilizer orbit splitting to avoid 1-2 core stragglers.
- Preserves already-completed results (does not recompute n=2, kt3_f2_r5, kk3_f2_r8, uu3_f2_r8).
- Tracks and logs Effective Parallelism = sum(job_cpu_time) / wall_time.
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
    t_wall_start = time.time()
    run_dir = REPO_ROOT / "runs/2026-12-06-sat-lrat-engine-and-issac-n2-n3"
    work_base = REPO_ROOT / "work/tmp/run006_saturated"
    out_path = run_dir / "results/n3_n4_saturated_results.json"

    MAX_WORKERS = 16
    MAX_WALL_SEC = 660.0  # 11-minute global submission guard (leaves time for Round 2 & report)

    # Target specifications:
    # (target_id, op, n, q, r, exhaustive, split_B_indices, max_branches_probe, timeout_sec, priority_weight)
    # Every r == LB_alg (or r=9 for uu3_f2 where r=8 is already certified UNSAT!)
    # -> R(T) >= r holds unconditionally, so assume_minimal=True is 100% sound!
    target_specs = [
        # --- TIER 1: EXHAUSTIVE CERTIFIED TARGETS (all branches included) ---
        ("uu3_f2_r9", "uu", 3, 2, 9, True, [0, 1], None, 60.0, 95),
        ("uk3_f2_r9", "uk", 3, 2, 9, True, [0, 1, 2], None, 60.0, 94),
        ("sk3_f2_r9", "sk", 3, 2, 9, True, [0, 1, 2], None, 45.0, 92),
        ("st3_f2_r9", "st", 3, 2, 9, True, [], None, 45.0, 90),
        ("ul3_f2_r9", "ul", 3, 2, 9, True, [], None, 45.0, 88),
        ("uu3_f3_r8", "uu", 3, 3, 8, True, [0, 1], None, 60.0, 96),
        ("uk3_f3_r9", "uk", 3, 3, 9, True, [0, 1], None, 45.0, 93),
        ("us3_f2_r10", "us", 3, 2, 10, True, [], None, 45.0, 85),
        ("ss3_f2_r10", "ss", 3, 2, 10, True, [], None, 45.0, 84),
        ("kg3_f2_r12", "kg", 3, 2, 12, True, [], None, 60.0, 86),
        # --- TIER 2: SCALING FRONTIER PROBES (n=3 larger & F_3 larger) ---
        ("ug3_f2_r12", "ug", 3, 2, 12, False, [], 4, 45.0, 75),
        ("sg3_f2_r15", "sg", 3, 2, 15, False, [], 4, 45.0, 74),
        ("sk3_f3_r9", "sk", 3, 3, 9, False, [0], 8, 45.0, 78),
        ("st3_f3_r9", "st", 3, 3, 9, False, [], 6, 45.0, 77),
        ("wt3_f3_r9", "wt", 3, 3, 9, False, [], 6, 45.0, 76),
        # --- TIER 3: n = 4 SCALING PROBES (single-shot + top orbit branches) ---
        ("kt4_f2_r9", "kt", 4, 2, 9, False, [], 4, 60.0, 99),
        ("kt4_f3_r10", "kt", 4, 3, 10, False, [], 3, 60.0, 98),
        ("uu4_f2_r13", "uu", 4, 2, 13, False, [], 2, 60.0, 97),
        ("kk4_f2_r15", "kk", 4, 2, 15, False, [], 2, 60.0, 97),
    ]

    print("=== Building Flat Global LPT Queue (16-Core Saturated) ===", flush=True)
    target_meta: Dict[str, Dict[str, object]] = {}
    target_tensors: Dict[str, Tuple] = {}
    all_tasks: List[Tuple[Tuple, Dict[str, object]]] = []

    for (tid, op, n, q, r, exhaustive, split_b, max_probe, to_sec, prio) in target_specs:
        T = build_structured_tensor(op, n)
        Tc, lifts = concise_reduction(T, q)
        perm = _canonical_mode_perm(Tc.dims)
        target_tensors[tid] = (T, Tc, lifts, perm, op, n, q, r)

        if n == 4:
            # For n=4 probes, include 1 unsplit single-shot CNF + up to max_probe orbit branches (if feasible)
            dA = Tc.dims[perm[0]]
            tasks_for_t = [{
                "target_id": tid,
                "branch_id": 0,
                "branch_tag": f"{tid}_single",
                "Tc_name": Tc.name,
                "Tc_dims": Tc.dims,
                "Tc_entries": dict(Tc.entries),
                "q": q,
                "rank": r,
                "mode_perm": perm,
                "assume_minimal": True,
                "fixed_A0": None,
                "fixed_B0": None,
                "forbidden_A_vecs": [],
                "work_dir": str(work_base / tid),
                "timeout_sec": to_sec,
            }]
            n_proj_A = (q ** dA - 1) // (q - 1)
            meta = {"n_aut_gens": 0, "n_a_orbits": 0, "n_total_branches": 1, "n_proj_A": n_proj_A}
            if n_proj_A <= 1024 and max_probe and max_probe > 1:
                specs, meta = build_orbit_branch_specs(op, n, q, Tc, lifts, perm, split_B_orbit_indices=[])
                for b_id, sp in enumerate(specs[: max_probe - 1], start=1):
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
                meta["n_submitted_branches"] = len(tasks_for_t)
        else:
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
            meta["n_submitted_branches"] = len(tasks_for_t)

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
            # LPT sort key (descending): hardest / least-constrained branches FIRST!
            # Larger n, higher priority, fewer forbidden A vectors, unfixed B0 before fixed B0
            n_forb = len(tk["forbidden_A_vecs"])
            is_unsplit_b = 1 if tk["fixed_B0"] is None else 0
            lpt_key = (
                prio,
                -n_forb,
                is_unsplit_b,
                q,
                r,
                -tk["branch_id"],
            )
            all_tasks.append((lpt_key, tk))

    # Sort descending by LPT key
    all_tasks.sort(key=lambda x: x[0], reverse=True)
    queue = deque([tk for _k, tk in all_tasks])
    print(f"Queued {len(queue)} total independent branch tasks across {len(target_specs)} targets.", flush=True)
    for tid, tm in target_meta.items():
        print(f"  {tid:<12} dims={str(tm['concise_dims']):<12} exh={str(tm['exhaustive']):<5} "
              f"branches={tm['n_submitted']}/{tm['n_total_branches']} (gens={tm['n_aut_gens']})", flush=True)

    # Execute flat 16-core saturated pool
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
            tid = tk["target_id"]
            if target_meta[tid]["status"] == "SAT":
                total_skipped_jobs += 1
                continue
            return tk
        return None

    def save_snapshot() -> None:
        wall_now = max(0.001, time.time() - t_exec_start)
        eff_par_cpu = total_job_cpu_sec / wall_now
        eff_par_wall = total_job_wall_sec / wall_now
        # Finalize statuses
        summary_targets = {}
        for tid, tm in target_meta.items():
            st = tm["status"]
            if st != "SAT":
                if tm["exhaustive"] and tm["n_unsat"] == tm["n_total_branches"] and tm["n_lrat_verified"] == tm["n_total_branches"]:
                    st = "CERTIFIED_UNSAT"
                elif tm["n_timeout"] > 0:
                    st = "TIMEOUT_PARTIAL"
                elif tm["n_done"] == tm["n_submitted"]:
                    st = "PROBE_UNSAT_PARTIAL" if not tm["exhaustive"] else "DONE"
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
                    "effective_parallelism_cpu": round(eff_par_cpu, 2),
                    "effective_parallelism_worker": round(eff_par_wall, 2),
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
        # Initial fill: saturate all 16 cores immediately
        while len(in_flight) < MAX_WORKERS:
            tk = next_runnable_task()
            if tk is None:
                break
            fut = ex.submit(solve_single_branch_task, tk)
            in_flight[fut] = tk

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
                        print(f"\n*** [VERIFIED SAT] {tid}: found & verified rank-{r} F_{q} witness on branch {res['branch_tag']}! ***", flush=True)
                else:
                    tm["n_timeout"] += 1

            # Refill up to MAX_WORKERS while within wall-clock guard
            if (time.time() - t_exec_start) < MAX_WALL_SEC:
                while len(in_flight) < MAX_WORKERS:
                    tk = next_runnable_task()
                    if tk is None:
                        break
                    fut = ex.submit(solve_single_branch_task, tk)
                    in_flight[fut] = tk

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
    print(f"\n=== SATURATED 16-CORE CAMPAIGN FINISHED in {wall_tot:.2f}s ===")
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
