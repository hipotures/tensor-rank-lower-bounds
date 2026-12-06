"""
Run 008 — Phase 2A: Fast Lossy-Core & Kissat Screening (Single Flat 16-Core Queue).

Screens in one flat 16-worker LPT pool:
1. st3'' (4x4x6, cost 2) over F_2 and F_3 at r'' = 7 (=> R>=10) and r'' = 8 (=> R>=11).
2. wt3'' (4x4x6, cost 2) over F_3 at r'' = 7 (=> R>=10) and r'' = 8 (=> R>=11).
3. us3'' (4x5x6, cost 4) over F_2 and F_3 at r'' = 8 (=> R>=13) and r'' = 9 (=> R>=14).
4. kt4_d3 (3x3x6, cost 5/6) and kt4_d2 (4x5x8, cost 2) over F_2/F_3 to identify exact
   beyond-peeling n=4 SAT core!
5. kg3 over F_2 (3x9x9) with Kissat (60s) at r = 12, 13, 14 to probe for char-2 drop.

All UNSAT claims use CaDiCaL + independent lrat-check (`assume_minimal=False` so every
UNSAT result is unconditionally sound even if exact core rank < r).
All SAT witnesses are decoded and zero-trust verified on the tensor.
"""

from __future__ import annotations

import json
import sys
import time
from concurrent.futures import ProcessPoolExecutor, as_completed
from pathlib import Path
from typing import Dict, List

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / "code"))

from peeling import apply_verified_lossy_chain
from sat_tensor_rank import (
    _canonical_mode_perm,
    build_orbit_branch_specs_from_gens,
    build_us3_peeled_aut_generators,
    decode_factors,
    discover_small_tensor_auts,
    encode_f2_rank,
    lift_factors,
    solve_cnf_kissat,
    solve_single_branch_task,
    verify_decomposition,
)
from structured_tensors import (
    IntTensor,
    build_structured_tensor,
    concise_reduction,
    permute_tensor,
)

RUN_DIR = Path(__file__).resolve().parent
RES_DIR = RUN_DIR / "results"
RES_DIR.mkdir(parents=True, exist_ok=True)
WORK_DIR = REPO_ROOT / "work/scratch/run008_phase2a"
WORK_DIR.mkdir(parents=True, exist_ok=True)


def run_kissat_probe_task(task: Dict[str, object]) -> Dict[str, object]:
    """Standalone worker for Kissat SAT screening (e.g. kg3 over F_2)."""
    t0 = time.time()
    op = task["op"]
    n = task["n"]
    q = task["q"]
    rank = task["rank"]
    T = build_structured_tensor(op, n)
    Tc, lifts = concise_reduction(T, q)
    mp = _canonical_mode_perm(Tc.dims)
    enc = encode_f2_rank(Tc, rank, assume_minimal=False, mode_perm=mp)
    cnf_path = WORK_DIR / f"{task['branch_tag']}.cnf"
    enc.cnf.write_dimacs(cnf_path)
    res = solve_cnf_kissat(cnf_path, timeout_sec=task["timeout_sec"])
    if cnf_path.exists():
        cnf_path.unlink()
    out = {
        "kind": "kissat",
        "target_id": task["target_id"],
        "branch_tag": task["branch_tag"],
        "rank": rank,
        "status": res["status"],
        "conflicts": res.get("conflicts", 0),
        "wall_sec": res["wall_sec"],
        "job_wall_sec": round(time.time() - t0, 3),
        "job_cpu_sec": float(res["wall_sec"]),
        "n_vars": enc.cnf.n_vars,
        "n_clauses": len(enc.cnf.clauses),
    }
    if res["status"] == "SAT":
        fc = decode_factors(enc, res["model"])
        fo = lift_factors(fc, lifts, q)
        assert verify_decomposition(T, fo, q), f"Kissat SAT witness FAILED on {task['target_id']}!"
        out["verified_witness"] = True
        w_path = RES_DIR / f"witness_{task['target_id']}.json"
        w_path.write_text(json.dumps({
            "op": op, "n": n, "q": q, "rank": rank,
            "dims": list(T.dims), "factors": fo,
        }))
        out["witness_file"] = str(w_path.relative_to(REPO_ROOT))
    return out


def dispatch_worker(task: Dict[str, object]) -> Dict[str, object]:
    if task.get("kind") == "kissat":
        return run_kissat_probe_task(task)
    res = solve_single_branch_task(task)
    res["kind"] = "cadical_lrat"
    return res


def main() -> None:
    t0 = time.time()
    tasks: List[Dict[str, object]] = []
    target_meta: Dict[str, Dict[str, object]] = {}

    def add_core_target(
        tid: str,
        op: str,
        n: int,
        q: int,
        lossy_steps: List[tuple],
        core_rank: int,
        sym_mode: str,
        timeout_sec: float = 30.0,
        priority: int = 50,
    ) -> None:
        T = build_structured_tensor(op, n)
        ch = apply_verified_lossy_chain(T, q, lossy_steps, initial_lossless=True)
        Tc = ch["Tc_core"]
        lifts = ch["lifts"]
        cost = ch["total_cost"]
        mp = _canonical_mode_perm(Tc.dims)
        Tp = permute_tensor(Tc, mp)

        if sym_mode == "us3_pp":
            gens = build_us3_peeled_aut_generators(q, Tc, lifts, mp, is_depth2=True)
            split_b = [0, 1] if q == 2 else [0, 1]
            max_g = 25000
        else:
            gens = discover_small_tensor_auts(Tp, q)
            split_b = []
            max_g = 4096

        specs, meta = build_orbit_branch_specs_from_gens(
            Tc, q, mp, gens,
            split_B_orbit_indices=split_b,
            max_b_orbits_per_a=32,
            max_group_elements=max_g,
            use_mode_swap=True,
        )
        target_meta[tid] = {
            "op": op,
            "n": n,
            "q": q,
            "peel_cost": cost,
            "core_rank": core_rank,
            "implied_full_lb_if_unsat": cost + core_rank + 1,
            "core_dims": list(Tc.dims),
            "mode_perm": list(mp),
            "aut_meta": meta,
            "n_branches": len(specs),
            "branches_done": 0,
            "branches_unsat": 0,
            "branches_timeout": 0,
            "sat_found": False,
            "total_conflicts": 0,
            "total_cpu_sec": 0.0,
        }
        for i, sp in enumerate(specs):
            tasks.append({
                "kind": "cadical_lrat",
                "priority": priority,
                "target_id": tid,
                "branch_id": i,
                "branch_tag": f"{tid}_b{i:03d}",
                "Tc_name": Tc.name,
                "Tc_dims": list(Tc.dims),
                "Tc_entries": dict(Tc.entries),
                "q": q,
                "rank": core_rank,
                "assume_minimal": False,
                "mode_perm": list(mp),
                "work_dir": str(WORK_DIR),
                "timeout_sec": timeout_sec,
                **sp,
            })

    # 1. st3'' (4x4x6, cost 2) over F_2 and F_3 at r'' = 7, 8
    add_core_target("st3_pp_f2_r7", "st", 3, 2, [(1, 5), (0, 0)], 7, "auto", timeout_sec=30.0, priority=70)
    add_core_target("st3_pp_f2_r8", "st", 3, 2, [(1, 5), (0, 0)], 8, "auto", timeout_sec=30.0, priority=75)
    add_core_target("st3_pp_f3_r7", "st", 3, 3, [(1, 5), (0, 0)], 7, "auto", timeout_sec=35.0, priority=85)
    add_core_target("st3_pp_f3_r8", "st", 3, 3, [(1, 5), (0, 0)], 8, "auto", timeout_sec=35.0, priority=90)

    # 2. wt3'' (4x4x6, cost 2) over F_3 at r'' = 7, 8
    add_core_target("wt3_pp_f3_r7", "wt", 3, 3, [(1, 5), (0, 0)], 7, "auto", timeout_sec=35.0, priority=84)
    add_core_target("wt3_pp_f3_r8", "wt", 3, 3, [(1, 5), (0, 0)], 8, "auto", timeout_sec=35.0, priority=89)

    # 3. us3'' (4x5x6, cost 4) over F_2 and F_3 at r'' = 8, 9
    add_core_target("us3_pp_f2_r8", "us", 3, 2, [(0, 0)], 8, "us3_pp", timeout_sec=30.0, priority=72)
    add_core_target("us3_pp_f2_r9", "us", 3, 2, [(0, 0)], 9, "us3_pp", timeout_sec=30.0, priority=80)
    add_core_target("us3_pp_f3_r8", "us", 3, 3, [(0, 0)], 8, "us3_pp", timeout_sec=35.0, priority=88)
    add_core_target("us3_pp_f3_r9", "us", 3, 3, [(0, 0)], 9, "us3_pp", timeout_sec=35.0, priority=92)

    # 4. kt4_d3 (3x3x6, cost 5/6) & kt4_d2 (4x5x8, cost 2) screening
    add_core_target("kt4_d3_f2_r6", "kt", 4, 2, [(0, 0), (0, 2), (0, 4)], 6, "auto", timeout_sec=20.0, priority=40)
    add_core_target("kt4_d3_f3_r6", "kt", 4, 3, [(0, 0), (0, 3), (0, 4)], 6, "auto", timeout_sec=20.0, priority=42)
    add_core_target("kt4_d2_f2_r9", "kt", 4, 2, [(0, 0), (0, 2)], 9, "auto", timeout_sec=30.0, priority=82)
    add_core_target("kt4_d2_f2_r8", "kt", 4, 2, [(0, 0), (0, 2)], 8, "auto", timeout_sec=30.0, priority=74)

    # 5. kg3 over F_2 Kissat SAT probe at r = 12, 13, 14 (60s each)
    for r_kg in (12, 13, 14):
        tid = f"kg3_f2_r{r_kg}_kissat"
        target_meta[tid] = {
            "op": "kg", "n": 3, "q": 2, "rank": r_kg, "kind": "kissat",
            "n_branches": 1, "branches_done": 0, "sat_found": False,
            "total_conflicts": 0, "total_cpu_sec": 0.0,
        }
        tasks.append({
            "kind": "kissat",
            "priority": 100,  # Launch immediately (60s LPT!)
            "target_id": tid,
            "branch_tag": tid,
            "op": "kg",
            "n": 3,
            "q": 2,
            "rank": r_kg,
            "timeout_sec": 60.0,
        })

    # LPT ordering: largest/hardest first!
    tasks.sort(key=lambda x: (-x["priority"], x["target_id"], x.get("branch_id", 0)))
    print(f"Phase 2A launching {len(tasks)} jobs across {len(target_meta)} targets on 16 cores (LPT flat queue)...")

    total_cpu = 0.0
    sat_targets = set()
    pending_idx = 0
    in_flight = {}

    with ProcessPoolExecutor(max_workers=16) as ex:
        def fill_pool():
            nonlocal pending_idx
            while len(in_flight) < 16 and pending_idx < len(tasks):
                t = tasks[pending_idx]
                pending_idx += 1
                if t["target_id"] in sat_targets:
                    continue
                fut = ex.submit(dispatch_worker, t)
                in_flight[fut] = t

        fill_pool()
        while in_flight:
            done_futs = []
            for fut in as_completed(list(in_flight.keys())):
                t = in_flight.pop(fut)
                res = fut.result()
                tid = res["target_id"]
                tm = target_meta[tid]
                tm["branches_done"] += 1
                tm["total_conflicts"] += int(res.get("conflicts", 0))
                cpu = float(res.get("job_cpu_sec", 0.0))
                tm["total_cpu_sec"] = round(tm["total_cpu_sec"] + cpu, 3)
                total_cpu += cpu

                if res["status"] == "SAT":
                    tm["sat_found"] = True
                    tm["status"] = "SAT"
                    if res.get("witness_file"):
                        tm["witness_file"] = res["witness_file"]
                    sat_targets.add(tid)
                    print(f"  [SAT] {tid} ({res['branch_tag']}) in {res['job_wall_sec']}s ({res.get('conflicts',0)} conf)")
                elif res["status"] == "UNSAT":
                    assert res.get("lrat_verified")
                    tm["branches_unsat"] += 1
                    if tm["branches_unsat"] == tm["n_branches"]:
                        tm["status"] = "UNSAT_LRAT"
                        print(f"  [UNSAT+LRAT] {tid}: {tm['branches_unsat']}/{tm['n_branches']} verified! "
                              f"(CPU={tm['total_cpu_sec']}s, conf={tm['total_conflicts']}) "
                              f"=> R >= {tm['implied_full_lb_if_unsat']}!")
                else:
                    tm["branches_timeout"] = tm.get("branches_timeout", 0) + 1
                    tm["last_status"] = res["status"]

                fill_pool()
                break

    wall = round(time.time() - t0, 3)
    eff_par = round(total_cpu / wall, 2) if wall > 0 else 0.0

    print("\n=== PHASE 2A SUMMARY ===")
    for tid, tm in sorted(target_meta.items()):
        if "status" not in tm:
            tm["status"] = tm.get("last_status", "INCOMPLETE")
        if tm.get("kind") == "kissat":
            print(f"  {tid:22s}: {tm['status']:18s} CPU={tm['total_cpu_sec']:6.2f}s conf={tm['total_conflicts']}")
        else:
            print(
                f"  {tid:22s}: {tm['status']:12s} ({tm['branches_unsat']:2d}/{tm['n_branches']:2d} UNSAT, "
                f"to={tm.get('branches_timeout',0):2d}) CPU={tm['total_cpu_sec']:7.2f}s "
                f"core_dims={tm['core_dims']} cost={tm['peel_cost']} r'={tm['core_rank']}"
            )
    print(f"Wall={wall}s | Total CPU={total_cpu:.2f}s | Effective Parallelism={eff_par:.2f}/16")

    out = {
        "wall_sec": wall,
        "total_cpu_sec": round(total_cpu, 3),
        "effective_parallelism": eff_par,
        "targets": target_meta,
    }
    out_path = RES_DIR / "phase2a_screening.json"
    out_path.write_text(json.dumps(out, indent=2))
    print(f"Saved -> {out_path}")


if __name__ == "__main__":
    main()
