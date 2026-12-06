"""
Run 009 — Phase 1: Fast F_3 Screening on Peeled Cores + Exact Per-Branch Seeding
(Single Flat 16-Core LPT Queue, Zero-Trust LRAT + Kissat SAT Probes).

Screens and seeds exact per-branch checkpoints (so Phase 2 has ZERO recomputation):
1. `kt4_d2` over F_3 (4x5x9, cost=2, |G_eff|>=8192, 8 A-orbits):
   - `kt4_d2_f3_r9` (checks core LB >= 10 => R_Q(kt4) >= 12, certifies assume_minimal for r'=10)
   - `kt4_d2_f3_r10` (checks R_Q(kt4) >= 13!) + 30s Kissat SAT probe.
2. `us3_pp` (4x5x6, cost=4, |G|=20,736, 14 2-lvl branches) and `uw3_pp` (4x5x6, cost=4, |G|=128, 7 orbs)
   over F_3 at `r'' = 8` (=> R_Q >= 13) + 30s Kissat SAT probes on both!
3. `st3_pp` & `wt3_pp` over F_3 (4x4x6, cost=2, |G|=144, 11 A-orbits):
   - First `r'' = 6` (instant check certifying assume_minimal=True for r'' = 7)
   - Then `r'' = 7` (20s timeout): certifies & saves the exact fast UNSAT+LRAT orbit IDs
     and identifies the exact hard orbit IDs for 2-level stabilizer splitting in Phase 2!
"""

from __future__ import annotations

import json
import sys
import time
from concurrent.futures import ProcessPoolExecutor, as_completed
from pathlib import Path
from typing import Dict, List, Tuple

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / "code"))

from peeling import apply_verified_lossy_chain
from sat_tensor_rank import (
    _canonical_mode_perm,
    build_orbit_branch_specs_from_gens,
    build_us3_peeled_aut_generators,
    decode_factors,
    discover_small_tensor_auts,
    encode_f3_rank,
    solve_cnf_kissat,
    solve_single_branch_task,
    verify_decomposition,
)
from structured_tensors import (
    IntTensor,
    build_structured_tensor,
    permute_tensor,
)

RUN_DIR = Path(__file__).resolve().parent
RES_DIR = RUN_DIR / "results"
RES_DIR.mkdir(parents=True, exist_ok=True)
WORK_DIR = REPO_ROOT / "work/scratch/run009_phase1"
WORK_DIR.mkdir(parents=True, exist_ok=True)


def run_kissat_f3_core_probe(task: Dict[str, object]) -> Dict[str, object]:
    """Run Kissat SAT probe directly on a peeled F_3 core tensor Tc."""
    t0 = time.time()
    Tc = IntTensor(task["Tc_name"], tuple(task["Tc_dims"]), task["Tc_entries"])
    rank = int(task["rank"])
    mp = tuple(task["mode_perm"])
    enc = encode_f3_rank(Tc, rank, assume_minimal=False, mode_perm=mp)
    cnf_path = WORK_DIR / f"{task['branch_tag']}.cnf"
    enc.cnf.write_dimacs(cnf_path)
    res = solve_cnf_kissat(cnf_path, timeout_sec=float(task["timeout_sec"]))
    if cnf_path.exists():
        cnf_path.unlink()

    out = {
        "kind": "kissat",
        "target_id": task["target_id"],
        "branch_tag": task["branch_tag"],
        "branch_id": 0,
        "rank": rank,
        "status": res["status"],
        "conflicts": int(res.get("conflicts", 0)),
        "wall_sec": float(res["wall_sec"]),
        "job_wall_sec": round(time.time() - t0, 3),
        "job_cpu_sec": float(res["wall_sec"]),
        "n_vars": enc.cnf.n_vars,
        "n_clauses": len(enc.cnf.clauses),
    }
    if res["status"] == "SAT":
        fc = decode_factors(enc, res["model"])
        assert verify_decomposition(Tc, fc, 3), f"Kissat F_3 witness FAILED on {task['target_id']}!"
        out["verified_witness"] = True
        w_path = RES_DIR / f"witness_{task['target_id']}.json"
        w_path.write_text(json.dumps({
            "target_id": task["target_id"],
            "Tc_name": Tc.name,
            "q": 3,
            "rank": rank,
            "dims": list(Tc.dims),
            "factors": fc,
        }))
        out["witness_file"] = str(w_path.relative_to(REPO_ROOT))
    return out


def dispatch_worker(task: Dict[str, object]) -> Dict[str, object]:
    if task.get("kind") == "kissat":
        return run_kissat_f3_core_probe(task)
    res = solve_single_branch_task(task)
    res["kind"] = "cadical_lrat"
    return res


def main() -> None:
    t0 = time.time()
    tasks: List[Dict[str, object]] = []
    tmeta: Dict[str, Dict[str, object]] = {}

    def add_core_target(
        tid: str,
        op: str,
        n: int,
        q: int,
        lossy_steps: List[Tuple[int, int]],
        core_rank: int,
        sym_mode: str,
        timeout_sec: float,
        priority: int,
        add_kissat_probe: bool = False,
        assume_minimal: bool = False,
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
            split_b = [0, 1]
            max_g = 25000
        else:
            gens = discover_small_tensor_auts(Tp, q)
            split_b = []
            max_g = 8192

        specs, meta = build_orbit_branch_specs_from_gens(
            Tc, q, mp, gens,
            split_B_orbit_indices=split_b,
            max_b_orbits_per_a=32,
            max_group_elements=max_g,
            use_mode_swap=True,
        )
        tmeta[tid] = {
            "op": op,
            "n": n,
            "q": q,
            "lossy_steps": [list(x) for x in lossy_steps],
            "peel_cost": cost,
            "core_rank": core_rank,
            "assume_minimal": assume_minimal,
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
            "verified_branch_ids": [],
            "timeout_branch_ids": [],
            "branch_records": {},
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
                "assume_minimal": assume_minimal,
                "mode_perm": list(mp),
                "work_dir": str(WORK_DIR),
                "timeout_sec": timeout_sec,
                **sp,
            })

        if add_kissat_probe:
            ktid = f"{tid}_kissat"
            tmeta[ktid] = {
                "kind": "kissat",
                "op": op,
                "n": n,
                "q": q,
                "peel_cost": cost,
                "core_rank": core_rank,
                "core_dims": list(Tc.dims),
                "n_branches": 1,
                "branches_done": 0,
                "branches_unsat": 0,
                "branches_timeout": 0,
                "sat_found": False,
                "total_conflicts": 0,
                "total_cpu_sec": 0.0,
            }
            tasks.append({
                "kind": "kissat",
                "priority": priority + 20,  # Launch immediately!
                "target_id": ktid,
                "parent_target_id": tid,
                "branch_id": 0,
                "branch_tag": ktid,
                "Tc_name": Tc.name,
                "Tc_dims": list(Tc.dims),
                "Tc_entries": dict(Tc.entries),
                "q": q,
                "rank": core_rank,
                "mode_perm": list(mp),
                "timeout_sec": 30.0,
            })

    # 1. kt4_d2 over F_3 (4x5x9, cost=2, 8 orbs): r'=9 (sanity) and r'=10 (=> R_Q >= 13!)
    add_core_target("kt4_d2_f3_r9", "kt", 4, 3, [(0, 0), (0, 3)], 9, "auto",
                    timeout_sec=25.0, priority=85, add_kissat_probe=False, assume_minimal=False)
    add_core_target("kt4_d2_f3_r10", "kt", 4, 3, [(0, 0), (0, 3)], 10, "auto",
                    timeout_sec=30.0, priority=80, add_kissat_probe=True, assume_minimal=False)

    # 2. us3_pp & uw3_pp over F_3 at r''=8 (cost=4 => R_Q >= 13!)
    add_core_target("us3_pp_f3_r8", "us", 3, 3, [(0, 0)], 8, "us3_pp",
                    timeout_sec=30.0, priority=78, add_kissat_probe=True, assume_minimal=False)
    add_core_target("uw3_pp_f3_r8", "uw", 3, 3, [(0, 0)], 8, "auto",
                    timeout_sec=30.0, priority=76, add_kissat_probe=True, assume_minimal=False)

    # 3. st3_pp & wt3_pp over F_3: r''=6 (fast certify assume_minimal) & r''=7 (seed exact fast orbits!)
    add_core_target("st3_pp_f3_r6", "st", 3, 3, [(1, 5), (0, 0)], 6, "auto",
                    timeout_sec=20.0, priority=98, add_kissat_probe=False, assume_minimal=False)
    add_core_target("wt3_pp_f3_r6", "wt", 3, 3, [(1, 5), (0, 0)], 6, "auto",
                    timeout_sec=20.0, priority=97, add_kissat_probe=False, assume_minimal=False)
    add_core_target("st3_pp_f3_r7", "st", 3, 3, [(1, 5), (0, 0)], 7, "auto",
                    timeout_sec=20.0, priority=90, add_kissat_probe=False, assume_minimal=False)
    add_core_target("wt3_pp_f3_r7", "wt", 3, 3, [(1, 5), (0, 0)], 7, "auto",
                    timeout_sec=20.0, priority=88, add_kissat_probe=False, assume_minimal=False)

    tasks.sort(key=lambda x: (-x["priority"], x["target_id"], x.get("branch_id", 0)))
    print(f"Phase 1 launching {len(tasks)} jobs across {len(tmeta)} targets on 16 cores (LPT flat queue)...")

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
                if t.get("parent_target_id") and t["parent_target_id"] in sat_targets:
                    continue
                in_flight[ex.submit(dispatch_worker, t)] = t

        fill_pool()
        while in_flight:
            for fut in as_completed(list(in_flight.keys())):
                t = in_flight.pop(fut)
                res = fut.result()
                tid = res["target_id"]
                tm = tmeta[tid]
                tm["branches_done"] += 1
                tm["total_conflicts"] += int(res.get("conflicts", 0))
                cpu = float(res.get("job_cpu_sec", 0.0))
                tm["total_cpu_sec"] = round(tm["total_cpu_sec"] + cpu, 3)
                total_cpu += cpu

                bid = int(t.get("branch_id", 0))
                if "branch_records" in tm:
                    tm["branch_records"][str(bid)] = {
                        "branch_id": bid,
                        "branch_tag": res["branch_tag"],
                        "a_orbit_idx": t.get("a_orbit_idx"),
                        "b_orbit_idx": t.get("b_orbit_idx"),
                        "a_orbit_size": t.get("a_orbit_size"),
                        "status": res["status"],
                        "lrat_verified": bool(res.get("lrat_verified", False)),
                        "conflicts": int(res.get("conflicts", 0)),
                        "cpu_sec": round(cpu, 3),
                    }

                if res["status"] == "SAT":
                    tm["sat_found"] = True
                    tm["status"] = "SAT"
                    if res.get("witness_file"):
                        tm["witness_file"] = res["witness_file"]
                    sat_targets.add(tid)
                    if t.get("parent_target_id"):
                        pt = t["parent_target_id"]
                        sat_targets.add(pt)
                        tmeta[pt]["sat_found"] = True
                        tmeta[pt]["status"] = "SAT_BY_KISSAT"
                        if res.get("witness_file"):
                            tmeta[pt]["witness_file"] = res["witness_file"]
                    print(f"  [SAT] {tid} ({res['branch_tag']}) in {res['job_wall_sec']}s ({res.get('conflicts',0)} conf)")
                elif res["status"] == "UNSAT":
                    if res.get("kind") != "kissat":
                        assert res.get("lrat_verified"), f"LRAT missing on {res['branch_tag']}!"
                    tm["branches_unsat"] += 1
                    if "verified_branch_ids" in tm:
                        tm["verified_branch_ids"].append(bid)
                    if tm["branches_unsat"] == tm["n_branches"]:
                        tm["status"] = "UNSAT_LRAT" if res.get("kind") != "kissat" else "UNSAT_KISSAT"
                        print(
                            f"  [CERTIFIED UNSAT+LRAT] {tid}: {tm['branches_unsat']}/{tm['n_branches']} verified! "
                            f"(CPU={tm['total_cpu_sec']}s, conf={tm['total_conflicts']}) "
                            f"=> R >= {tm.get('implied_full_lb_if_unsat')}!"
                        )
                else:
                    tm["branches_timeout"] += 1
                    tm["last_status"] = res["status"]
                    if "timeout_branch_ids" in tm:
                        tm["timeout_branch_ids"].append(bid)

                fill_pool()
                break

    wall = round(time.time() - t0, 3)
    eff_par = round(total_cpu / wall, 2) if wall > 0 else 0.0

    print("\n=== RUN 009 PHASE 1 SUMMARY ===")
    for tid, tm in sorted(tmeta.items()):
        if "status" not in tm:
            tm["status"] = tm.get("last_status", "INCOMPLETE")
        if "verified_branch_ids" in tm:
            tm["verified_branch_ids"].sort()
            tm["timeout_branch_ids"].sort()
        if tm.get("kind") == "kissat":
            print(f"  {tid:22s}: {tm['status']:14s} CPU={tm['total_cpu_sec']:6.2f}s conf={tm['total_conflicts']}")
        else:
            print(
                f"  {tid:22s}: {tm['status']:14s} ({tm['branches_unsat']:2d}/{tm['n_branches']:2d} UNSAT, "
                f"to={tm['branches_timeout']:2d} ids={tm['timeout_branch_ids']}) "
                f"CPU={tm['total_cpu_sec']:7.2f}s dims={tm['core_dims']} cost={tm['peel_cost']} r'={tm['core_rank']}"
            )
    print(f"Wall={wall}s | Total CPU={total_cpu:.2f}s | Effective Parallelism={eff_par:.2f}/16")

    out = {
        "wall_sec": wall,
        "total_cpu_sec": round(total_cpu, 3),
        "effective_parallelism": eff_par,
        "targets": tmeta,
    }
    out_path = RES_DIR / "phase1_screening_and_seed.json"
    out_path.write_text(json.dumps(out, indent=2))
    print(f"Saved -> {out_path}")


if __name__ == "__main__":
    main()
