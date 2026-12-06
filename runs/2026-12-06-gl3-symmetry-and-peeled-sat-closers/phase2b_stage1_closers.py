"""
Run 008 — Phase 2B Stage 1: High-Priority Gap-1 Closers & First Beyond-Peeling n=4 Bound
(Single Flat 16-Core LPT Queue + Adaptive Recursive `march_cu` Cubing + Zero-Trust LRAT).

Targets in ONE flat 16-worker pool (12-minute wall-clock guard):
1. kt4_d2_f2_r9   (4x5x8, cost=2, |G|=1024, 8 orbs)   => R_{F_2}(kt4) >= 12 (first n=4 SAT/LRAT bound!)
2. st3_pp_f3_r7   (4x4x6, cost=2, |G|=144, 11 orbs)   => CLOSES st3 over Q at exact rank 10!
3. wt3_pp_f3_r7   (4x4x6, cost=2, |G|=144, 11 orbs)   => R_{Q}(wt3) >= 10 (gap 1 to 11!)
4. us3_pp_f2_r9   (4x5x6, cost=4, |G|=144, 14 br)     => CLOSES BOTH us3 & uw3 over F_2/Z at 14!
5. sk3_f2_r10     (6x3x8, GL_3 |G|=168, 10 2-lvl br)  => CLOSES sk3 over F_2/Z at 11!
6. sk3_f3_r9      (6x3x8, PGL_3 |G|=5616, 10 2-lvl br)=> R_{Q}(sk3) >= 10 (gap 1 to 11!)

Every UNSAT leaf AND every cube refutation F /\\ (~C_1 /\\ ... /\\ ~C_m) is independently
verified by `work/bin/lrat-check`. Any SAT witness is zero-trust verified on Tc.
"""

from __future__ import annotations

import json
import sys
import time
from concurrent.futures import ProcessPoolExecutor, as_completed
from pathlib import Path
from typing import Dict, List, Optional, Tuple

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / "code"))

from peeling import apply_verified_lossy_chain
from sat_tensor_rank import (
    _canonical_mode_perm,
    build_orbit_branch_specs,
    build_orbit_branch_specs_from_gens,
    build_us3_peeled_aut_generators,
    discover_small_tensor_auts,
    encode_f2_rank,
    encode_f3_rank,
    generate_march_cubes,
    generate_tautology_cubes,
    solve_cubed_cnf_task,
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
WORK_DIR = REPO_ROOT / "work/scratch/run008_phase2b_s1"
WORK_DIR.mkdir(parents=True, exist_ok=True)

STAGE_WALL_GUARD_SEC = 720.0  # 12 minutes max for Stage 1


def cube_branch_to_tasks(
    base_task: Dict[str, object],
    cube_depth: int,
    rec_level: int,
    timeout_sec: float,
    priority: int,
    parent_lits: Optional[List[int]] = None,
) -> List[Dict[str, object]]:
    """
    Build CNF for `base_task` (+ optional `parent_lits`), run `march_cu -d cube_depth`,
    and return [refutation_task] + [leaf_tasks].
    """
    Tc = IntTensor(base_task["Tc_name"], tuple(base_task["Tc_dims"]), base_task["Tc_entries"])
    q = int(base_task["q"])
    rank = int(base_task["rank"])
    mp = tuple(base_task["mode_perm"])
    fixed_A0 = base_task.get("fixed_A0")
    fixed_B0 = base_task.get("fixed_B0")
    forb_A = base_task.get("forbidden_A_vecs") or []
    forb_B = base_task.get("forbidden_B_vecs") or []
    lex_start = 1 if (fixed_A0 is not None or fixed_B0 is not None) else 0
    assume_minimal = bool(base_task.get("assume_minimal", True))

    if q == 2:
        enc = encode_f2_rank(
            Tc, rank, assume_minimal=assume_minimal,
            fixed_A0=fixed_A0, fixed_B0=fixed_B0,
            forbidden_A_vecs=forb_A, forbidden_B_vecs=forb_B,
            lex_start_col=lex_start, mode_perm=mp,
        )
    else:
        enc = encode_f3_rank(
            Tc, rank, assume_minimal=assume_minimal,
            fixed_A0=fixed_A0, fixed_B0=fixed_B0,
            forbidden_A_vecs=forb_A, forbidden_B_vecs=forb_B,
            lex_start_col=lex_start, mode_perm=mp,
        )

    p_lits = list(parent_lits or [])
    for lit in p_lits:
        enc.cnf.add(lit)

    tag_prefix = base_task["branch_tag"]
    cnf_path = WORK_DIR / f"cube_src_{tag_prefix}_L{rec_level}.cnf"
    cubes_path = WORK_DIR / f"cube_out_{tag_prefix}_L{rec_level}.cubes"
    enc.cnf.write_dimacs(cnf_path)

    ok, cubes = generate_march_cubes(cnf_path, cubes_path, depth=cube_depth, timeout_sec=10.0)
    if cnf_path.exists():
        cnf_path.unlink()
    if cubes_path.exists():
        cubes_path.unlink()

    if not ok:
        # Fallback tautology split on first `min(3, ...)` unassigned factor variables
        used_vars = {abs(x) for x in p_lits}
        cand_vars = []
        dA, dB, _ = enc.dims_abc
        for m in range(1, rank):
            for a in range(dA):
                v = enc.A_vars[a][m] if q == 2 else enc.A_vars[a][m][0]
                if v not in used_vars:
                    cand_vars.append(v)
                    if len(cand_vars) >= 3:
                        break
            if len(cand_vars) >= 3:
                break
        cubes = generate_tautology_cubes(cand_vars)

    out_tasks: List[Dict[str, object]] = []
    # 1. Mandatory zero-trust refutation check: F /\ parent_lits /\ (~C_1 /\ ... /\ ~C_m)
    ref_task = dict(base_task)
    ref_task.update({
        "branch_tag": f"{tag_prefix}_L{rec_level}_ref",
        "cube_lits": p_lits,
        "is_refutation": True,
        "refute_cubes": cubes,
        "rec_level": rec_level,
        "timeout_sec": max(30.0, timeout_sec),
        "priority": priority + 5,
    })
    out_tasks.append(ref_task)

    # 2. Cube leaves
    for ci, c_lits in enumerate(cubes):
        leaf = dict(base_task)
        leaf.update({
            "branch_tag": f"{tag_prefix}_L{rec_level}_c{ci:03d}",
            "cube_lits": p_lits + list(c_lits),
            "is_refutation": False,
            "refute_cubes": [],
            "rec_level": rec_level,
            "timeout_sec": timeout_sec,
            "priority": priority,
        })
        out_tasks.append(leaf)
    return out_tasks


def build_target_jobs() -> Tuple[List[Dict[str, object]], Dict[str, Dict[str, object]]]:
    all_jobs: List[Dict[str, object]] = []
    tmeta: Dict[str, Dict[str, object]] = {}

    def register_target(
        tid: str,
        Tc: IntTensor,
        q: int,
        rank: int,
        peel_cost: int,
        mp: Tuple[int, int, int],
        specs: List[Dict[str, object]],
        aut_meta: Dict[str, object],
        cube_depth_fn,
        timeout_sec: float,
        priority: int,
    ) -> None:
        tmeta[tid] = {
            "q": q,
            "core_rank": rank,
            "peel_cost": peel_cost,
            "implied_full_lb_if_unsat": peel_cost + rank + 1,
            "core_dims": list(Tc.dims),
            "mode_perm": list(mp),
            "aut_meta": aut_meta,
            "n_base_branches": len(specs),
            "jobs_queued": 0,
            "jobs_done": 0,
            "jobs_unsat": 0,
            "jobs_recubed": 0,
            "jobs_hard_timeout": 0,
            "sat_found": False,
            "total_conflicts": 0,
            "total_cpu_sec": 0.0,
            "hard_timeout_specs": [],
        }
        for i, sp in enumerate(specs):
            base = {
                "target_id": tid,
                "branch_id": i,
                "branch_tag": f"{tid}_b{i:03d}",
                "Tc_name": Tc.name,
                "Tc_dims": list(Tc.dims),
                "Tc_entries": dict(Tc.entries),
                "q": q,
                "rank": rank,
                "assume_minimal": True,
                "mode_perm": list(mp),
                "work_dir": str(WORK_DIR),
                **sp,
            }
            d = cube_depth_fn(i, sp)
            if d > 0:
                sub = cube_branch_to_tasks(base, cube_depth=d, rec_level=0, timeout_sec=timeout_sec, priority=priority)
            else:
                leaf = dict(base)
                leaf.update({
                    "cube_lits": [],
                    "is_refutation": False,
                    "refute_cubes": [],
                    "rec_level": 0,
                    "timeout_sec": timeout_sec,
                    "priority": priority,
                })
                sub = [leaf]
            tmeta[tid]["jobs_queued"] += len(sub)
            all_jobs.extend(sub)

    # 1. kt4_d2_f2_r9 (4x5x8, cost 2, 8 orbs -> cube b0 at depth 4, rest raw)
    ch = apply_verified_lossy_chain(build_structured_tensor("kt", 4), 2, [(0, 0), (0, 2)], True)
    Tc = ch["Tc_core"]
    mp = _canonical_mode_perm(Tc.dims)
    gens = discover_small_tensor_auts(permute_tensor(Tc, mp), 2)
    specs, meta = build_orbit_branch_specs_from_gens(Tc, 2, mp, gens, max_group_elements=4096, use_mode_swap=True)
    register_target("kt4_d2_f2_r9", Tc, 2, 9, ch["total_cost"], mp, specs, meta,
                    cube_depth_fn=lambda i, sp: 4 if i == 0 else 0, timeout_sec=60.0, priority=100)

    # 2. st3_pp_f3_r7 (4x4x6, cost 2, 11 orbs -> cube first 4 orbs at depth 4, rest raw)
    ch = apply_verified_lossy_chain(build_structured_tensor("st", 3), 3, [(1, 5), (0, 0)], True)
    Tc = ch["Tc_core"]
    mp = _canonical_mode_perm(Tc.dims)
    gens = discover_small_tensor_auts(permute_tensor(Tc, mp), 3)
    specs, meta = build_orbit_branch_specs_from_gens(Tc, 3, mp, gens, max_group_elements=4096, use_mode_swap=True)
    register_target("st3_pp_f3_r7", Tc, 3, 7, ch["total_cost"], mp, specs, meta,
                    cube_depth_fn=lambda i, sp: 4 if i < 5 else 0, timeout_sec=60.0, priority=95)

    # 3. wt3_pp_f3_r7 (4x4x6, cost 2, 11 orbs -> cube first 5 orbs at depth 4, rest raw)
    ch = apply_verified_lossy_chain(build_structured_tensor("wt", 3), 3, [(1, 5), (0, 0)], True)
    Tc = ch["Tc_core"]
    mp = _canonical_mode_perm(Tc.dims)
    gens = discover_small_tensor_auts(permute_tensor(Tc, mp), 3)
    specs, meta = build_orbit_branch_specs_from_gens(Tc, 3, mp, gens, max_group_elements=4096, use_mode_swap=True)
    register_target("wt3_pp_f3_r7", Tc, 3, 7, ch["total_cost"], mp, specs, meta,
                    cube_depth_fn=lambda i, sp: 4 if i < 5 else 0, timeout_sec=60.0, priority=94)

    # 4. us3_pp_f2_r9 (4x5x6, cost 4, |G|=144, 14 2-level branches -> cube all at depth 4!)
    ch = apply_verified_lossy_chain(build_structured_tensor("us", 3), 2, [(0, 0)], True)
    Tc = ch["Tc_core"]
    mp = _canonical_mode_perm(Tc.dims)
    gens = build_us3_peeled_aut_generators(2, Tc, ch["lifts"], mp, is_depth2=True)
    specs, meta = build_orbit_branch_specs_from_gens(
        Tc, 2, mp, gens, split_B_orbit_indices=[0, 1], max_b_orbits_per_a=32, max_group_elements=25000
    )
    register_target("us3_pp_f2_r9", Tc, 2, 9, ch["total_cost"], mp, specs, meta,
                    cube_depth_fn=lambda i, sp: 4 if i < 10 else 3, timeout_sec=60.0, priority=88)

    # 5. sk3_f2_r10 (6x3x8, GL_3(F_2) |G|=168 -> 10 2-level branches -> cube all at depth 4!)
    T = build_structured_tensor("sk", 3)
    Tc, lifts = concise_reduction(T, 2)
    mp = _canonical_mode_perm(Tc.dims)
    specs, meta = build_orbit_branch_specs("sk", 3, 2, Tc, lifts, mp, split_B_orbit_indices=[0], max_group_elements=8192)
    register_target("sk3_f2_r10", Tc, 2, 10, 0, mp, specs, meta,
                    cube_depth_fn=lambda i, sp: 4, timeout_sec=60.0, priority=82)

    # 6. sk3_f3_r9 (6x3x8, PGL_3(F_3) |G|=5616 -> 10 2-level branches -> cube all at depth 4!)
    T = build_structured_tensor("sk", 3)
    Tc, lifts = concise_reduction(T, 3)
    mp = _canonical_mode_perm(Tc.dims)
    specs, meta = build_orbit_branch_specs("sk", 3, 3, Tc, lifts, mp, split_B_orbit_indices=[0], max_group_elements=8192)
    register_target("sk3_f3_r9", Tc, 3, 9, 0, mp, specs, meta,
                    cube_depth_fn=lambda i, sp: 4, timeout_sec=60.0, priority=75)

    return all_jobs, tmeta


def main() -> None:
    t0 = time.time()
    print("Stage 2B-1: Building and cubing 6 high-priority targets...")
    queue, tmeta = build_target_jobs()
    # LPT priority ordering
    queue.sort(key=lambda x: (-x["priority"], x["target_id"], x["branch_tag"]))
    print(f"Prepared {len(queue)} cubed/refutation jobs across {len(tmeta)} targets in {time.time()-t0:.2f}s.")
    for tid, tm in tmeta.items():
        print(f"  {tid:15s}: {tm['n_base_branches']:2d} base branches -> {tm['jobs_queued']:3d} initial jobs (|G|={tm['aut_meta']['effective_group_order']})")

    total_cpu = 0.0
    sat_targets = set()
    aborted_targets = set()
    in_flight = {}
    q_idx = 0
    recube_queue: List[Dict[str, object]] = []

    with ProcessPoolExecutor(max_workers=16) as ex:
        def next_job() -> Optional[Dict[str, object]]:
            nonlocal q_idx
            # Prioritize recubed children of active high-priority targets first so near-complete targets close!
            while recube_queue:
                recube_queue.sort(key=lambda x: (-x["priority"], x["branch_tag"]))
                j = recube_queue.pop(0)
                if j["target_id"] not in sat_targets and j["target_id"] not in aborted_targets:
                    return j
            while q_idx < len(queue):
                j = queue[q_idx]
                q_idx += 1
                if j["target_id"] not in sat_targets and j["target_id"] not in aborted_targets:
                    return j
            return None

        def fill_pool():
            if time.time() - t0 >= STAGE_WALL_GUARD_SEC:
                return
            while len(in_flight) < 16:
                j = next_job()
                if j is None:
                    break
                in_flight[ex.submit(solve_cubed_cnf_task, j)] = j

        fill_pool()
        last_log = time.time()
        while in_flight:
            for fut in as_completed(list(in_flight.keys())):
                task = in_flight.pop(fut)
                res = fut.result()
                tid = res["target_id"]
                tm = tmeta[tid]
                tm["jobs_done"] += 1
                tm["total_conflicts"] += int(res.get("conflicts", 0))
                cpu = float(res.get("job_cpu_sec", 0.0))
                tm["total_cpu_sec"] = round(tm["total_cpu_sec"] + cpu, 3)
                total_cpu += cpu

                if res["status"] == "SAT":
                    tm["sat_found"] = True
                    tm["status"] = "SAT"
                    sat_targets.add(tid)
                    print(f"  [SAT] {tid} ({res['branch_tag']}) in {res['job_wall_sec']}s ({res.get('conflicts',0)} conf)")
                elif res["status"] == "UNSAT":
                    assert res.get("lrat_verified"), f"LRAT missing on {res['branch_tag']}"
                    tm["jobs_unsat"] += 1
                    if tm["jobs_unsat"] + tm["jobs_recubed"] == tm["jobs_queued"] and tm["jobs_hard_timeout"] == 0 and not tm["sat_found"]:
                        tm["status"] = "UNSAT_LRAT"
                        print(
                            f"  [CERTIFIED UNSAT+LRAT] {tid}: {tm['jobs_unsat']} leaves+refs verified! "
                            f"CPU={tm['total_cpu_sec']:.1f}s conf={tm['total_conflicts']:,} "
                            f"=> R >= {tm['implied_full_lb_if_unsat']}!"
                        )
                else:
                    # Timeout: adaptive recursive re-cubing if rec_level < 3 and not past wall guard!
                    rec_lvl = int(task.get("rec_level", 0))
                    if (
                        not task.get("is_refutation", False)
                        and rec_lvl < 3
                        and (time.time() - t0) < STAGE_WALL_GUARD_SEC - 45.0
                        and tid not in sat_targets
                        and tid not in aborted_targets
                    ):
                        tm["jobs_recubed"] += 1
                        children = cube_branch_to_tasks(
                            base_task=task,
                            cube_depth=3,
                            rec_level=rec_lvl + 1,
                            timeout_sec=75.0,
                            priority=int(task["priority"]) + 3,
                            parent_lits=list(task.get("cube_lits") or []),
                        )
                        tm["jobs_queued"] += len(children)
                        recube_queue.extend(children)
                    else:
                        tm["jobs_hard_timeout"] += 1
                        tm["hard_timeout_specs"].append({
                            "branch_id": task["branch_id"],
                            "branch_tag": task["branch_tag"],
                            "is_refutation": bool(task.get("is_refutation", False)),
                            "rec_level": rec_lvl,
                            "fixed_A0": list(task["fixed_A0"]) if task.get("fixed_A0") else None,
                            "fixed_B0": list(task["fixed_B0"]) if task.get("fixed_B0") else None,
                            "cube_lits": list(task.get("cube_lits") or []),
                        })

                if time.time() - last_log >= 30.0:
                    el = time.time() - t0
                    ep = total_cpu / el if el > 0 else 0.0
                    summary_str = " | ".join(
                        f"{k}:{v['jobs_unsat']}/{v['jobs_queued']-v['jobs_recubed']}(to={v['jobs_hard_timeout']})"
                        for k, v in tmeta.items()
                    )
                    print(f"  [t={el:5.0f}s eff={ep:5.2f}/16] {summary_str}")
                    last_log = time.time()

                fill_pool()
                break

    wall = round(time.time() - t0, 3)
    eff_par = round(total_cpu / wall, 2) if wall > 0 else 0.0

    print("\n=== STAGE 2B-1 SUMMARY ===")
    for tid, tm in tmeta.items():
        if "status" not in tm:
            tm["status"] = "PARTIAL"
        eff_total = tm["jobs_queued"] - tm["jobs_recubed"]
        print(
            f"  {tid:15s}: {tm['status']:10s} | {tm['jobs_unsat']:4d}/{eff_total:4d} UNSAT+LRAT "
            f"(recubed={tm['jobs_recubed']:2d}, hard_to={tm['jobs_hard_timeout']:2d}) | "
            f"CPU={tm['total_cpu_sec']:7.1f}s | conf={tm['total_conflicts']:,}"
        )
    print(f"Wall={wall}s | Total CPU={total_cpu:.1f}s | Effective Parallelism={eff_par:.2f}/16")

    out = {
        "wall_sec": wall,
        "total_cpu_sec": round(total_cpu, 3),
        "effective_parallelism": eff_par,
        "targets": tmeta,
    }
    out_path = RES_DIR / "phase2b_stage1.json"
    out_path.write_text(json.dumps(out, indent=2))
    print(f"Saved -> {out_path}")


if __name__ == "__main__":
    main()
