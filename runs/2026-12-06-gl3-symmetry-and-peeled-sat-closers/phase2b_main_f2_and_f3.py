"""
Run 008 — Phase 2B Main 16-Core SAT/LRAT Closing Campaign
(Single Flat 16-Core LPT Queue + Adaptive Recursive `march_cu` Cubing + Starvation Guard).

Targets (strict Priority-1 F_2 closers first, then F_3/Q closers & dense ss3):
1. kt4_d2_f2_r9   (4x5x8, cost 2, |G|=1024, 8 orbs)   => R_{F_2}(kt4) >= 12 (n=4 SAT/LRAT bound!)
2. kt4_d2_f2_r10  (4x5x8, cost 2, |G|=1024, 8 orbs)   => test R_{F_2}(kt4) >= 13!
3. us3_pp_f2_r9   (4x5x6, cost 4, |G|=144, 14 br)     => CLOSES us3 & uw3 over F_2/Z at 14!
   (auto-promotes us3_p_f2_r10 [5x6x6, |G|=48] if us3_pp_f2_r9 is SAT!)
4. sk3_f2_r10     (6x3x8, GL_3 |G|=168, 10 2-lvl br)  => CLOSES sk3 over F_2/Z at 11!
5. st3_p_f2_r9    (5x5x6, cost 1, 31 orbs)            => CLOSES wt3 over F_2/Z at 11 & proves char-2 drop on st3!
6. ss3_f2_r10     (6x6x9, |G_eff|=336 w/ swap, 37 br) => raises ss3/sw3/ww3 over F_2/Z to 11!
7. sk3_f3_r9      (6x3x8, PGL_3 |G|=5616, 10 2-lvl br)=> raises R_Q(sk3) >= 10!
8. us3_p_f3_r9    (5x6x6, cost 3, |G|=5184, 5 orbs)   => raises R_Q(us3) >= 13!

Every UNSAT leaf and refutation is independently verified by `work/bin/lrat-check`.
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
WORK_DIR = REPO_ROOT / "work/scratch/run008_phase2b_main"
WORK_DIR.mkdir(parents=True, exist_ok=True)

STAGE_WALL_GUARD_SEC = 960.0   # 16 minutes max (leaves plenty of margin within 45m Run 008 budget)
MAX_HARD_TO_PER_TARGET = 8     # Starvation guard: checkpoint target if >= 8 hard timeouts
MAX_CPU_PER_TARGET_SOFT = 4500.0  # ~4.7 min on 16 cores (waived if >85% done and <3 hard timeouts)


def cube_branch_to_tasks(
    base_task: Dict[str, object],
    cube_depth: int,
    rec_level: int,
    timeout_sec: float,
    priority: int,
    parent_lits: Optional[List[int]] = None,
) -> List[Dict[str, object]]:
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
        used_vars = {abs(x) for x in p_lits}
        cand_vars = []
        dA = enc.dims_abc[0]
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
    ref_task = dict(base_task)
    ref_task.update({
        "branch_tag": f"{tag_prefix}_L{rec_level}_ref",
        "cube_lits": p_lits,
        "is_refutation": True,
        "refute_cubes": cubes,
        "rec_level": rec_level,
        "timeout_sec": max(30.0, timeout_sec),
        "priority": priority + 4,
    })
    out_tasks.append(ref_task)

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


def register_target(
    all_jobs: List[Dict[str, object]],
    tmeta: Dict[str, Dict[str, object]],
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
    assume_minimal: bool = True,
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
        "paused_by_guard": False,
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
            "assume_minimal": assume_minimal,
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


def build_initial_jobs() -> Tuple[List[Dict[str, object]], Dict[str, Dict[str, object]]]:
    all_jobs: List[Dict[str, object]] = []
    tmeta: Dict[str, Dict[str, object]] = {}

    # 1. kt4_d2_f2_r9 (4x5x8, cost 2, |G|=1024, 8 orbs) -> closes in ~36s CPU!
    ch = apply_verified_lossy_chain(build_structured_tensor("kt", 4), 2, [(0, 0), (0, 2)], True)
    Tc_kt4 = ch["Tc_core"]
    mp_kt4 = _canonical_mode_perm(Tc_kt4.dims)
    gens_kt4 = discover_small_tensor_auts(permute_tensor(Tc_kt4, mp_kt4), 2)
    specs_kt4, meta_kt4 = build_orbit_branch_specs_from_gens(Tc_kt4, 2, mp_kt4, gens_kt4, max_group_elements=4096, use_mode_swap=True)
    register_target(all_jobs, tmeta, "kt4_d2_f2_r9", Tc_kt4, 2, 9, ch["total_cost"], mp_kt4, specs_kt4, meta_kt4,
                    cube_depth_fn=lambda i, sp: 4 if i == 0 else 0, timeout_sec=50.0, priority=120)

    # 2. kt4_d2_f2_r10 (4x5x8, cost 2 -> test R_{F_2}(kt4) >= 13!)
    register_target(all_jobs, tmeta, "kt4_d2_f2_r10", Tc_kt4, 2, 10, ch["total_cost"], mp_kt4, specs_kt4, meta_kt4,
                    cube_depth_fn=lambda i, sp: 4 if i < 3 else 0, timeout_sec=50.0, priority=112)

    # 3. us3_pp_f2_r9 (4x5x6, cost 4, |G|=144, 14 2-level branches) -> CLOSES us3/uw3 over F_2/Z at 14!
    ch_us = apply_verified_lossy_chain(build_structured_tensor("us", 3), 2, [(0, 0)], True)
    Tc_uspp = ch_us["Tc_core"]
    mp_uspp = _canonical_mode_perm(Tc_uspp.dims)
    gens_uspp = build_us3_peeled_aut_generators(2, Tc_uspp, ch_us["lifts"], mp_uspp, is_depth2=True)
    specs_uspp, meta_uspp = build_orbit_branch_specs_from_gens(
        Tc_uspp, 2, mp_uspp, gens_uspp, split_B_orbit_indices=[0, 1], max_b_orbits_per_a=32, max_group_elements=25000
    )
    register_target(all_jobs, tmeta, "us3_pp_f2_r9", Tc_uspp, 2, 9, ch_us["total_cost"], mp_uspp, specs_uspp, meta_uspp,
                    cube_depth_fn=lambda i, sp: 4 if i < 10 else 3, timeout_sec=55.0, priority=105)

    # 4. sk3_f2_r10 (6x3x8, GL_3(F_2) |G|=168 -> 10 2-level branches) -> CLOSES sk3 over F_2/Z at 11!
    T_sk = build_structured_tensor("sk", 3)
    Tc_sk2, lifts_sk2 = concise_reduction(T_sk, 2)
    mp_sk2 = _canonical_mode_perm(Tc_sk2.dims)
    specs_sk2, meta_sk2 = build_orbit_branch_specs("sk", 3, 2, Tc_sk2, lifts_sk2, mp_sk2, split_B_orbit_indices=[0], max_group_elements=8192)
    register_target(all_jobs, tmeta, "sk3_f2_r10", Tc_sk2, 2, 10, 0, mp_sk2, specs_sk2, meta_sk2,
                    cube_depth_fn=lambda i, sp: 4, timeout_sec=55.0, priority=98)

    # 5. st3_p_f2_r9 (5x5x6, cost 1, 31 orbs) -> CLOSES wt3 over F_2/Z at 11 & proves char-2 drop on st3!
    ch_st = apply_verified_lossy_chain(build_structured_tensor("st", 3), 2, [(1, 5)], True)
    Tc_stp = ch_st["Tc_core"]
    mp_stp = _canonical_mode_perm(Tc_stp.dims)
    gens_stp = discover_small_tensor_auts(permute_tensor(Tc_stp, mp_stp), 2)
    specs_stp, meta_stp = build_orbit_branch_specs_from_gens(Tc_stp, 2, mp_stp, gens_stp, max_group_elements=4096)
    register_target(all_jobs, tmeta, "st3_p_f2_r9", Tc_stp, 2, 9, ch_st["total_cost"], mp_stp, specs_stp, meta_stp,
                    cube_depth_fn=lambda i, sp: 3 if i < 12 else 0, timeout_sec=55.0, priority=90)

    # 6. ss3_f2_r10 (6x6x9, GL_3(F_2) ltimes Z_2 |G_eff|=336 w/ swap -> 37 2-level branches)
    T_ss = build_structured_tensor("ss", 3)
    Tc_ss2, lifts_ss2 = concise_reduction(T_ss, 2)
    mp_ss2 = _canonical_mode_perm(Tc_ss2.dims)
    specs_ss2, meta_ss2 = build_orbit_branch_specs(
        "ss", 3, 2, Tc_ss2, lifts_ss2, mp_ss2,
        split_B_orbit_indices=[0, 1, 2, 3], max_b_orbits_per_a=128, max_group_elements=8192, use_mode_swap=True
    )
    register_target(all_jobs, tmeta, "ss3_f2_r10", Tc_ss2, 2, 10, 0, mp_ss2, specs_ss2, meta_ss2,
                    cube_depth_fn=lambda i, sp: 3 if i < 10 else 0, timeout_sec=55.0, priority=82)

    # 7. sk3_f3_r9 (6x3x8, PGL_3(F_3) |G|=5616 -> 10 2-level branches) -> raises R_Q(sk3) >= 10!
    Tc_sk3, lifts_sk3 = concise_reduction(T_sk, 3)
    mp_sk3 = _canonical_mode_perm(Tc_sk3.dims)
    specs_sk3, meta_sk3 = build_orbit_branch_specs("sk", 3, 3, Tc_sk3, lifts_sk3, mp_sk3, split_B_orbit_indices=[0], max_group_elements=8192)
    register_target(all_jobs, tmeta, "sk3_f3_r9", Tc_sk3, 3, 9, 0, mp_sk3, specs_sk3, meta_sk3,
                    cube_depth_fn=lambda i, sp: 3, timeout_sec=55.0, priority=74)

    # 8. us3_p_f3_r9 (5x6x6, cost 3, parabolic |G|=5184 -> 5 A-orbits) -> raises R_Q(us3) >= 13!
    ch_us3 = apply_verified_lossy_chain(build_structured_tensor("us", 3), 3, [], True)
    Tc_usp3 = ch_us3["Tc_core"]
    mp_usp3 = _canonical_mode_perm(Tc_usp3.dims)
    gens_usp3 = build_us3_peeled_aut_generators(3, Tc_usp3, ch_us3["lifts"], mp_usp3, is_depth2=False)
    specs_usp3, meta_usp3 = build_orbit_branch_specs_from_gens(Tc_usp3, 3, mp_usp3, gens_usp3, max_group_elements=8192)
    register_target(all_jobs, tmeta, "us3_p_f3_r9", Tc_usp3, 3, 9, ch_us3["total_cost"], mp_usp3, specs_usp3, meta_usp3,
                    cube_depth_fn=lambda i, sp: 4 if i < 3 else 3, timeout_sec=55.0, priority=68)

    return all_jobs, tmeta


def main() -> None:
    t0 = time.time()
    print("Phase 2B Main: Building and cubing 8 prioritized targets (F_2 closers + F_3 closers)...")
    queue, tmeta = build_initial_jobs()
    queue.sort(key=lambda x: (-x["priority"], x["target_id"], x["branch_tag"]))
    print(f"Prepared {len(queue)} cubed/refutation jobs across {len(tmeta)} targets in {time.time()-t0:.2f}s:")
    for tid, tm in tmeta.items():
        print(f"  {tid:15s}: {tm['n_base_branches']:2d} base -> {tm['jobs_queued']:3d} jobs (|G_eff|={tm['aut_meta']['effective_group_order']})")

    total_cpu = 0.0
    sat_targets = set()
    paused_targets = set()
    promoted_us3_p = False
    in_flight = {}
    q_idx = 0
    recube_queue: List[Dict[str, object]] = []

    with ProcessPoolExecutor(max_workers=16) as ex:
        def check_guard(tid: str) -> None:
            tm = tmeta[tid]
            if tid in paused_targets or tid in sat_targets:
                return
            eff_tot = max(1, tm["jobs_queued"] - tm["jobs_recubed"])
            frac = tm["jobs_unsat"] / eff_tot
            if tm["jobs_hard_timeout"] >= MAX_HARD_TO_PER_TARGET:
                tm["paused_by_guard"] = True
                paused_targets.add(tid)
                print(f"  [GUARD PAUSE] {tid}: hit {tm['jobs_hard_timeout']} hard timeouts ({tm['jobs_unsat']}/{eff_tot} UNSAT, CPU={tm['total_cpu_sec']:.0f}s) -> yielding cores!")
            elif tm["total_cpu_sec"] >= MAX_CPU_PER_TARGET_SOFT and not (frac >= 0.85 and tm["jobs_hard_timeout"] < 3):
                tm["paused_by_guard"] = True
                paused_targets.add(tid)
                print(f"  [GUARD PAUSE] {tid}: hit soft CPU cap {tm['total_cpu_sec']:.0f}s ({tm['jobs_unsat']}/{eff_tot} UNSAT, {frac*100:.0f}%) -> yielding cores!")

        def next_job() -> Optional[Dict[str, object]]:
            nonlocal q_idx
            while recube_queue:
                recube_queue.sort(key=lambda x: (-x["priority"], x["branch_tag"]))
                j = recube_queue.pop(0)
                if j["target_id"] not in sat_targets and j["target_id"] not in paused_targets:
                    return j
            while q_idx < len(queue):
                j = queue[q_idx]
                q_idx += 1
                if j["target_id"] not in sat_targets and j["target_id"] not in paused_targets:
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
                    # Auto-promote us3_p_f2_r10 (5x6x6, |G|=48) if lossy us3_pp_f2_r9 was SAT!
                    if tid == "us3_pp_f2_r9" and not promoted_us3_p:
                        promoted_us3_p = True
                        ch_u1 = apply_verified_lossy_chain(build_structured_tensor("us", 3), 2, [], True)
                        Tc_u1 = ch_u1["Tc_core"]
                        mp_u1 = _canonical_mode_perm(Tc_u1.dims)
                        gens_u1 = build_us3_peeled_aut_generators(2, Tc_u1, ch_u1["lifts"], mp_u1, is_depth2=False)
                        specs_u1, meta_u1 = build_orbit_branch_specs_from_gens(
                            Tc_u1, 2, mp_u1, gens_u1, split_B_orbit_indices=[0, 1], max_b_orbits_per_a=64, max_group_elements=8192
                        )
                        new_jobs: List[Dict[str, object]] = []
                        register_target(
                            new_jobs, tmeta, "us3_p_f2_r10", Tc_u1, 2, 10, ch_u1["total_cost"],
                            mp_u1, specs_u1, meta_u1,
                            cube_depth_fn=lambda i, sp: 3 if i < 16 else 0,
                            timeout_sec=55.0, priority=102, assume_minimal=True,
                        )
                        recube_queue.extend(new_jobs)
                        print(f"  [AUTO-PROMOTED] us3_p_f2_r10 (5x6x6, |G|={meta_u1['effective_group_order']}, {len(specs_u1)} base -> {len(new_jobs)} jobs)!")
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
                    rec_lvl = int(task.get("rec_level", 0))
                    if (
                        not task.get("is_refutation", False)
                        and rec_lvl < 2
                        and (time.time() - t0) < STAGE_WALL_GUARD_SEC - 45.0
                        and tid not in sat_targets
                        and tid not in paused_targets
                    ):
                        tm["jobs_recubed"] += 1
                        children = cube_branch_to_tasks(
                            base_task=task,
                            cube_depth=3,
                            rec_level=rec_lvl + 1,
                            timeout_sec=65.0,
                            priority=int(task["priority"]) + 2,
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
                            "cube_lits": list(task.get("cube_lits") or []),
                        })
                    check_guard(tid)

                check_guard(tid)

                if time.time() - last_log >= 30.0:
                    el = time.time() - t0
                    ep = total_cpu / el if el > 0 else 0.0
                    parts = []
                    for k, v in tmeta.items():
                        et = v["jobs_queued"] - v["jobs_recubed"]
                        st = v.get("status", "PAUSED" if v["paused_by_guard"] else f"{v['jobs_unsat']}/{et}(t{v['jobs_hard_timeout']})")
                        parts.append(f"{k}:{st}")
                    print(f"  [t={el:5.0f}s eff={ep:5.2f}/16] " + " | ".join(parts))
                    last_log = time.time()

                fill_pool()
                break

    wall = round(time.time() - t0, 3)
    eff_par = round(total_cpu / wall, 2) if wall > 0 else 0.0

    print("\n=== PHASE 2B MAIN SUMMARY ===")
    for tid, tm in tmeta.items():
        if "status" not in tm:
            tm["status"] = "PAUSED_GUARD" if tm["paused_by_guard"] else "PARTIAL"
        eff_total = tm["jobs_queued"] - tm["jobs_recubed"]
        print(
            f"  {tid:15s}: {tm['status']:12s} | {tm['jobs_unsat']:4d}/{eff_total:4d} UNSAT+LRAT "
            f"(rec={tm['jobs_recubed']:2d}, to={tm['jobs_hard_timeout']:2d}) | "
            f"CPU={tm['total_cpu_sec']:7.1f}s | conf={tm['total_conflicts']:,}"
        )
    print(f"Wall={wall}s | Total CPU={total_cpu:.1f}s | Effective Parallelism={eff_par:.2f}/16")

    out = {
        "wall_sec": wall,
        "total_cpu_sec": round(total_cpu, 3),
        "effective_parallelism": eff_par,
        "targets": tmeta,
    }
    out_path = RES_DIR / "phase2b_main.json"
    out_path.write_text(json.dumps(out, indent=2))
    print(f"Saved -> {out_path}")


if __name__ == "__main__":
    main()
