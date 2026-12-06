"""
Run 007 Stage 2B: Adaptive Recursive march_cu Cube-and-Conquer on ONE 16-Core Saturated Flat LPT Queue.

Whenever any cube hits its initial timeout (35s), it is dynamically re-cubed via `march_cu -d 3`
into 1 zero-trust refutation job + ~8 sub-cubes (with parent `cube_lits` preserved!) and re-queued
into the same 16-core LPT pool (up to max_rec_depth = 2, with final leaf timeout = 120s).

Targets in ONE unified flat 16-core LPT queue:
1. mm_223_f2_r10  : <2,2,3> over F_2 at r=10 (5 verified GL_2^2 x GL_3 branches -> self-contained LRAT proof of ug3/gt3=17!)
2. us3_core_f2_r9 : peeled 5x6x6 core of us3/uw3 at r'=9 (== r=12 -> prove R_{F_2}(us3) = R_{F_2}(uw3) >= 13!)
3. kt4_f2_r9      : n=4 kt4 over F_2 at r=9 (63 A-orbits -> 100% LRAT closure of kt4_f2_r9!)
4. st3_f2_r9      : st3/wt3 over F_2 at r=9 (63 A-orbits -> prove R_{F_2}(st3) = R_{F_2}(wt3) >= 10!)
5. sk3_f2_r10     : sk3 over F_2 at r=10 (97 2-level branches -> gap=1 to closing sk3=11!)
"""

from __future__ import annotations

import itertools
import json
import sys
import time
from collections import deque
from concurrent.futures import FIRST_COMPLETED, ProcessPoolExecutor, wait
from pathlib import Path
from typing import Dict, List, Optional, Tuple

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / "code"))
sys.path.insert(0, str(Path(__file__).resolve().parent))

from structured_tensors import IntTensor, build_structured_tensor, concise_reduction
from peeling import MM_223, lift_peeled_core_witness, recursive_lossless_peel
from sat_tensor_rank import (
    _canonical_mode_perm,
    build_orbit_branch_specs,
    encode_f2_rank,
    encode_f3_rank,
    generate_march_cubes,
    generate_tautology_cubes,
    lift_factors,
    solve_cubed_cnf_task,
    verify_decomposition,
)
from phase2a_peeled_cubed import build_mm223_2level_specs


def _cube_task_with_parent(
    Tc: IntTensor,
    q: int,
    rank: int,
    mode_perm: Tuple[int, int, int],
    fixed_A0,
    fixed_B0,
    forbidden_A_vecs,
    parent_cube_lits: List[int],
    depth: int,
    tmp_dir: Path,
    tag: str,
) -> Tuple[bool, List[List[int]], str]:
    tmp_dir.mkdir(parents=True, exist_ok=True)
    cnf_p = tmp_dir / f"{tag}.cnf"
    cub_p = tmp_dir / f"{tag}.cubes"
    lex_start = 1 if (fixed_A0 is not None or fixed_B0 is not None) else 0
    if q == 2:
        enc = encode_f2_rank(
            Tc, rank, assume_minimal=True,
            fixed_A0=fixed_A0, fixed_B0=fixed_B0,
            forbidden_A_vecs=forbidden_A_vecs,
            lex_start_col=lex_start, mode_perm=mode_perm,
        )
    else:
        enc = encode_f3_rank(
            Tc, rank, assume_minimal=True,
            fixed_A0=fixed_A0, fixed_B0=fixed_B0,
            forbidden_A_vecs=forbidden_A_vecs,
            lex_start_col=lex_start, mode_perm=mode_perm,
        )
    for lit in parent_cube_lits:
        enc.cnf.add(lit)
    enc.cnf.write_dimacs(cnf_p)
    ok, cubes = generate_march_cubes(cnf_p, cub_p, depth=depth, timeout_sec=15.0)
    method = f"march_cu_d{depth}"
    if not ok:
        used_vars = {abs(l) for l in parent_cube_lits}
        dA, dB, dC = enc.dims_abc
        cands = []
        for col in range(1, rank):
            for a in range(dA):
                v = enc.A_vars[a][col] if q == 2 else enc.A_vars[a][col][0]
                if v not in used_vars:
                    cands.append(v)
            for b in range(dB):
                v = enc.B_vars[b][col] if q == 2 else enc.B_vars[b][col][0]
                if v not in used_vars:
                    cands.append(v)
            if len(cands) >= depth:
                break
        cubes = generate_tautology_cubes(cands[:depth])
        method = f"tautology_d{depth}"
    if cnf_p.exists():
        cnf_p.unlink()
    if cub_p.exists():
        cub_p.unlink()
    return ok, cubes, method


def _initial_cube_worker(args: Tuple) -> Tuple[str, int, bool, List[List[int]], str]:
    (
        tid, b_id, Tc_name, Tc_dims, Tc_entries, q, rank, mode_perm,
        fixed_A0, fixed_B0, forbidden_A_vecs, depth, tmp_dir_str,
    ) = args
    Tc = IntTensor(Tc_name, Tc_dims, Tc_entries)
    ok, cubes, method = _cube_task_with_parent(
        Tc, q, rank, mode_perm, fixed_A0, fixed_B0, forbidden_A_vecs, [], depth,
        Path(tmp_dir_str), f"{tid}_b{b_id:03d}"
    )
    return (tid, b_id, ok, cubes, method)


def main() -> None:
    run_dir = REPO_ROOT / "runs/2026-12-06-peeling-and-cubing-issac-n3-n4"
    work_base = REPO_ROOT / "work/tmp/run007_stage2b"
    out_path = run_dir / "results/stage2b_adaptive_cubing.json"
    out_path.parent.mkdir(parents=True, exist_ok=True)

    MAX_WORKERS = 16
    MAX_WALL_SEC = 780.0  # 13-minute submission guard
    MAX_REC_DEPTH = 2     # Allow up to 2 recursive march_cu re-cubings on tough cubes!

    targets_setup: Dict[str, Dict[str, object]] = {}

    # 1. mm_223_f2_r10 (5 verified GL_2^2 x GL_3 branches, initial -d 5)
    Tc_223, lifts_223 = concise_reduction(MM_223, 2)
    perm_223 = _canonical_mode_perm(Tc_223.dims)
    specs_223, meta_223 = build_mm223_2level_specs(2)
    targets_setup["mm_223_f2_r10"] = {
        "T_orig": MM_223, "Tc": Tc_223, "lifts": lifts_223, "blocks": [], "peel_cost": 0,
        "op": "mm223", "n": 2, "q": 2, "r_core": 10, "r_orig": 10, "perm": perm_223,
        "base_specs": specs_223, "cube_top_k": 5, "cube_depth": 5,
        "init_timeout": 35.0, "final_timeout": 120.0, "prio": 100, "meta": meta_223,
    }

    # 2. us3_core_f2_r9 (peeled 5x6x6 core of us3/uw3 at r'=9 == r=12, 31 A-vectors, top 12 cubed -d 4)
    T_us3 = build_structured_tensor("us", 3)
    T_us3_rem, cost_us3, _, blk_us3 = recursive_lossless_peel(T_us3, 2)
    Tc_us3, lifts_us3 = concise_reduction(T_us3_rem, 2)
    perm_us3 = _canonical_mode_perm(Tc_us3.dims)
    specs_us3 = []
    forb = []
    for v in [v for v in itertools.product((0, 1), repeat=5) if any(v)]:
        specs_us3.append({"fixed_A0": v, "fixed_B0": None, "forbidden_A_vecs": list(forb)})
        forb.append(v)
    targets_setup["us3_core_f2_r9"] = {
        "T_orig": T_us3, "Tc": Tc_us3, "lifts": lifts_us3, "blocks": blk_us3, "peel_cost": cost_us3,
        "op": "us", "n": 3, "q": 2, "r_core": 9, "r_orig": 9 + cost_us3, "perm": perm_us3,
        "base_specs": specs_us3, "cube_top_k": 12, "cube_depth": 4,
        "init_timeout": 35.0, "final_timeout": 120.0, "prio": 98, "meta": {"n_base_branches": len(specs_us3)},
    }

    # 3. kt4_f2_r9 (n=4 kt4 over F_2 at r=9, 63 A-orbits, top 18 cubed -d 4)
    T_kt4 = build_structured_tensor("kt", 4)
    Tc_kt4, lifts_kt4 = concise_reduction(T_kt4, 2)
    perm_kt4 = _canonical_mode_perm(Tc_kt4.dims)
    specs_kt4, meta_kt4 = build_orbit_branch_specs("kt", 4, 2, Tc_kt4, lifts_kt4, perm_kt4)
    targets_setup["kt4_f2_r9"] = {
        "T_orig": T_kt4, "Tc": Tc_kt4, "lifts": lifts_kt4, "blocks": [], "peel_cost": 0,
        "op": "kt", "n": 4, "q": 2, "r_core": 9, "r_orig": 9, "perm": perm_kt4,
        "base_specs": specs_kt4, "cube_top_k": 18, "cube_depth": 4,
        "init_timeout": 35.0, "final_timeout": 120.0, "prio": 95, "meta": meta_kt4,
    }

    # 4. st3_f2_r9 (st3/wt3 over F_2 at r=9, 63 A-orbits, top 20 cubed -d 4)
    T_st3 = build_structured_tensor("st", 3)
    Tc_st3, lifts_st3 = concise_reduction(T_st3, 2)
    perm_st3 = _canonical_mode_perm(Tc_st3.dims)
    specs_st3, meta_st3 = build_orbit_branch_specs("st", 3, 2, Tc_st3, lifts_st3, perm_st3)
    targets_setup["st3_f2_r9"] = {
        "T_orig": T_st3, "Tc": Tc_st3, "lifts": lifts_st3, "blocks": [], "peel_cost": 0,
        "op": "st", "n": 3, "q": 2, "r_core": 9, "r_orig": 9, "perm": perm_st3,
        "base_specs": specs_st3, "cube_top_k": 20, "cube_depth": 4,
        "init_timeout": 35.0, "final_timeout": 90.0, "prio": 92, "meta": meta_st3,
    }

    # 5. sk3_f2_r10 (sk3 over F_2 at r=10, 97 2-level branches, top 16 cubed -d 4)
    T_sk3 = build_structured_tensor("sk", 3)
    Tc_sk3, lifts_sk3 = concise_reduction(T_sk3, 2)
    perm_sk3 = _canonical_mode_perm(Tc_sk3.dims)
    specs_sk3, meta_sk3 = build_orbit_branch_specs("sk", 3, 2, Tc_sk3, lifts_sk3, perm_sk3, split_B_orbit_indices=[0, 1, 2])
    targets_setup["sk3_f2_r10"] = {
        "T_orig": T_sk3, "Tc": Tc_sk3, "lifts": lifts_sk3, "blocks": [], "peel_cost": 0,
        "op": "sk", "n": 3, "q": 2, "r_core": 10, "r_orig": 10, "perm": perm_sk3,
        "base_specs": specs_sk3, "cube_top_k": 16, "cube_depth": 4,
        "init_timeout": 35.0, "final_timeout": 90.0, "prio": 88, "meta": meta_sk3,
    }

    # Initial parallel march_cu cubing
    t_cube0 = time.time()
    cube_reqs = []
    for tid, cfg in targets_setup.items():
        Tc = cfg["Tc"]
        for b_id in range(min(cfg["cube_top_k"], len(cfg["base_specs"]))):
            sp = cfg["base_specs"][b_id]
            cube_reqs.append((
                tid, b_id, Tc.name, Tc.dims, dict(Tc.entries), cfg["q"], cfg["r_core"], cfg["perm"],
                sp["fixed_A0"], sp["fixed_B0"], sp["forbidden_A_vecs"], cfg["cube_depth"],
                str(work_base / "cubing"),
            ))
    cubed_map = {}
    with ProcessPoolExecutor(max_workers=MAX_WORKERS) as ex:
        for tid, b_id, ok, cubes, method in ex.map(_initial_cube_worker, cube_reqs):
            cubed_map[(tid, b_id)] = (ok, cubes, method)
    cube_elapsed = round(time.time() - t_cube0, 2)
    print(f"=== Stage 2B: Initial parallel march_cu cubing on {len(cube_reqs)} branches took {cube_elapsed}s ===", flush=True)

    # Assemble flat LPT queue
    target_meta: Dict[str, Dict[str, object]] = {}
    all_tasks: List[Tuple[Tuple, Dict[str, object]]] = []
    # Track exact remaining open obligations per target (every UNSAT leaf decrements by 1;
    # re-cubing 1 timed-out job into (ref + m cubes) adds (m) net obligations!)
    open_obligations: Dict[str, int] = {}

    for tid, cfg in targets_setup.items():
        Tc = cfg["Tc"]
        tasks_t = []
        for b_id, sp in enumerate(cfg["base_specs"]):
            if (tid, b_id) in cubed_map:
                ok, cubes, _method = cubed_map[(tid, b_id)]
                if ok:
                    tasks_t.append({
                        "target_id": tid, "branch_id": b_id, "branch_tag": f"{tid}_b{b_id:03d}_ref",
                        "Tc_name": Tc.name, "Tc_dims": Tc.dims, "Tc_entries": dict(Tc.entries),
                        "q": cfg["q"], "rank": cfg["r_core"], "mode_perm": cfg["perm"],
                        "assume_minimal": True,
                        "fixed_A0": sp["fixed_A0"], "fixed_B0": sp["fixed_B0"],
                        "forbidden_A_vecs": sp["forbidden_A_vecs"],
                        "is_refutation": True, "refute_cubes": cubes, "cube_lits": [],
                        "rec_depth": 0,
                        "work_dir": str(work_base / tid), "timeout_sec": cfg["final_timeout"],
                        "lpt_prio": (cfg["prio"], 3, -len(sp["forbidden_A_vecs"]), -b_id, 0),
                    })
                for c_idx, c_lits in enumerate(cubes):
                    tasks_t.append({
                        "target_id": tid, "branch_id": b_id, "branch_tag": f"{tid}_b{b_id:03d}_c{c_idx:03d}",
                        "Tc_name": Tc.name, "Tc_dims": Tc.dims, "Tc_entries": dict(Tc.entries),
                        "q": cfg["q"], "rank": cfg["r_core"], "mode_perm": cfg["perm"],
                        "assume_minimal": True,
                        "fixed_A0": sp["fixed_A0"], "fixed_B0": sp["fixed_B0"],
                        "forbidden_A_vecs": sp["forbidden_A_vecs"],
                        "is_refutation": False, "cube_lits": c_lits,
                        "rec_depth": 0,
                        "work_dir": str(work_base / tid), "timeout_sec": cfg["init_timeout"],
                        "lpt_prio": (cfg["prio"], 2, -len(sp["forbidden_A_vecs"]), -b_id, -c_idx),
                    })
            else:
                tasks_t.append({
                    "target_id": tid, "branch_id": b_id, "branch_tag": f"{tid}_b{b_id:03d}",
                    "Tc_name": Tc.name, "Tc_dims": Tc.dims, "Tc_entries": dict(Tc.entries),
                    "q": cfg["q"], "rank": cfg["r_core"], "mode_perm": cfg["perm"],
                    "assume_minimal": True,
                    "fixed_A0": sp["fixed_A0"], "fixed_B0": sp["fixed_B0"],
                    "forbidden_A_vecs": sp["forbidden_A_vecs"],
                    "is_refutation": False, "cube_lits": [],
                    "rec_depth": 0,
                    "work_dir": str(work_base / tid), "timeout_sec": cfg["init_timeout"],
                    "lpt_prio": (cfg["prio"], 1, -len(sp["forbidden_A_vecs"]), -b_id, 0),
                })

        open_obligations[tid] = len(tasks_t)
        target_meta[tid] = {
            "target_id": tid, "op": cfg["op"], "n": cfg["n"], "q": cfg["q"],
            "peel_cost": cfg["peel_cost"], "r_core": cfg["r_core"], "r_orig": cfg["r_orig"],
            "core_dims": list(Tc.dims), "mode_perm": list(cfg["perm"]),
            "n_init_jobs": len(tasks_t), "n_recubes": 0,
            "n_unsat_leaves": 0, "n_lrat_verified": 0, "n_sat": 0, "n_hard_timeout": 0,
            "open_obligations": len(tasks_t),
            "total_conflicts": 0, "total_cpu_sec": 0.0, "total_lrat_bytes": 0,
            "n_vars": None, "n_clauses": None, "status": "PENDING",
            **cfg["meta"],
        }
        print(f"  {tid:<16} core={Tc.dims} r_orig={cfg['r_orig']} init_jobs={len(tasks_t)}", flush=True)
        for tk in tasks_t:
            all_tasks.append((tk["lpt_prio"], tk))

    all_tasks.sort(key=lambda x: x[0], reverse=True)
    queue = deque([tk for _k, tk in all_tasks])
    print(f"Queued {len(queue)} total flat LPT jobs across {len(targets_setup)} targets.", flush=True)

    total_job_cpu_sec = 0.0
    total_job_wall_sec = 0.0
    total_completed_jobs = 0
    total_skipped_jobs = 0
    recube_seq = 0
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
            c_tm = dict(tm)
            c_tm["open_obligations"] = open_obligations[tid]
            c_tm["total_cpu_sec"] = round(c_tm["total_cpu_sec"], 3)
            if c_tm["status"] != "SAT":
                if open_obligations[tid] == 0 and c_tm["n_hard_timeout"] == 0 and c_tm["n_unsat_leaves"] == c_tm["n_lrat_verified"]:
                    c_tm["status"] = "CERTIFIED_UNSAT"
                elif c_tm["n_hard_timeout"] > 0:
                    c_tm["status"] = "TIMEOUT_PARTIAL"
                else:
                    c_tm["status"] = "RUNNING"
            summary_targets[tid] = c_tm

        with open(out_path, "w") as f:
            json.dump(
                {
                    "cubing_sec": cube_elapsed,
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
            in_flight[ex.submit(solve_cubed_cnf_task, tk)] = tk

        while in_flight:
            done_set, _ = wait(in_flight.keys(), return_when=FIRST_COMPLETED)
            for fut in done_set:
                tk = in_flight.pop(fut)
                res = fut.result()
                tid = res["target_id"]
                tm = target_meta[tid]
                cfg = targets_setup[tid]

                total_completed_jobs += 1
                total_job_cpu_sec += float(res.get("job_cpu_sec", 0.0))
                total_job_wall_sec += float(res.get("job_wall_sec", 0.0))
                tm["total_conflicts"] += int(res.get("conflicts", 0))
                tm["total_cpu_sec"] += float(res.get("job_cpu_sec", 0.0))
                if tm["n_vars"] is None:
                    tm["n_vars"] = res.get("n_vars")
                    tm["n_clauses"] = res.get("n_clauses")

                if res["status"] == "UNSAT":
                    assert res.get("lrat_verified"), f"LRAT not verified on {res['branch_tag']}"
                    tm["n_unsat_leaves"] += 1
                    tm["n_lrat_verified"] += 1
                    tm["total_lrat_bytes"] += int(res.get("lrat_bytes", 0))
                    open_obligations[tid] -= 1
                    if open_obligations[tid] == 0 and tm["n_hard_timeout"] == 0:
                        tm["status"] = "CERTIFIED_UNSAT"
                        print(f"\n*** [CERTIFIED UNSAT] {tid}: ALL {tm['n_unsat_leaves']} leaves + refutations LRAT-VERIFIED! "
                              f"(recubes={tm['n_recubes']}, cpu={tm['total_cpu_sec']:.1f}s, conflicts={tm['total_conflicts']:,}) ***", flush=True)
                elif res["status"] == "SAT":
                    tm["n_sat"] += 1
                    if tm["status"] != "SAT":
                        if cfg["blocks"]:
                            factors_orig = lift_peeled_core_witness(
                                cfg["T_orig"], res["factors_c"], cfg["lifts"], cfg["blocks"], cfg["q"]
                            )
                        else:
                            factors_orig = lift_factors(res["factors_c"], cfg["lifts"], cfg["q"])
                            assert verify_decomposition(cfg["T_orig"], factors_orig, cfg["q"])
                        tm["status"] = "SAT"
                        tm["verified_witness"] = True
                        wpath = run_dir / f"results/witness_{tid}.json"
                        with open(wpath, "w") as wf:
                            json.dump({
                                "op": cfg["op"], "n": cfg["n"], "q": cfg["q"],
                                "r_orig": cfg["r_orig"], "r_core": cfg["r_core"],
                                "factors_orig": factors_orig,
                            }, wf)
                        print(f"\n*** [VERIFIED SAT] {tid}: LIFTED & VERIFIED rank-{cfg['r_orig']} F_{cfg['q']} witness! ***", flush=True)
                else:
                    # Adaptive recursive march_cu re-cubing!
                    cur_depth = tk.get("rec_depth", 0)
                    if (
                        not tk.get("is_refutation", False)
                        and cur_depth < MAX_REC_DEPTH
                        and (time.time() - t_exec_start) < (MAX_WALL_SEC - 60.0)
                        and tm["status"] != "SAT"
                    ):
                        recube_seq += 1
                        tm["n_recubes"] += 1
                        parent_lits = list(tk.get("cube_lits") or [])
                        sub_depth = 3  # 8 sub-cubes
                        ok, sub_cubes, _meth = _cube_task_with_parent(
                            cfg["Tc"], cfg["q"], cfg["r_core"], cfg["perm"],
                            tk["fixed_A0"], tk["fixed_B0"], tk["forbidden_A_vecs"],
                            parent_lits, sub_depth, work_base / "recubing",
                            f"{tk['branch_tag']}_rc{recube_seq}",
                        )
                        nxt_depth = cur_depth + 1
                        nxt_to = cfg["final_timeout"] if nxt_depth >= MAX_REC_DEPTH else cfg["init_timeout"]
                        new_tasks = []
                        if ok:
                            new_tasks.append({
                                "target_id": tid, "branch_id": tk["branch_id"],
                                "branch_tag": f"{tk['branch_tag']}_r{recube_seq}_ref",
                                "Tc_name": cfg["Tc"].name, "Tc_dims": cfg["Tc"].dims, "Tc_entries": dict(cfg["Tc"].entries),
                                "q": cfg["q"], "rank": cfg["r_core"], "mode_perm": cfg["perm"],
                                "assume_minimal": True,
                                "fixed_A0": tk["fixed_A0"], "fixed_B0": tk["fixed_B0"],
                                "forbidden_A_vecs": tk["forbidden_A_vecs"],
                                "is_refutation": True, "refute_cubes": sub_cubes, "cube_lits": parent_lits,
                                "rec_depth": nxt_depth,
                                "work_dir": str(work_base / tid), "timeout_sec": cfg["final_timeout"],
                            })
                        for j, dlits in enumerate(sub_cubes):
                            new_tasks.append({
                                "target_id": tid, "branch_id": tk["branch_id"],
                                "branch_tag": f"{tk['branch_tag']}_r{recube_seq}_s{j:02d}",
                                "Tc_name": cfg["Tc"].name, "Tc_dims": cfg["Tc"].dims, "Tc_entries": dict(cfg["Tc"].entries),
                                "q": cfg["q"], "rank": cfg["r_core"], "mode_perm": cfg["perm"],
                                "assume_minimal": True,
                                "fixed_A0": tk["fixed_A0"], "fixed_B0": tk["fixed_B0"],
                                "forbidden_A_vecs": tk["forbidden_A_vecs"],
                                "is_refutation": False, "cube_lits": parent_lits + dlits,
                                "rec_depth": nxt_depth,
                                "work_dir": str(work_base / tid), "timeout_sec": nxt_to,
                            })
                        # Replace 1 timed-out obligation with len(new_tasks) new obligations
                        open_obligations[tid] += (len(new_tasks) - 1)
                        # Push to FRONT of queue (LPT: finish near-closed targets!)
                        for nt in reversed(new_tasks):
                            queue.appendleft(nt)
                    else:
                        tm["n_hard_timeout"] += 1

            if (time.time() - t_exec_start) < MAX_WALL_SEC:
                while len(in_flight) < MAX_WORKERS:
                    tk = next_runnable_task()
                    if tk is None:
                        break
                    in_flight[ex.submit(solve_cubed_cnf_task, tk)] = tk

            now = time.time()
            if now - last_log >= 25.0:
                wall_now = now - t_exec_start
                print(
                    f"[t={wall_now:5.1f}s] done={total_completed_jobs} inflight={len(in_flight)} q={len(queue)} | "
                    f"EffPar(worker)={total_job_wall_sec/wall_now:.2f}/16 EffPar(cpu)={total_job_cpu_sec/wall_now:.2f}/16 | "
                    + " ".join(f"{k}:{open_obligations[k]}" for k in target_meta),
                    flush=True,
                )
                save_snapshot()
                last_log = now

    save_snapshot()
    wall_tot = time.time() - t_exec_start
    print(f"\n=== STAGE 2B FINISHED in {wall_tot:.2f}s ===")
    print(f"Effective Parallelism (worker wall): {total_job_wall_sec/wall_tot:.2f} / {MAX_WORKERS}")
    print(f"Effective Parallelism (solver+lrat CPU): {total_job_cpu_sec/wall_tot:.2f} / {MAX_WORKERS}")
    for tid, tm in target_meta.items():
        st = tm["status"]
        if st != "SAT":
            st = "CERTIFIED_UNSAT" if (open_obligations[tid] == 0 and tm["n_hard_timeout"] == 0) else "TIMEOUT_PARTIAL"
        print(
            f"  {tid:<16} {st:<16} unsat={tm['n_unsat_leaves']:>4} open={open_obligations[tid]:>3} "
            f"recubes={tm['n_recubes']:>2} hard_to={tm['n_hard_timeout']:>2} cpu={tm['total_cpu_sec']:>7.1f}s "
            f"confl={tm['total_conflicts']:>11,}"
        )


if __name__ == "__main__":
    main()
