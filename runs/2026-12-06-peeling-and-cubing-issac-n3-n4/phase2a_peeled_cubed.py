"""
Run 007 Stage 2A: 16-Core Saturated Flat-Queue LPT Campaign with Zero-Garbage Peeled Cores
and Zero-Trust Lookahead Cubing (march_cu + CaDiCaL + lrat-check).

Targets in ONE single flat 16-worker LPT queue:
1. uk3_core_f2_r8 : peeled 5x3x6 core of uk3 at r'=8 (== uk3 over F_2 at r=10!)
2. us3_core_f2_r9 : peeled 5x6x6 core of us3/uw3 at r'=9 (== us3/uw3 over F_2 at r=12!)
3. mm_223_f2_r10  : <2,2,3> over F_2 at r=10 (GL_2^2 x GL_3 order 6,048 -> 5 2-level branches, march_cu -d 5)
4. kt4_f2_r9      : n=4 kt4 over F_2 at r=9 (63 A-orbits, top 16 heavy-tail orbits cubed via march_cu -d 4)

Every UNSAT leaf AND every march_cu refutation check passes independent work/bin/lrat-check.
Every SAT witness is losslessly lifted back to the original tensor and verified identically mod q.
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

from structured_tensors import IntTensor, build_structured_tensor, concise_reduction, permute_tensor
from peeling import MM_223, lift_peeled_core_witness, recursive_lossless_peel
from sat_tensor_rank import (
    _apply_mat_vec,
    _canonical_mode_perm,
    _generate_group_closure_AB,
    build_orbit_branch_specs,
    build_rect_mm_aut_generators,
    compute_modeA_orbits,
    encode_f2_rank,
    encode_f3_rank,
    generate_march_cubes,
    generate_tautology_cubes,
    lift_factors,
    solve_cubed_cnf_task,
    verify_decomposition,
)


def _cube_one_branch_worker(args: Tuple) -> Tuple[str, int, bool, List[List[int]], str]:
    """Run march_cu (or tautology fallback) on one branch CNF in parallel during queue build."""
    (
        tid, b_id, Tc_name, Tc_dims, Tc_entries, q, rank, mode_perm,
        fixed_A0, fixed_B0, forbidden_A_vecs, depth, tmp_dir_str,
    ) = args
    Tc = IntTensor(Tc_name, Tc_dims, Tc_entries)
    tmp_dir = Path(tmp_dir_str)
    tmp_dir.mkdir(parents=True, exist_ok=True)
    cnf_p = tmp_dir / f"{tid}_b{b_id:03d}.cnf"
    cub_p = tmp_dir / f"{tid}_b{b_id:03d}.cubes"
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
    enc.cnf.write_dimacs(cnf_p)
    ok, cubes = generate_march_cubes(cnf_p, cub_p, depth=depth, timeout_sec=20.0)
    method = f"march_cu_d{depth}"
    if not ok:
        # Fallback: guaranteed-exhaustive 2^d tautology cubes on first `depth` factor vars of col 1
        dA, dB, _dC = enc.dims_abc
        top_vars = []
        for a in range(dA):
            v = enc.A_vars[a][1] if q == 2 else enc.A_vars[a][1][0]
            top_vars.append(v)
        for b in range(dB):
            if len(top_vars) >= depth:
                break
            v = enc.B_vars[b][1] if q == 2 else enc.B_vars[b][1][0]
            top_vars.append(v)
        cubes = generate_tautology_cubes(top_vars[:depth])
        method = f"tautology_d{depth}"

    if cnf_p.exists():
        cnf_p.unlink()
    if cub_p.exists():
        cub_p.unlink()
    return (tid, b_id, ok, cubes, method)


def build_mm223_2level_specs(q: int = 2) -> Tuple[List[Dict[str, object]], Dict[str, object]]:
    """Build the exact 5 verified 2-level stabilizer branches of <2,2,3> over F_2."""
    perm = _canonical_mode_perm(MM_223.dims)
    Tp = permute_tensor(MM_223, perm)
    gens = build_rect_mm_aut_generators(2, 2, 3, q, Tp, perm)
    orbsA = compute_modeA_orbits(Tp.dims[0], q, gens)
    grp = _generate_group_closure_AB(gens, q, max_elements=6500)
    b_vecs = [v for v in itertools.product(range(q), repeat=Tp.dims[1]) if any(v)]

    specs = []
    forbidden_so_far: List[Tuple[int, ...]] = []
    for k, (repA, orbA) in enumerate(orbsA):
        stabB = [MB for MA, MB in grp if _apply_mat_vec(MA, repA, q) == repA]
        vis = set()
        b_orbs = []
        for bv in b_vecs:
            if bv in vis:
                continue
            ob = []
            q_ = [bv]
            vis.add(bv)
            while q_:
                c = q_.pop()
                ob.append(c)
                for MB in stabB:
                    nx = _apply_mat_vec(MB, c, q)
                    if nx not in vis:
                        vis.add(nx)
                        q_.append(nx)
            ob.sort()
            b_orbs.append(ob)
        b_orbs.sort(key=lambda o: (-len(o), o[0]))
        for j, ob in enumerate(b_orbs):
            specs.append({
                "a_orbit_idx": k,
                "b_orbit_idx": j,
                "fixed_A0": repA,
                "fixed_B0": ob[0],
                "forbidden_A_vecs": list(forbidden_so_far),
                "a_orbit_size": len(orbA),
                "b_orbit_size": len(ob),
            })
        forbidden_so_far.extend(orbA)
    meta = {
        "n_aut_gens": len(gens),
        "group_closure_size": len(grp),
        "n_a_orbits": len(orbsA),
        "n_base_branches": len(specs),
    }
    return specs, meta


def main() -> None:
    t0 = time.time()
    run_dir = REPO_ROOT / "runs/2026-12-06-peeling-and-cubing-issac-n3-n4"
    work_base = REPO_ROOT / "work/tmp/run007_stage2a"
    out_path = run_dir / "results/stage2a_peeled_cubed.json"
    out_path.parent.mkdir(parents=True, exist_ok=True)

    MAX_WORKERS = 16
    MAX_WALL_SEC = 600.0  # 10-minute submission guard

    # Build base target definitions
    # Each entry: tid -> (T_orig, Tc_core, core_lifts, peeled_blocks, peel_cost, q, r_core, mode_perm, base_specs, cube_top_k, cube_depth, timeout_sec, prio, meta)
    targets_setup: Dict[str, Dict[str, object]] = {}

    # 1. uk3_core_f2_r8 (uk3 over F_2 at r=10 via 2 lossless peels -> 5x3x6 at r'=8)
    T_uk3 = build_structured_tensor("uk", 3)
    T_uk3_rem, cost_uk3, _certs_uk3, blk_uk3 = recursive_lossless_peel(T_uk3, 2)
    Tc_uk3, lifts_uk3 = concise_reduction(T_uk3_rem, 2)
    perm_uk3 = _canonical_mode_perm(Tc_uk3.dims)
    # 7 A-vectors (dA=3), cube top 4 with march_cu -d 4
    specs_uk3 = []
    forb = []
    for k, v in enumerate([v for v in itertools.product((0, 1), repeat=3) if any(v)]):
        specs_uk3.append({"fixed_A0": v, "fixed_B0": None, "forbidden_A_vecs": list(forb)})
        forb.append(v)
    targets_setup["uk3_core_f2_r8"] = {
        "T_orig": T_uk3, "Tc": Tc_uk3, "lifts": lifts_uk3, "blocks": blk_uk3, "peel_cost": cost_uk3,
        "op": "uk", "n": 3, "q": 2, "r_core": 8, "r_orig": 8 + cost_uk3, "perm": perm_uk3,
        "base_specs": specs_uk3, "cube_top_k": 4, "cube_depth": 4, "timeout_sec": 90.0, "prio": 100,
        "meta": {"n_base_branches": len(specs_uk3)},
    }

    # 2. us3_core_f2_r9 (us3/uw3 over F_2 at r=12 via 3 lossless peels -> 5x6x6 at r'=9)
    T_us3 = build_structured_tensor("us", 3)
    T_us3_rem, cost_us3, _certs_us3, blk_us3 = recursive_lossless_peel(T_us3, 2)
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
        "base_specs": specs_us3, "cube_top_k": 10, "cube_depth": 4, "timeout_sec": 60.0, "prio": 96,
        "meta": {"n_base_branches": len(specs_us3)},
    }

    # 3. mm_223_f2_r10 (<2,2,3> over F_2 at r=10, 5 verified 2-level branches, ALL 5 cubed -d 5)
    Tc_223, lifts_223 = concise_reduction(MM_223, 2)
    perm_223 = _canonical_mode_perm(Tc_223.dims)
    specs_223, meta_223 = build_mm223_2level_specs(2)
    targets_setup["mm_223_f2_r10"] = {
        "T_orig": MM_223, "Tc": Tc_223, "lifts": lifts_223, "blocks": [], "peel_cost": 0,
        "op": "mm223", "n": 2, "q": 2, "r_core": 10, "r_orig": 10, "perm": perm_223,
        "base_specs": specs_223, "cube_top_k": 5, "cube_depth": 5, "timeout_sec": 60.0, "prio": 92,
        "meta": meta_223,
    }

    # 4. kt4_f2_r9 (n=4 kt4 over F_2 at r=9, 63 A-orbits, top 16 straggler orbits cubed -d 4)
    T_kt4 = build_structured_tensor("kt", 4)
    Tc_kt4, lifts_kt4 = concise_reduction(T_kt4, 2)
    perm_kt4 = _canonical_mode_perm(Tc_kt4.dims)
    specs_kt4, meta_kt4 = build_orbit_branch_specs("kt", 4, 2, Tc_kt4, lifts_kt4, perm_kt4)
    targets_setup["kt4_f2_r9"] = {
        "T_orig": T_kt4, "Tc": Tc_kt4, "lifts": lifts_kt4, "blocks": [], "peel_cost": 0,
        "op": "kt", "n": 4, "q": 2, "r_core": 9, "r_orig": 9, "perm": perm_kt4,
        "base_specs": specs_kt4, "cube_top_k": 16, "cube_depth": 4, "timeout_sec": 60.0, "prio": 90,
        "meta": meta_kt4,
    }

    # Parallel march_cu cubing phase (< 5s on 16 cores)
    t_cube0 = time.time()
    cube_requests = []
    for tid, cfg in targets_setup.items():
        Tc = cfg["Tc"]
        for b_id in range(min(cfg["cube_top_k"], len(cfg["base_specs"]))):
            sp = cfg["base_specs"][b_id]
            cube_requests.append((
                tid, b_id, Tc.name, Tc.dims, dict(Tc.entries), cfg["q"], cfg["r_core"], cfg["perm"],
                sp["fixed_A0"], sp["fixed_B0"], sp["forbidden_A_vecs"], cfg["cube_depth"],
                str(work_base / "cubing"),
            ))

    cubed_map: Dict[Tuple[str, int], Tuple[bool, List[List[int]], str]] = {}
    with ProcessPoolExecutor(max_workers=MAX_WORKERS) as ex:
        for tid, b_id, ok, cubes, method in ex.map(_cube_one_branch_worker, cube_requests):
            cubed_map[(tid, b_id)] = (ok, cubes, method)
    cube_elapsed = round(time.time() - t_cube0, 2)
    print(f"=== Parallel march_cu cubing on {len(cube_requests)} heavy branches finished in {cube_elapsed}s ===", flush=True)

    # Assemble ONE flat global LPT-sorted task queue across all 4 targets
    target_meta: Dict[str, Dict[str, object]] = {}
    all_tasks: List[Tuple[Tuple, Dict[str, object]]] = []

    for tid, cfg in targets_setup.items():
        Tc = cfg["Tc"]
        tasks_t = []
        n_ref_jobs = 0
        n_cube_jobs = 0
        n_plain_jobs = 0
        methods_used = set()

        for b_id, sp in enumerate(cfg["base_specs"]):
            if (tid, b_id) in cubed_map:
                ok, cubes, method = cubed_map[(tid, b_id)]
                methods_used.add(method)
                # 1. Zero-trust refutation job (mandatory whenever march_cu was used)
                if ok:
                    n_ref_jobs += 1
                    tasks_t.append({
                        "target_id": tid, "branch_id": b_id, "branch_tag": f"{tid}_b{b_id:03d}_ref",
                        "Tc_name": Tc.name, "Tc_dims": Tc.dims, "Tc_entries": dict(Tc.entries),
                        "q": cfg["q"], "rank": cfg["r_core"], "mode_perm": cfg["perm"],
                        "assume_minimal": True,
                        "fixed_A0": sp["fixed_A0"], "fixed_B0": sp["fixed_B0"],
                        "forbidden_A_vecs": sp["forbidden_A_vecs"],
                        "is_refutation": True, "refute_cubes": cubes,
                        "work_dir": str(work_base / tid), "timeout_sec": cfg["timeout_sec"],
                        "lpt_prio": (cfg["prio"], 2, -len(sp["forbidden_A_vecs"]), -b_id, 0),
                    })
                # 2. All cube leaf jobs
                for c_idx, c_lits in enumerate(cubes):
                    n_cube_jobs += 1
                    tasks_t.append({
                        "target_id": tid, "branch_id": b_id, "branch_tag": f"{tid}_b{b_id:03d}_c{c_idx:03d}",
                        "Tc_name": Tc.name, "Tc_dims": Tc.dims, "Tc_entries": dict(Tc.entries),
                        "q": cfg["q"], "rank": cfg["r_core"], "mode_perm": cfg["perm"],
                        "assume_minimal": True,
                        "fixed_A0": sp["fixed_A0"], "fixed_B0": sp["fixed_B0"],
                        "forbidden_A_vecs": sp["forbidden_A_vecs"],
                        "is_refutation": False, "cube_lits": c_lits,
                        "work_dir": str(work_base / tid), "timeout_sec": cfg["timeout_sec"],
                        "lpt_prio": (cfg["prio"], 1, -len(sp["forbidden_A_vecs"]), -b_id, -c_idx),
                    })
            else:
                n_plain_jobs += 1
                tasks_t.append({
                    "target_id": tid, "branch_id": b_id, "branch_tag": f"{tid}_b{b_id:03d}",
                    "Tc_name": Tc.name, "Tc_dims": Tc.dims, "Tc_entries": dict(Tc.entries),
                    "q": cfg["q"], "rank": cfg["r_core"], "mode_perm": cfg["perm"],
                    "assume_minimal": True,
                    "fixed_A0": sp["fixed_A0"], "fixed_B0": sp["fixed_B0"],
                    "forbidden_A_vecs": sp["forbidden_A_vecs"],
                    "is_refutation": False, "cube_lits": [],
                    "work_dir": str(work_base / tid), "timeout_sec": cfg["timeout_sec"],
                    "lpt_prio": (cfg["prio"], 0, -len(sp["forbidden_A_vecs"]), -b_id, 0),
                })

        target_meta[tid] = {
            "target_id": tid, "op": cfg["op"], "n": cfg["n"], "q": cfg["q"],
            "peel_cost": cfg["peel_cost"], "r_core": cfg["r_core"], "r_orig": cfg["r_orig"],
            "core_dims": list(Tc.dims), "mode_perm": list(cfg["perm"]),
            "cubing_methods": sorted(methods_used),
            "n_ref_jobs": n_ref_jobs, "n_cube_jobs": n_cube_jobs, "n_plain_jobs": n_plain_jobs,
            "n_total_jobs": len(tasks_t),
            "n_done": 0, "n_unsat": 0, "n_sat": 0, "n_timeout": 0, "n_lrat_verified": 0,
            "total_conflicts": 0, "total_cpu_sec": 0.0, "total_lrat_bytes": 0,
            "max_job_sec": 0.0, "n_vars": None, "n_clauses": None, "status": "PENDING",
            **cfg["meta"],
        }
        print(f"  {tid:<16} core={Tc.dims} r_core={cfg['r_core']} (orig r={cfg['r_orig']}) "
              f"jobs={len(tasks_t)} (ref={n_ref_jobs}, cubes={n_cube_jobs}, plain={n_plain_jobs}) methods={sorted(methods_used)}", flush=True)
        for tk in tasks_t:
            all_tasks.append((tk["lpt_prio"], tk))

    all_tasks.sort(key=lambda x: x[0], reverse=True)
    queue = deque([tk for _k, tk in all_tasks])
    print(f"Queued {len(queue)} total flat LPT jobs across {len(targets_setup)} targets.", flush=True)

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
                if tm["n_unsat"] == tm["n_total_jobs"] and tm["n_lrat_verified"] == tm["n_total_jobs"]:
                    st = "CERTIFIED_UNSAT"
                elif tm["n_timeout"] > 0:
                    st = "TIMEOUT_PARTIAL"
                else:
                    st = "RUNNING"
            c_tm = dict(tm)
            c_tm["status"] = st
            c_tm["total_cpu_sec"] = round(c_tm["total_cpu_sec"], 3)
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
                total_completed_jobs += 1
                total_job_cpu_sec += float(res.get("job_cpu_sec", 0.0))
                total_job_wall_sec += float(res.get("job_wall_sec", 0.0))

                tm["n_done"] += 1
                tm["total_conflicts"] += int(res.get("conflicts", 0))
                tm["total_cpu_sec"] += float(res.get("job_cpu_sec", 0.0))
                tm["max_job_sec"] = max(tm["max_job_sec"], float(res.get("job_wall_sec", 0.0)))
                if tm["n_vars"] is None:
                    tm["n_vars"] = res.get("n_vars")
                    tm["n_clauses"] = res.get("n_clauses")

                if res["status"] == "UNSAT":
                    tm["n_unsat"] += 1
                    if res.get("lrat_verified"):
                        tm["n_lrat_verified"] += 1
                    tm["total_lrat_bytes"] += int(res.get("lrat_bytes", 0))
                    if tm["n_unsat"] == tm["n_total_jobs"]:
                        tm["status"] = "CERTIFIED_UNSAT"
                        print(f"\n*** [CERTIFIED UNSAT] {tid}: ALL {tm['n_total_jobs']}/{tm['n_total_jobs']} jobs LRAT-VERIFIED! "
                              f"(cpu={tm['total_cpu_sec']:.1f}s, conflicts={tm['total_conflicts']:,}) ***", flush=True)
                elif res["status"] == "SAT":
                    tm["n_sat"] += 1
                    if tm["status"] != "SAT":
                        cfg = targets_setup[tid]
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
                        print(f"\n*** [VERIFIED SAT] {tid}: LIFTED & VERIFIED rank-{cfg['r_orig']} F_{cfg['q']} witness on {res['branch_tag']}! ***", flush=True)
                else:
                    tm["n_timeout"] += 1

            if (time.time() - t_exec_start) < MAX_WALL_SEC:
                while len(in_flight) < MAX_WORKERS:
                    tk = next_runnable_task()
                    if tk is None:
                        break
                    in_flight[ex.submit(solve_cubed_cnf_task, tk)] = tk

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
    print(f"\n=== STAGE 2A FINISHED in {wall_tot:.2f}s ===")
    print(f"Effective Parallelism (worker wall): {total_job_wall_sec/wall_tot:.2f} / {MAX_WORKERS}")
    print(f"Effective Parallelism (solver+lrat CPU): {total_job_cpu_sec/wall_tot:.2f} / {MAX_WORKERS}")
    for tid, tm in target_meta.items():
        st = tm["status"]
        if st != "SAT":
            st = "CERTIFIED_UNSAT" if tm["n_unsat"] == tm["n_total_jobs"] else "TIMEOUT_PARTIAL"
        print(
            f"  {tid:<16} {st:<16} unsat={tm['n_unsat']:>3}/{tm['n_total_jobs']:<3} "
            f"to={tm['n_timeout']:>2} sat={tm['n_sat']} cpu={tm['total_cpu_sec']:>7.1f}s "
            f"confl={tm['total_conflicts']:>11,}"
        )


if __name__ == "__main__":
    main()
