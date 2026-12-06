"""
Run 008 — Phase 2B Finisher: Close Remaining Hard Leaves of Near-Complete Targets
from `results/phase2b_main.json` (100% Zero-Trust Completeness Check + LRAT).

Reads `hard_timeout_specs` for any target in `phase2b_main.json` where:
  jobs_unsat + jobs_recubed + len(hard_timeout_specs) == jobs_queued
  (i.e. ZERO un-dispatched jobs!) and 0 < len(hard_timeout_specs) <= 10.
Re-cubes each remaining hard leaf with `march_cu -d 4` (with adaptive depth-3 re-cubing
and mandatory refutation LRAT checks) across all 16 cores.
"""

from __future__ import annotations

import json
import sys
import time
from concurrent.futures import ProcessPoolExecutor, as_completed
from pathlib import Path
from typing import Dict, List, Optional

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / "code"))

from sat_tensor_rank import (
    _canonical_mode_perm,
    build_orbit_branch_specs,
    encode_f2_rank,
    encode_f3_rank,
    generate_march_cubes,
    generate_tautology_cubes,
    solve_cubed_cnf_task,
)
from structured_tensors import IntTensor, build_structured_tensor, concise_reduction

RUN_DIR = Path(__file__).resolve().parent
RES_DIR = RUN_DIR / "results"
WORK_DIR = REPO_ROOT / "work/scratch/run008_finisher"
WORK_DIR.mkdir(parents=True, exist_ok=True)

FINISHER_WALL_GUARD_SEC = 240.0  # 4 minutes max


def rebuild_target_base_specs(tid: str):
    if tid == "sk3_f2_r10":
        T = build_structured_tensor("sk", 3)
        Tc, lifts = concise_reduction(T, 2)
        mp = _canonical_mode_perm(Tc.dims)
        specs, _ = build_orbit_branch_specs("sk", 3, 2, Tc, lifts, mp, split_B_orbit_indices=[0], max_group_elements=8192)
        return Tc, 2, 10, mp, specs
    if tid == "st3_p_f2_r9":
        from peeling import apply_verified_lossy_chain
        from sat_tensor_rank import build_orbit_branch_specs_from_gens, discover_small_tensor_auts
        from structured_tensors import permute_tensor
        ch_st = apply_verified_lossy_chain(build_structured_tensor("st", 3), 2, [(1, 5)], True)
        Tc = ch_st["Tc_core"]
        mp = _canonical_mode_perm(Tc.dims)
        gens = discover_small_tensor_auts(permute_tensor(Tc, mp), 2)
        specs, _ = build_orbit_branch_specs_from_gens(Tc, 2, mp, gens, max_group_elements=4096)
        return Tc, 2, 9, mp, specs
    raise ValueError(f"Unsupported finisher target: {tid}")


def cube_leaf(
    base_task: Dict[str, object],
    cube_depth: int,
    rec_level: int,
    timeout_sec: float,
    priority: int,
    parent_lits: List[int],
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
    if q == 2:
        enc = encode_f2_rank(
            Tc, rank, assume_minimal=True,
            fixed_A0=fixed_A0, fixed_B0=fixed_B0,
            forbidden_A_vecs=forb_A, forbidden_B_vecs=forb_B,
            lex_start_col=lex_start, mode_perm=mp,
        )
    else:
        enc = encode_f3_rank(
            Tc, rank, assume_minimal=True,
            fixed_A0=fixed_A0, fixed_B0=fixed_B0,
            forbidden_A_vecs=forb_A, forbidden_B_vecs=forb_B,
            lex_start_col=lex_start, mode_perm=mp,
        )
    for lit in parent_lits:
        enc.cnf.add(lit)

    tag = base_task["branch_tag"]
    cnf_path = WORK_DIR / f"fin_src_{tag}_F{rec_level}.cnf"
    cubes_path = WORK_DIR / f"fin_out_{tag}_F{rec_level}.cubes"
    enc.cnf.write_dimacs(cnf_path)
    ok, cubes = generate_march_cubes(cnf_path, cubes_path, depth=cube_depth, timeout_sec=10.0)
    if cnf_path.exists():
        cnf_path.unlink()
    if cubes_path.exists():
        cubes_path.unlink()
    if not ok:
        used = {abs(x) for x in parent_lits}
        cand = []
        for m in range(1, rank):
            for a in range(enc.dims_abc[0]):
                v = enc.A_vars[a][m] if q == 2 else enc.A_vars[a][m][0]
                if v not in used:
                    cand.append(v)
                    if len(cand) >= 3:
                        break
            if len(cand) >= 3:
                break
        cubes = generate_tautology_cubes(cand)

    out = []
    ref = dict(base_task)
    ref.update({
        "branch_tag": f"{tag}_F{rec_level}_ref",
        "cube_lits": list(parent_lits),
        "is_refutation": True,
        "refute_cubes": cubes,
        "rec_level": rec_level,
        "timeout_sec": max(45.0, timeout_sec),
        "priority": priority + 5,
    })
    out.append(ref)
    for ci, cl in enumerate(cubes):
        lf = dict(base_task)
        lf.update({
            "branch_tag": f"{tag}_F{rec_level}_c{ci:03d}",
            "cube_lits": list(parent_lits) + list(cl),
            "is_refutation": False,
            "refute_cubes": [],
            "rec_level": rec_level,
            "timeout_sec": timeout_sec,
            "priority": priority,
        })
        out.append(lf)
    return out


def main() -> None:
    t0 = time.time()
    main_data = json.loads((RES_DIR / "phase2b_main.json").read_text())
    queue: List[Dict[str, object]] = []
    fmeta: Dict[str, Dict[str, object]] = {}

    for tid in ("sk3_f2_r10", "st3_p_f2_r9"):
        tm = main_data["targets"].get(tid)
        if not tm or tm.get("status") in ("UNSAT_LRAT", "SAT"):
            continue
        hts = tm.get("hard_timeout_specs") or []
        if not hts or len(hts) > 15:
            continue
        # Zero-trust completeness check: ALL other jobs of tid must be UNSAT+LRAT or recubed!
        if tm["jobs_unsat"] + tm["jobs_recubed"] + len(hts) != tm["jobs_queued"]:
            print(f"Skipping {tid}: has un-dispatched jobs ({tm['jobs_unsat']}+{tm['jobs_recubed']}+{len(hts)} != {tm['jobs_queued']})")
            continue
        if any(h.get("is_refutation") for h in hts):
            print(f"Skipping {tid}: has timed-out refutation")
            continue

        Tc, q, rank, mp, specs = rebuild_target_base_specs(tid)
        fmeta[tid] = {
            "prev_unsat": tm["jobs_unsat"],
            "prev_cpu_sec": tm["total_cpu_sec"],
            "prev_conflicts": tm["total_conflicts"],
            "n_hard_leaves_input": len(hts),
            "jobs_queued": 0,
            "jobs_done": 0,
            "jobs_unsat": 0,
            "jobs_recubed": 0,
            "jobs_hard_timeout": 0,
            "sat_found": False,
            "total_conflicts": 0,
            "total_cpu_sec": 0.0,
        }
        prio = 100 if tid == "sk3_f2_r10" else 90
        for hi, h in enumerate(hts):
            sp = specs[h["branch_id"]]
            base = {
                "target_id": tid,
                "branch_id": h["branch_id"],
                "branch_tag": f"{h['branch_tag']}_fin{hi}",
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
            sub = cube_leaf(base, cube_depth=4, rec_level=0, timeout_sec=60.0, priority=prio, parent_lits=list(h["cube_lits"]))
            fmeta[tid]["jobs_queued"] += len(sub)
            queue.extend(sub)

    if not queue:
        print("No eligible near-complete targets to finish.")
        return

    queue.sort(key=lambda x: (-x["priority"], x["branch_tag"]))
    print(f"Finisher launching {len(queue)} jobs across {list(fmeta.keys())} on 16 cores...")

    total_cpu = 0.0
    sat_targets = set()
    in_flight = {}
    q_idx = 0
    recube_q: List[Dict[str, object]] = []

    with ProcessPoolExecutor(max_workers=16) as ex:
        def next_j() -> Optional[Dict[str, object]]:
            nonlocal q_idx
            while recube_q:
                recube_q.sort(key=lambda x: (-x["priority"], x["branch_tag"]))
                j = recube_q.pop(0)
                if j["target_id"] not in sat_targets:
                    return j
            while q_idx < len(queue):
                j = queue[q_idx]
                q_idx += 1
                if j["target_id"] not in sat_targets:
                    return j
            return None

        def fill():
            if time.time() - t0 >= FINISHER_WALL_GUARD_SEC:
                return
            while len(in_flight) < 16:
                j = next_j()
                if j is None:
                    break
                in_flight[ex.submit(solve_cubed_cnf_task, j)] = j

        fill()
        while in_flight:
            for fut in as_completed(list(in_flight.keys())):
                task = in_flight.pop(fut)
                res = fut.result()
                tid = res["target_id"]
                fm = fmeta[tid]
                fm["jobs_done"] += 1
                fm["total_conflicts"] += int(res.get("conflicts", 0))
                cpu = float(res.get("job_cpu_sec", 0.0))
                fm["total_cpu_sec"] = round(fm["total_cpu_sec"] + cpu, 3)
                total_cpu += cpu

                if res["status"] == "SAT":
                    fm["sat_found"] = True
                    fm["status"] = "SAT"
                    sat_targets.add(tid)
                    print(f"  [SAT] {tid} ({res['branch_tag']})")
                elif res["status"] == "UNSAT":
                    assert res.get("lrat_verified")
                    fm["jobs_unsat"] += 1
                    if fm["jobs_unsat"] + fm["jobs_recubed"] == fm["jobs_queued"] and fm["jobs_hard_timeout"] == 0:
                        fm["status"] = "UNSAT_LRAT_CLOSED"
                        tot_leaves = fm["prev_unsat"] + fm["jobs_unsat"]
                        tot_cpu = round(fm["prev_cpu_sec"] + fm["total_cpu_sec"], 1)
                        tot_conf = fm["prev_conflicts"] + fm["total_conflicts"]
                        print(f"  [CLOSED UNSAT+LRAT] {tid}: {tot_leaves} total leaves+refs verified! "
                              f"Combined CPU={tot_cpu}s conf={tot_conf:,}!")
                else:
                    rl = int(task.get("rec_level", 0))
                    if not task.get("is_refutation", False) and rl < 2 and (time.time() - t0) < FINISHER_WALL_GUARD_SEC - 30.0:
                        fm["jobs_recubed"] += 1
                        ch = cube_leaf(task, cube_depth=3, rec_level=rl + 1, timeout_sec=75.0,
                                       priority=int(task["priority"]) + 3, parent_lits=list(task.get("cube_lits") or []))
                        fm["jobs_queued"] += len(ch)
                        recube_q.extend(ch)
                    else:
                        fm["jobs_hard_timeout"] += 1
                fill()
                break

    wall = round(time.time() - t0, 3)
    eff_par = round(total_cpu / wall, 2) if wall > 0 else 0.0
    print(f"\nFinisher done in {wall}s | CPU={total_cpu:.1f}s | EffPar={eff_par:.2f}/16")
    for tid, fm in fmeta.items():
        if "status" not in fm:
            fm["status"] = "PARTIAL"
        print(f"  {tid}: {fm['status']} | {fm['jobs_unsat']}/{fm['jobs_queued']-fm['jobs_recubed']} UNSAT+LRAT (to={fm['jobs_hard_timeout']}) CPU={fm['total_cpu_sec']:.1f}s")

    out = {"wall_sec": wall, "total_cpu_sec": round(total_cpu, 3), "effective_parallelism": eff_par, "targets": fmeta}
    out_path = RES_DIR / "phase2b_finisher.json"
    out_path.write_text(json.dumps(out, indent=2))
    print(f"Saved -> {out_path}")


if __name__ == "__main__":
    main()
