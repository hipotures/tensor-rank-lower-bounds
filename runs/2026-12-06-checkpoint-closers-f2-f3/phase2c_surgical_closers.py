"""
Run 009 — Stage 2C: Surgical 16-Core Theorem Closer Campaign
(Zero-Recomputation Tree-Complete Import + Certified `assume_minimal=True` + Deep Adaptive Cubing).

Step 1 (~15s): Certify remaining 2 branches of `st3_pp_f3_r6` and 3 branches of `wt3_pp_f3_r6`
  (assume_minimal=True is 100% sound because concise dims (4,4,6) => flattening LB = 6).
  Unlocks 100% sound `assume_minimal=True` for `st3_pp_f3_r7` and `wt3_pp_f3_r7`!

Step 2 (~17m max, Single Flat 16-Core LPT Queue, NO premature pause guard):
  1. `ss3_f2_r10`    (prio 130) — Imports 331 verified leaves of b000..b004 (100% tree-complete!)
                                   Pre-cubes the 21 L3 hard leaves at depth 4; runs b005..b036.
                                   => RAISES ss3, sw3, ww3 OVER F_2/Z FROM 10 -> 11!
  2. `st3_pp_f3_r7`  (prio 110) — Imports 7/11 verified orbits from Phase 1; 74 2-lvl branches
                                   with CERTIFIED `assume_minimal=True`!
                                   => CLOSES st3 OVER Q AT EXACT RANK 10 (10th Q-CLOSURE)!
  3. `wt3_pp_f3_r7`  (prio  95) — Imports 7/11 verified orbits from Phase 1; 74 2-lvl branches
                                   with CERTIFIED `assume_minimal=True`!
                                   => RAISES wt3 OVER Q TO >= 10 (gap 1)!
  4. `kt4_d1_f2_r11` (prio  80) — 5x5x9, cost=1, |G|=256, 16 orbs (assume_minimal=True sound via Run 008 R>=12)
                                   => TESTS R_{F_2}(kt4) >= 13!
"""

from __future__ import annotations

import json
import sys
import time
from concurrent.futures import ProcessPoolExecutor, as_completed
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Set, Tuple

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / "code"))

from peeling import apply_verified_lossy_chain
from sat_tensor_rank import (
    _canonical_mode_perm,
    build_orbit_branch_specs,
    build_orbit_branch_specs_from_gens,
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
WORK_DIR = REPO_ROOT / "work/scratch/run009_phase2c"
WORK_DIR.mkdir(parents=True, exist_ok=True)

STAGE_WALL_GUARD_SEC = 1020.0   # 17 minutes max (keeps Run 009 strictly within 45-min cap)
MAX_REC_LEVEL = 5               # Deep adaptive cubing so NO single leaf stalls a core


def cube_branch_to_tasks(
    base_task: Dict[str, object],
    cube_depth: int,
    rec_level: int,
    timeout_sec: float,
    priority: int,
    parent_lits: Optional[List[int]] = None,
    tag_suffix_prefix: str = "L",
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
    cnf_path = WORK_DIR / f"csrc_{tag_prefix}_{tag_suffix_prefix}{rec_level}.cnf"
    cubes_path = WORK_DIR / f"cout_{tag_prefix}_{tag_suffix_prefix}{rec_level}.cubes"
    enc.cnf.write_dimacs(cnf_path)

    ok, cubes = generate_march_cubes(cnf_path, cubes_path, depth=cube_depth, timeout_sec=12.0)
    cnf_path.unlink(missing_ok=True)
    cubes_path.unlink(missing_ok=True)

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
        "branch_tag": f"{tag_prefix}_{tag_suffix_prefix}{rec_level}_ref",
        "cube_lits": p_lits,
        "is_refutation": True,
        "refute_cubes": cubes,
        "rec_level": rec_level,
        "timeout_sec": max(45.0, timeout_sec),
        "priority": priority + 3,
    })
    out_tasks.append(ref_task)

    for ci, c_lits in enumerate(cubes):
        leaf = dict(base_task)
        leaf.update({
            "branch_tag": f"{tag_prefix}_{tag_suffix_prefix}{rec_level}_c{ci:03d}",
            "cube_lits": p_lits + list(c_lits),
            "is_refutation": False,
            "refute_cubes": [],
            "rec_level": rec_level,
            "timeout_sec": timeout_sec,
            "priority": priority,
        })
        out_tasks.append(leaf)
    return out_tasks


def step1_certify_r6() -> Dict[str, dict]:
    """Finish the 2 remaining branches of st3_pp_f3_r6 and 3 of wt3_pp_f3_r6 with march_cu -d 4."""
    t0 = time.time()
    p1 = json.loads((RES_DIR / "phase1_screening_and_seed.json").read_text())["targets"]
    remaining_bids = {
        "st3_pp_f3_r6": [18, 20],
        "wt3_pp_f3_r6": [18, 20, 21],
    }
    jobs = []
    r6_meta = {}
    for op in ("st", "wt"):
        tid = f"{op}3_pp_f3_r6"
        p1_t = p1[tid]
        hard = list(p1_t["timeout_branch_ids"])
        ch = apply_verified_lossy_chain(build_structured_tensor(op, 3), 3, [(1, 5), (0, 0)], True)
        Tc = ch["Tc_core"]
        mp = _canonical_mode_perm(Tc.dims)
        gens = discover_small_tensor_auts(permute_tensor(Tc, mp), 3)
        specs, _ = build_orbit_branch_specs_from_gens(
            Tc, 3, mp, gens, split_B_orbit_indices=hard, max_b_orbits_per_a=64, max_group_elements=4096, use_mode_swap=True
        )
        r6_meta[tid] = {"n_queued": 0, "n_unsat": 0, "cpu_sec": 0.0, "conflicts": 0}
        for bid in remaining_bids[tid]:
            sp = specs[bid]
            base = {
                "target_id": tid,
                "branch_id": bid,
                "branch_tag": f"{tid}_2lvl_b{bid:03d}",
                "Tc_name": Tc.name,
                "Tc_dims": list(Tc.dims),
                "Tc_entries": dict(Tc.entries),
                "q": 3,
                "rank": 6,
                "assume_minimal": True,  # Sound: concise dims (4,4,6) => flattening LB = 6!
                "mode_perm": list(mp),
                "work_dir": str(WORK_DIR),
                **sp,
            }
            sub = cube_branch_to_tasks(base, cube_depth=4, rec_level=0, timeout_sec=60.0, priority=150)
            r6_meta[tid]["n_queued"] += len(sub)
            jobs.extend(sub)

    print(f"Step 1 (r''=6 closer): Launching {len(jobs)} cubed jobs on 16 cores...")
    total_cpu = 0.0
    with ProcessPoolExecutor(max_workers=16) as ex:
        futs = [ex.submit(solve_cubed_cnf_task, j) for j in jobs]
        for fut in as_completed(futs):
            res = fut.result()
            tid = res["target_id"]
            cpu = float(res.get("job_cpu_sec", 0.0))
            total_cpu += cpu
            r6_meta[tid]["cpu_sec"] = round(r6_meta[tid]["cpu_sec"] + cpu, 3)
            r6_meta[tid]["conflicts"] += int(res.get("conflicts", 0))
            assert res["status"] == "UNSAT" and res.get("lrat_verified"), f"r''=6 failed on {res['branch_tag']}: {res['status']}"
            r6_meta[tid]["n_unsat"] += 1

    wall = round(time.time() - t0, 3)
    for tid, rm in r6_meta.items():
        assert rm["n_unsat"] == rm["n_queued"]
        rm["status"] = "UNSAT_LRAT_CERTIFIED"
        print(f"  [CERTIFIED UNSAT+LRAT] {tid}: {rm['n_unsat']}/{rm['n_queued']} final cubes verified (CPU={rm['cpu_sec']}s) => R >= 7 => assume_minimal=True SOUND for r''=7!")
    print(f"Step 1 finished in wall={wall}s, CPU={total_cpu:.2f}s, eff={total_cpu/wall:.2f}/16\n")
    return {"wall_sec": wall, "total_cpu_sec": round(total_cpu, 3), "targets": r6_meta}


def compact_pending_spec(task: Dict[str, object]) -> Dict[str, object]:
    return {
        "target_id": task["target_id"],
        "branch_id": task["branch_id"],
        "branch_tag": task["branch_tag"],
        "a_orbit_idx": task.get("a_orbit_idx"),
        "b_orbit_idx": task.get("b_orbit_idx"),
        "is_refutation": bool(task.get("is_refutation", False)),
        "refute_cubes": list(task.get("refute_cubes") or []) if task.get("is_refutation", False) else [],
        "rec_level": int(task.get("rec_level", 0)),
        "cube_lits": list(task.get("cube_lits") or []),
    }


def build_surgical_jobs() -> Tuple[List[Dict[str, object]], Dict[str, Dict[str, object]]]:
    p1 = json.loads((RES_DIR / "phase1_screening_and_seed.json").read_text())["targets"]
    p2_ckpt = json.loads((RES_DIR / "phase2_checkpoint.json").read_text())["targets"]
    p2b = json.loads((RES_DIR / "phase2b_r6_and_audit.json").read_text())["ss3_audit"]

    all_jobs: List[Dict[str, object]] = []
    tmeta: Dict[str, Dict[str, object]] = {}

    # ------------------------------------------------------------------
    # 1. ss3_f2_r10 (prio 130): Import 100% tree-complete b000..b004 from phase2_checkpoint.json!
    # ------------------------------------------------------------------
    for b in range(5):
        assert p2b[f"b{b:03d}"]["tree_complete"] is True, f"ss3 b{b:03d} tree not complete!"
    ss3_prev = p2_ckpt["ss3_f2_r10"]
    ver_ss3 = [t for t in ss3_prev["verified_leaf_tags"] if any(t.startswith(f"ss3_f2_r10_b{b:03d}_") for b in range(5))]
    rem_b04 = [x for x in ss3_prev["hard_timeout_specs"] + ss3_prev.get("pending_specs", []) if int(x["branch_id"]) < 5]

    T_ss = build_structured_tensor("ss", 3)
    Tc_ss2, lifts_ss2 = concise_reduction(T_ss, 2)
    mp_ss2 = _canonical_mode_perm(Tc_ss2.dims)
    specs_ss2, meta_ss2 = build_orbit_branch_specs(
        "ss", 3, 2, Tc_ss2, lifts_ss2, mp_ss2,
        split_B_orbit_indices=[0, 1, 2, 3], max_b_orbits_per_a=128, max_group_elements=8192, use_mode_swap=True
    )

    tmeta["ss3_f2_r10"] = {
        "q": 2, "core_rank": 10, "peel_cost": 0, "implied_full_lb_if_unsat": 11,
        "core_dims": list(Tc_ss2.dims), "mode_perm": list(mp_ss2), "assume_minimal": True,
        "aut_meta": meta_ss2, "n_base_branches": len(specs_ss2),
        "imported_unsat_count": len(ver_ss3),
        "imported_from": "phase2_checkpoint.json (b000..b004 tree-complete verified)",
        "jobs_queued": 0, "jobs_done": 0, "jobs_unsat": 0, "jobs_recubed": 0, "jobs_hard_timeout": 0,
        "sat_found": False, "total_conflicts": 0, "total_cpu_sec": 0.0,
        "verified_leaf_tags": [f"IMP_P2:{t}" for t in ver_ss3],
        "hard_timeout_specs": [],
    }

    # Queue remaining 170 leaves of b000..b004 (pre-cube L3 hard leaves at depth 4 immediately!)
    for item in rem_b04:
        bid = int(item["branch_id"])
        sp = specs_ss2[bid]
        base = {
            "target_id": "ss3_f2_r10",
            "branch_id": bid,
            "branch_tag": item["branch_tag"],
            "Tc_name": Tc_ss2.name,
            "Tc_dims": list(Tc_ss2.dims),
            "Tc_entries": dict(Tc_ss2.entries),
            "q": 2, "rank": 10, "assume_minimal": True, "mode_perm": list(mp_ss2),
            "work_dir": str(WORK_DIR),
            **sp,
        }
        rec_lvl = int(item.get("rec_level", 0))
        if not item.get("is_refutation", False) and rec_lvl >= 3:
            # Pre-cube previously timed-out L3 leaf into 16 parallel L4 cubes!
            sub = cube_branch_to_tasks(
                base, cube_depth=4, rec_level=4, timeout_sec=60.0, priority=132,
                parent_lits=list(item.get("cube_lits") or []), tag_suffix_prefix="F"
            )
            tmeta["ss3_f2_r10"]["jobs_queued"] += len(sub)
            all_jobs.extend(sub)
        else:
            leaf = dict(base)
            leaf.update({
                "cube_lits": list(item.get("cube_lits") or []),
                "is_refutation": bool(item.get("is_refutation", False)),
                "refute_cubes": list(item.get("refute_cubes") or []),
                "rec_level": rec_lvl,
                "timeout_sec": 50.0,
                "priority": 131 if item.get("is_refutation", False) else 130,
            })
            tmeta["ss3_f2_r10"]["jobs_queued"] += 1
            all_jobs.append(leaf)

    # Queue b005..b036 cleanly! (b005..b009 at depth 4, b010..b036 raw)
    for bid in range(5, len(specs_ss2)):
        sp = specs_ss2[bid]
        base = {
            "target_id": "ss3_f2_r10",
            "branch_id": bid,
            "branch_tag": f"ss3_f2_r10_b{bid:03d}",
            "Tc_name": Tc_ss2.name,
            "Tc_dims": list(Tc_ss2.dims),
            "Tc_entries": dict(Tc_ss2.entries),
            "q": 2, "rank": 10, "assume_minimal": True, "mode_perm": list(mp_ss2),
            "work_dir": str(WORK_DIR),
            **sp,
        }
        if bid < 10:
            sub = cube_branch_to_tasks(base, cube_depth=4, rec_level=0, timeout_sec=45.0, priority=129)
            tmeta["ss3_f2_r10"]["jobs_queued"] += len(sub)
            all_jobs.extend(sub)
        else:
            leaf = dict(base)
            leaf.update({
                "cube_lits": [], "is_refutation": False, "refute_cubes": [],
                "rec_level": 0, "timeout_sec": 45.0, "priority": 128,
            })
            tmeta["ss3_f2_r10"]["jobs_queued"] += 1
            all_jobs.append(leaf)

    # ------------------------------------------------------------------
    # 2 & 3. st3_pp_f3_r7 (prio 110) & wt3_pp_f3_r7 (prio 95) with CERTIFIED assume_minimal=True!
    # ------------------------------------------------------------------
    for op, prio in (("st", 110), ("wt", 95)):
        tid = f"{op}3_pp_f3_r7"
        p1_t = p1[tid]
        imp = set(p1_t["verified_branch_ids"])
        hard = list(p1_t["timeout_branch_ids"])
        ch = apply_verified_lossy_chain(build_structured_tensor(op, 3), 3, [(1, 5), (0, 0)], True)
        Tc = ch["Tc_core"]
        mp = _canonical_mode_perm(Tc.dims)
        gens = discover_small_tensor_auts(permute_tensor(Tc, mp), 3)
        specs, meta = build_orbit_branch_specs_from_gens(
            Tc, 3, mp, gens, split_B_orbit_indices=hard, max_b_orbits_per_a=64, max_group_elements=4096, use_mode_swap=True
        )
        tmeta[tid] = {
            "q": 3, "core_rank": 7, "peel_cost": ch["total_cost"], "implied_full_lb_if_unsat": ch["total_cost"] + 8,
            "core_dims": list(Tc.dims), "mode_perm": list(mp), "assume_minimal": True,
            "aut_meta": meta, "n_base_branches": len(specs),
            "imported_unsat_count": len(imp),
            "imported_from": "phase1_screening_and_seed.json (orbits [4..10])",
            "jobs_queued": 0, "jobs_done": 0, "jobs_unsat": 0, "jobs_recubed": 0, "jobs_hard_timeout": 0,
            "sat_found": False, "total_conflicts": 0, "total_cpu_sec": 0.0,
            "verified_leaf_tags": [f"IMP_P1:{tid}_b{k:03d}" for k in sorted(imp)],
            "hard_timeout_specs": [],
        }
        for i, sp in enumerate(specs):
            if sp["a_orbit_idx"] in imp and sp["b_orbit_idx"] is None:
                continue
            base = {
                "target_id": tid,
                "branch_id": i,
                "branch_tag": f"{tid}_am_b{i:03d}",
                "Tc_name": Tc.name,
                "Tc_dims": list(Tc.dims),
                "Tc_entries": dict(Tc.entries),
                "q": 3, "rank": 7, "assume_minimal": True, "mode_perm": list(mp),
                "work_dir": str(WORK_DIR),
                **sp,
            }
            if i < 4:
                sub = cube_branch_to_tasks(base, cube_depth=4, rec_level=0, timeout_sec=45.0, priority=prio)
                tmeta[tid]["jobs_queued"] += len(sub)
                all_jobs.extend(sub)
            else:
                leaf = dict(base)
                leaf.update({
                    "cube_lits": [], "is_refutation": False, "refute_cubes": [],
                    "rec_level": 0, "timeout_sec": 35.0, "priority": prio,
                })
                tmeta[tid]["jobs_queued"] += 1
                all_jobs.append(leaf)

    # ------------------------------------------------------------------
    # 4. kt4_d1_f2_r11 (prio 80) — bonus n=4 bound R_{F_2}(kt4) >= 13!
    # ------------------------------------------------------------------
    ch_kt = apply_verified_lossy_chain(build_structured_tensor("kt", 4), 2, [(0, 0)], True)
    Tc_kt = ch_kt["Tc_core"]
    mp_kt = _canonical_mode_perm(Tc_kt.dims)
    gens_kt = discover_small_tensor_auts(permute_tensor(Tc_kt, mp_kt), 2)
    specs_kt, meta_kt = build_orbit_branch_specs_from_gens(
        Tc_kt, 2, mp_kt, gens_kt, max_group_elements=4096, use_mode_swap=True
    )
    tmeta["kt4_d1_f2_r11"] = {
        "q": 2, "core_rank": 11, "peel_cost": ch_kt["total_cost"], "implied_full_lb_if_unsat": ch_kt["total_cost"] + 12,
        "core_dims": list(Tc_kt.dims), "mode_perm": list(mp_kt), "assume_minimal": True,
        "aut_meta": meta_kt, "n_base_branches": len(specs_kt),
        "imported_unsat_count": 0, "imported_from": None,
        "jobs_queued": 0, "jobs_done": 0, "jobs_unsat": 0, "jobs_recubed": 0, "jobs_hard_timeout": 0,
        "sat_found": False, "total_conflicts": 0, "total_cpu_sec": 0.0,
        "verified_leaf_tags": [], "hard_timeout_specs": [],
    }
    for i, sp in enumerate(specs_kt):
        base = {
            "target_id": "kt4_d1_f2_r11",
            "branch_id": i,
            "branch_tag": f"kt4_d1_f2_r11_b{i:03d}",
            "Tc_name": Tc_kt.name,
            "Tc_dims": list(Tc_kt.dims),
            "Tc_entries": dict(Tc_kt.entries),
            "q": 2, "rank": 11, "assume_minimal": True, "mode_perm": list(mp_kt),
            "work_dir": str(WORK_DIR),
            **sp,
        }
        if i < 4:
            sub = cube_branch_to_tasks(base, cube_depth=4, rec_level=0, timeout_sec=45.0, priority=80)
            tmeta["kt4_d1_f2_r11"]["jobs_queued"] += len(sub)
            all_jobs.extend(sub)
        else:
            leaf = dict(base)
            leaf.update({
                "cube_lits": [], "is_refutation": False, "refute_cubes": [],
                "rec_level": 0, "timeout_sec": 45.0, "priority": 80,
            })
            tmeta["kt4_d1_f2_r11"]["jobs_queued"] += 1
            all_jobs.append(leaf)

    return all_jobs, tmeta


def save_ckpt(
    path: Path,
    t0: float,
    total_cpu: float,
    r6_res: dict,
    tmeta: Dict[str, dict],
    queue: List[dict],
    q_idx: int,
    recube_queue: List[dict],
    in_flight: Dict[object, dict],
    final: bool = False,
) -> None:
    wall = round(time.time() - t0, 3)
    eff_par = round(total_cpu / wall, 2) if wall > 0 else 0.0
    pending_by_tid: Dict[str, List[dict]] = {tid: [] for tid in tmeta}
    for j in recube_queue:
        pending_by_tid[j["target_id"]].append(compact_pending_spec(j))
    for j in queue[q_idx:]:
        pending_by_tid[j["target_id"]].append(compact_pending_spec(j))
    for j in in_flight.values():
        pending_by_tid[j["target_id"]].append(compact_pending_spec(j))

    snap_targets = {}
    for tid, tm in tmeta.items():
        d = dict(tm)
        if final and "status" not in d:
            d["status"] = "PARTIAL"
        d["n_pending_unverified"] = len(pending_by_tid[tid]) + len(d["hard_timeout_specs"])
        if d.get("status") not in ("UNSAT_LRAT", "SAT"):
            d["pending_specs"] = pending_by_tid[tid]
        snap_targets[tid] = d

    payload = {
        "wall_sec": wall,
        "total_cpu_sec": round(total_cpu, 3),
        "effective_parallelism": eff_par,
        "final": final,
        "step1_r6": r6_res,
        "targets": snap_targets,
    }
    tmp = path.with_suffix(".json.tmp")
    tmp.write_text(json.dumps(payload, indent=2))
    tmp.replace(path)


def main() -> None:
    r6_res = step1_certify_r6()

    t0 = time.time()
    print("Step 2 (Surgical 16-Core Closers): Building jobs...")
    queue, tmeta = build_surgical_jobs()
    queue.sort(key=lambda x: (-int(x["priority"]), x["target_id"], x["branch_tag"]))
    print(f"Prepared {len(queue)} jobs across {len(tmeta)} targets in {time.time()-t0:.2f}s:")
    for tid, tm in tmeta.items():
        print(f"  {tid:15s}: imp={tm['imported_unsat_count']:3d} | queued={tm['jobs_queued']:4d} | assume_min={tm['assume_minimal']}")

    ckpt_path = RES_DIR / "phase2c_surgical_results.json"
    total_cpu = 0.0
    sat_targets: Set[str] = set()
    in_flight: Dict[object, dict] = {}
    q_idx = 0
    recube_queue: List[dict] = []

    with ProcessPoolExecutor(max_workers=16) as ex:
        def next_job() -> Optional[dict]:
            nonlocal q_idx
            best_rec_idx = -1
            best_rec_key = None
            for idx, j in enumerate(recube_queue):
                if j["target_id"] in sat_targets:
                    continue
                k = (-int(j["priority"]), -int(j.get("rec_level", 0)), j["branch_tag"])
                if best_rec_key is None or k < best_rec_key:
                    best_rec_key = k
                    best_rec_idx = idx

            while q_idx < len(queue) and queue[q_idx]["target_id"] in sat_targets:
                q_idx += 1

            main_prio = int(queue[q_idx]["priority"]) if q_idx < len(queue) else -9999
            rec_prio = int(recube_queue[best_rec_idx]["priority"]) if best_rec_idx >= 0 else -9999

            if best_rec_idx >= 0 and rec_prio >= main_prio:
                return recube_queue.pop(best_rec_idx)
            if q_idx < len(queue):
                j = queue[q_idx]
                q_idx += 1
                return j
            return None

        def fill_pool() -> None:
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
                    w_path = RES_DIR / f"witness_{tid}.json"
                    if "factors_c" in res:
                        w_path.write_text(json.dumps({
                            "target_id": tid, "q": tm["q"], "rank": tm["core_rank"],
                            "dims": tm["core_dims"], "factors_c": res["factors_c"],
                        }))
                        tm["witness_file"] = str(w_path.relative_to(REPO_ROOT))
                    print(f"  [SAT] {tid} ({res['branch_tag']}) in {res['job_wall_sec']}s ({res.get('conflicts',0)} conf)")
                elif res["status"] == "UNSAT":
                    assert res.get("lrat_verified"), f"LRAT missing on {res['branch_tag']}!"
                    tm["jobs_unsat"] += 1
                    tm["verified_leaf_tags"].append(res["branch_tag"])
                    if (
                        tm["jobs_unsat"] + tm["jobs_recubed"] == tm["jobs_queued"]
                        and tm["jobs_hard_timeout"] == 0
                        and not tm["sat_found"]
                    ):
                        tm["status"] = "UNSAT_LRAT"
                        tot_ver = tm["jobs_unsat"] + tm["imported_unsat_count"]
                        print(
                            f"  *** [CERTIFIED UNSAT+LRAT] {tid}: {tm['jobs_unsat']} new + {tm['imported_unsat_count']} imp "
                            f"= {tot_ver} leaves+refs verified! CPU={tm['total_cpu_sec']:.1f}s conf={tm['total_conflicts']:,} "
                            f"=> R >= {tm['implied_full_lb_if_unsat']}! ***"
                        )
                else:
                    rec_lvl = int(task.get("rec_level", 0))
                    if (
                        not task.get("is_refutation", False)
                        and rec_lvl < MAX_REC_LEVEL
                        and (time.time() - t0) < STAGE_WALL_GUARD_SEC - 45.0
                        and tid not in sat_targets
                    ):
                        tm["jobs_recubed"] += 1
                        children = cube_branch_to_tasks(
                            base_task=task,
                            cube_depth=4 if rec_lvl == 0 else 3,
                            rec_level=rec_lvl + 1,
                            timeout_sec=50.0 if rec_lvl < 4 else 90.0,
                            priority=int(task["priority"]) + 1,
                            parent_lits=list(task.get("cube_lits") or []),
                            tag_suffix_prefix="R",
                        )
                        tm["jobs_queued"] += len(children)
                        recube_queue.extend(children)
                    else:
                        tm["jobs_hard_timeout"] += 1
                        tm["hard_timeout_specs"].append(compact_pending_spec(task))

                if time.time() - last_log >= 30.0:
                    el = time.time() - t0
                    ep = total_cpu / el if el > 0 else 0.0
                    parts = []
                    for k, v in tmeta.items():
                        et = v["jobs_queued"] - v["jobs_recubed"]
                        st = v.get("status", f"{v['jobs_unsat']}/{et}(t{v['jobs_hard_timeout']})")
                        parts.append(f"{k}:{st}")
                    print(f"  [t={el:5.0f}s eff={ep:5.2f}/16] " + " | ".join(parts))
                    save_ckpt(ckpt_path, t0, total_cpu, r6_res, tmeta, queue, q_idx, recube_queue, in_flight, final=False)
                    last_log = time.time()

                fill_pool()
                break

    wall = round(time.time() - t0, 3)
    eff_par = round(total_cpu / wall, 2) if wall > 0 else 0.0
    save_ckpt(ckpt_path, t0, total_cpu, r6_res, tmeta, queue, q_idx, recube_queue, in_flight, final=True)

    print("\n=== RUN 009 STAGE 2C SUMMARY ===")
    for tid, tm in tmeta.items():
        if "status" not in tm:
            tm["status"] = "PARTIAL"
        eff_total = tm["jobs_queued"] - tm["jobs_recubed"]
        print(
            f"  {tid:15s}: {tm['status']:12s} | imp={tm['imported_unsat_count']:3d} + {tm['jobs_unsat']:4d}/{eff_total:4d} UNSAT+LRAT "
            f"(rec={tm['jobs_recubed']:2d}, to={tm['jobs_hard_timeout']:2d}) | "
            f"CPU={tm['total_cpu_sec']:7.1f}s | conf={tm['total_conflicts']:,}"
        )
    print(f"Step 2 Wall={wall}s | Total CPU={total_cpu:.1f}s | Effective Parallelism={eff_par:.2f}/16")


if __name__ == "__main__":
    main()
