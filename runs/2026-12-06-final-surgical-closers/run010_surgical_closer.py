"""
Run 010 — Final Surgical Closer Campaign (`ss3_f2_r10`, `st3_pp_f3_r7`, `wt3_pp_f3_r7`)
& Compute Freeze for Phase B.

Single Flat 16-Core LPT Queue (Wall Guard: 19 min, strict <= 25 min Run 010 cap):
  - ZERO RECOMPUTATION: Verifies and imports 100% tree-complete (`complete=True, missing=[]`)
    subtrees from Run 009 checkpoints:
      * Target 1 (`ss3_f2_r10`, prio 130): 917 verified leaves+refs across ALL 37 branches
        (`phase2c_surgical_results.json`); queues ONLY the 296 remaining leaves (pre-cubing
        the 10 L5 hard timeouts of b000 at depth 4).
      * Target 2 (`st3_pp_f3_r7`, prio 110): 7 verified Phase-1 orbits + 282 tree-complete
        verified leaves+refs of b000..b007 (`phase2_checkpoint.json`, assume_minimal=False);
        queues ONLY 142 remaining leaves of b000..b007 (assume_minimal=False, pre-cubing hard
        L3 leaves at depth 4) + 66 fresh 2-level branches b008..b073 with CERTIFIED
        `assume_minimal=True` (explicitly asserting Run 009 `st3_pp_f3_r6 == UNSAT_LRAT_CERTIFIED`).
      * Target 3 (`wt3_pp_f3_r7`, prio 80, overflow only): 7 verified Phase-1 orbits + 208
        tree-complete verified leaves+refs of b000..b006 (`phase2_checkpoint.json`,
        assume_minimal=False); queues 111 remaining leaves of b000..b006 + 67 fresh branches
        b007..b073 with CERTIFIED `assume_minimal=True`.
"""

from __future__ import annotations

import json
import sys
import time
from concurrent.futures import ProcessPoolExecutor, as_completed
from pathlib import Path
from typing import Dict, List, Optional, Set, Tuple

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / "code"))

from peeling import apply_verified_lossy_chain
from sat_tensor_rank import (
    _canonical_mode_perm,
    build_orbit_branch_specs,
    build_orbit_branch_specs_from_gens,
    decode_factors,
    discover_small_tensor_auts,
    encode_f2_rank,
    encode_f3_rank,
    generate_march_cubes,
    generate_tautology_cubes,
    lift_factors,
    solve_cnf_cadical,
    solve_cubed_cnf_task,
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
WORK_DIR = REPO_ROOT / "work/scratch/run010_closer"
WORK_DIR.mkdir(parents=True, exist_ok=True)

RUN009_RES = REPO_ROOT / "runs/2026-12-06-checkpoint-closers-f2-f3/results"

STAGE_WALL_GUARD_SEC = 1140.0   # 19 minutes max -> guarantees <= 25 min total Run 010 wall time
MAX_REC_LEVEL = 8               # Deep adaptive re-cubing (16 cubes per timeout) so no straggler stalls tail


def verify_soundness_prerequisites() -> Dict[str, object]:
    """
    Zero-trust soundness check before enabling assume_minimal=True on r''=7:
      1. Assert Run 009 certified st3_pp_f3_r6 and wt3_pp_f3_r6 100% UNSAT+LRAT.
      2. Verify on ss2 over F_3 that r=4 is UNSAT+LRAT and r=5 with assume_minimal=True finds
         a verified rank-5 decomposition (never excluding a genuine rank-r witness when r-1 is UNSAT).
    """
    p2c = json.loads((RUN009_RES / "phase2c_surgical_results.json").read_text())
    r6 = p2c["step1_r6"]["targets"]
    assert r6["st3_pp_f3_r6"]["status"] == "UNSAT_LRAT_CERTIFIED", "st3_pp_f3_r6 not certified!"
    assert r6["wt3_pp_f3_r6"]["status"] == "UNSAT_LRAT_CERTIFIED", "wt3_pp_f3_r6 not certified!"

    T_ss2 = build_structured_tensor("ss", 2)
    Tc2, lifts2 = concise_reduction(T_ss2, 3)
    mp2 = _canonical_mode_perm(Tc2.dims)
    p4 = WORK_DIR / "gate_ss2_r4.cnf"
    l4 = WORK_DIR / "gate_ss2_r4.lrat"
    enc4 = encode_f3_rank(Tc2, 4, assume_minimal=True, mode_perm=mp2)
    enc4.cnf.write_dimacs(p4)
    res4 = solve_cnf_cadical(p4, lrat_path=l4, timeout_sec=15.0, verify_lrat=True)
    p4.unlink(missing_ok=True)
    l4.unlink(missing_ok=True)
    assert res4["status"] == "UNSAT" and res4["lrat_verified"]

    p5 = WORK_DIR / "gate_ss2_r5.cnf"
    enc5 = encode_f3_rank(Tc2, 5, assume_minimal=True, mode_perm=mp2)
    enc5.cnf.write_dimacs(p5)
    res5 = solve_cnf_cadical(p5, timeout_sec=15.0, verify_lrat=False)
    p5.unlink(missing_ok=True)
    assert res5["status"] == "SAT"
    assert verify_decomposition(T_ss2, lift_factors(decode_factors(enc5, res5["model"]), lifts2, 3), 3)
    return {
        "st3_pp_f3_r6": r6["st3_pp_f3_r6"]["status"],
        "wt3_pp_f3_r6": r6["wt3_pp_f3_r6"]["status"],
        "ss2_f3_r4_unsat_lrat_sec": res4["wall_sec"],
        "ss2_f3_r5_sat_assume_min_sec": res5["wall_sec"],
    }


def cube_branch_to_tasks(
    base_task: Dict[str, object],
    cube_depth: int,
    rec_level: int,
    timeout_sec: float,
    priority: int,
    parent_lits: Optional[List[int]] = None,
    tag_suffix_prefix: str = "C",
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
        "priority": priority + 2,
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


def compact_pending_spec(task: Dict[str, object]) -> Dict[str, object]:
    return {
        "target_id": task["target_id"],
        "branch_id": task["branch_id"],
        "branch_tag": task["branch_tag"],
        "a_orbit_idx": task.get("a_orbit_idx"),
        "b_orbit_idx": task.get("b_orbit_idx"),
        "assume_minimal": bool(task.get("assume_minimal", True)),
        "is_refutation": bool(task.get("is_refutation", False)),
        "refute_cubes": list(task.get("refute_cubes") or []) if task.get("is_refutation", False) else [],
        "rec_level": int(task.get("rec_level", 0)),
        "cube_lits": list(task.get("cube_lits") or []),
    }


def build_run010_jobs() -> Tuple[List[Dict[str, object]], Dict[str, Dict[str, object]]]:
    p1 = json.loads((RUN009_RES / "phase1_screening_and_seed.json").read_text())["targets"]
    p2a = json.loads((RUN009_RES / "phase2_checkpoint.json").read_text())["targets"]
    p2c = json.loads((RUN009_RES / "phase2c_surgical_results.json").read_text())["targets"]

    all_jobs: List[Dict[str, object]] = []
    tmeta: Dict[str, Dict[str, object]] = {}

    # ------------------------------------------------------------------
    # TARGET 1 (FINISH FIRST, prio 130..135): ss3_f2_r10
    #   Import ALL 917 tree-complete verified leaves+refs across all 37 branches from Run 009!
    #   Queue ONLY the 296 remaining leaves (pre-cubing the 10 L5 hard timeouts of b000 at d=4)!
    # ------------------------------------------------------------------
    ss3_prev = p2c["ss3_f2_r10"]
    T_ss = build_structured_tensor("ss", 3)
    Tc_ss2, lifts_ss2 = concise_reduction(T_ss, 2)
    mp_ss2 = _canonical_mode_perm(Tc_ss2.dims)
    specs_ss2, meta_ss2 = build_orbit_branch_specs(
        "ss", 3, 2, Tc_ss2, lifts_ss2, mp_ss2,
        split_B_orbit_indices=[0, 1, 2, 3], max_b_orbits_per_a=128, max_group_elements=8192, use_mode_swap=True
    )
    assert meta_ss2["a_orbit_sizes"] == ss3_prev["aut_meta"]["a_orbit_sizes"], "ss3_f2_r10 orbit mismatch!"
    assert len(specs_ss2) == ss3_prev["n_base_branches"] == 37

    ver_ss3 = list(ss3_prev["verified_leaf_tags"])
    rem_ss3 = list(ss3_prev["hard_timeout_specs"]) + list(ss3_prev["pending_specs"])
    assert len(ver_ss3) == 917 and len(rem_ss3) == 296

    tmeta["ss3_f2_r10"] = {
        "q": 2, "core_rank": 10, "peel_cost": 0, "implied_full_lb_if_unsat": 11,
        "core_dims": list(Tc_ss2.dims), "mode_perm": list(mp_ss2), "assume_minimal": True,
        "aut_meta": meta_ss2, "n_base_branches": 37,
        "imported_unsat_count": len(ver_ss3),
        "imported_from": "Run 009 phase2c_surgical_results.json (37/37 branches tree-complete, 917 leaves+refs)",
        "jobs_queued": 0, "jobs_done": 0, "jobs_unsat": 0, "jobs_recubed": 0, "jobs_hard_timeout": 0,
        "sat_found": False, "total_conflicts": 0, "total_cpu_sec": 0.0,
        "verified_leaf_tags": [f"IMP_R9:{t}" for t in ver_ss3],
        "hard_timeout_specs": [],
    }

    hto_tags_ss3 = {x["branch_tag"] for x in ss3_prev["hard_timeout_specs"]}
    for item in rem_ss3:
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
        if item["branch_tag"] in hto_tags_ss3 and not item.get("is_refutation", False):
            # Immediately pre-cube each L5 hard timeout into 16 parallel cubes so NO straggler stalls!
            sub = cube_branch_to_tasks(
                base, cube_depth=4, rec_level=rec_lvl + 1, timeout_sec=55.0, priority=135,
                parent_lits=list(item.get("cube_lits") or []), tag_suffix_prefix="X"
            )
            tmeta["ss3_f2_r10"]["jobs_queued"] += len(sub)
            all_jobs.extend(sub)
        else:
            prio = 134 if bid == 0 else (132 if bid < 5 else 130)
            leaf = dict(base)
            leaf.update({
                "cube_lits": list(item.get("cube_lits") or []),
                "is_refutation": bool(item.get("is_refutation", False)),
                "refute_cubes": list(item.get("refute_cubes") or []),
                "rec_level": rec_lvl,
                "timeout_sec": 55.0,
                "priority": prio + (2 if item.get("is_refutation", False) else 0),
            })
            tmeta["ss3_f2_r10"]["jobs_queued"] += 1
            all_jobs.append(leaf)

    # ------------------------------------------------------------------
    # TARGET 2 (prio 110) & TARGET 3 (prio 80, overflow only):
    #   st3_pp_f3_r7 (import 7 Phase-1 + 282 tree-complete b000..b007 leaves; b008..b073 w/ assume_minimal=True!)
    #   wt3_pp_f3_r7 (import 7 Phase-1 + 208 tree-complete b000..b006 leaves; b007..b073 w/ assume_minimal=True!)
    # ------------------------------------------------------------------
    for op, prio, imported_2lvl_count in (("st", 110, 8), ("wt", 80, 7)):
        tid = f"{op}3_pp_f3_r7"
        p1_t = p1[tid]
        p2_t = p2a[tid]
        imp_a = set(p1_t["verified_branch_ids"])
        hard_a = list(p1_t["timeout_branch_ids"])

        ch = apply_verified_lossy_chain(build_structured_tensor(op, 3), 3, [(1, 5), (0, 0)], True)
        Tc = ch["Tc_core"]
        mp = _canonical_mode_perm(Tc.dims)
        gens = discover_small_tensor_auts(permute_tensor(Tc, mp), 3)
        specs, meta = build_orbit_branch_specs_from_gens(
            Tc, 3, mp, gens, split_B_orbit_indices=hard_a, max_b_orbits_per_a=64, max_group_elements=4096, use_mode_swap=True
        )
        assert meta["a_orbit_sizes"] == p1_t["aut_meta"]["a_orbit_sizes"], f"{tid} orbit mismatch!"
        assert len(specs) == p2_t["n_base_branches"] == 81

        # Extract verified leaves of b000..b{imported_2lvl_count-1} from phase2_checkpoint.json
        ver_imp_2lvl = [
            t for t in p2_t["verified_leaf_tags"]
            if any(t.startswith(f"{tid}_b{b:03d}_") or t == f"{tid}_b{b:03d}" for b in range(imported_2lvl_count))
        ]
        rem_imp_2lvl = [
            x for x in p2_t["hard_timeout_specs"] + p2_t.get("pending_specs", [])
            if int(x["branch_id"]) < imported_2lvl_count
        ]
        hto_tags = {x["branch_tag"] for x in p2_t["hard_timeout_specs"]}

        tmeta[tid] = {
            "q": 3, "core_rank": 7, "peel_cost": ch["total_cost"], "implied_full_lb_if_unsat": ch["total_cost"] + 8,
            "core_dims": list(Tc.dims), "mode_perm": list(mp),
            "assume_minimal_policy": f"b000..b{imported_2lvl_count-1:03d}: False (Run 009 tree-complete import); b{imported_2lvl_count:03d}..b073: True (certified via r''=6)",
            "aut_meta": meta, "n_base_branches": len(specs),
            "imported_unsat_count": len(imp_a) + len(ver_imp_2lvl),
            "imported_from": f"Run 009 phase1 ({len(imp_a)} orbits) + phase2_checkpoint (b000..b{imported_2lvl_count-1:03d}: {len(ver_imp_2lvl)} tree-complete leaves)",
            "jobs_queued": 0, "jobs_done": 0, "jobs_unsat": 0, "jobs_recubed": 0, "jobs_hard_timeout": 0,
            "sat_found": False, "total_conflicts": 0, "total_cpu_sec": 0.0,
            "verified_leaf_tags": [f"IMP_P1:{tid}_b{k:03d}" for k in sorted(imp_a)] + [f"IMP_P2A:{t}" for t in ver_imp_2lvl],
            "hard_timeout_specs": [],
        }

        # 1. Queue remaining leaves of imported b000..b{imported_2lvl_count-1} (keeping assume_minimal=False so cube_lits match!)
        for item in rem_imp_2lvl:
            bid = int(item["branch_id"])
            sp = specs[bid]
            base = {
                "target_id": tid,
                "branch_id": bid,
                "branch_tag": item["branch_tag"],
                "Tc_name": Tc.name,
                "Tc_dims": list(Tc.dims),
                "Tc_entries": dict(Tc.entries),
                "q": 3, "rank": 7, "assume_minimal": False, "mode_perm": list(mp),
                "work_dir": str(WORK_DIR),
                **sp,
            }
            rec_lvl = int(item.get("rec_level", 0))
            if item["branch_tag"] in hto_tags and not item.get("is_refutation", False):
                sub = cube_branch_to_tasks(
                    base, cube_depth=4, rec_level=rec_lvl + 1, timeout_sec=55.0, priority=prio + 3,
                    parent_lits=list(item.get("cube_lits") or []), tag_suffix_prefix="X"
                )
                tmeta[tid]["jobs_queued"] += len(sub)
                all_jobs.extend(sub)
            else:
                leaf = dict(base)
                leaf.update({
                    "cube_lits": list(item.get("cube_lits") or []),
                    "is_refutation": bool(item.get("is_refutation", False)),
                    "refute_cubes": list(item.get("refute_cubes") or []),
                    "rec_level": rec_lvl,
                    "timeout_sec": 55.0,
                    "priority": prio + (3 if item.get("is_refutation", False) else 1),
                })
                tmeta[tid]["jobs_queued"] += 1
                all_jobs.append(leaf)

        # 2. Queue remaining fresh 2-level branches b{imported_2lvl_count}..b073 with CERTIFIED assume_minimal=True!
        for i, sp in enumerate(specs):
            if sp["a_orbit_idx"] in imp_a and sp["b_orbit_idx"] is None:
                continue
            if i < imported_2lvl_count:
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
            leaf = dict(base)
            leaf.update({
                "cube_lits": [], "is_refutation": False, "refute_cubes": [],
                "rec_level": 0, "timeout_sec": 45.0, "priority": prio,
            })
            tmeta[tid]["jobs_queued"] += 1
            all_jobs.append(leaf)

    return all_jobs, tmeta


def save_ckpt(
    path: Path,
    t0: float,
    total_cpu: float,
    gate: dict,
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
        "soundness_gate": gate,
        "targets": snap_targets,
    }
    tmp = path.with_suffix(".json.tmp")
    tmp.write_text(json.dumps(payload, indent=2))
    tmp.replace(path)


def main() -> None:
    t_start = time.time()
    print("Run 010: Verifying soundness prerequisites & r''=6 certifications...")
    gate = verify_soundness_prerequisites()
    print(f"  Soundness gate PASSED: {gate}")

    t0 = time.time()
    print("Run 010: Importing Run 009 tree-complete checkpoints & pre-cubing hard leaves...")
    queue, tmeta = build_run010_jobs()
    queue.sort(key=lambda x: (-int(x["priority"]), x["target_id"], x["branch_tag"]))
    print(f"Prepared {len(queue)} jobs across {len(tmeta)} targets in {time.time()-t0:.2f}s:")
    for tid, tm in tmeta.items():
        print(f"  {tid:15s}: imp={tm['imported_unsat_count']:3d} | queued={tm['jobs_queued']:4d}")

    ckpt_path = RES_DIR / "run010_checkpoint.json"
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
                            cube_depth=4,
                            rec_level=rec_lvl + 1,
                            timeout_sec=60.0,
                            priority=int(task["priority"]) + 1,
                            parent_lits=list(task.get("cube_lits") or []),
                            tag_suffix_prefix="Z",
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
                    save_ckpt(ckpt_path, t0, total_cpu, gate, tmeta, queue, q_idx, recube_queue, in_flight, final=False)
                    last_log = time.time()

                fill_pool()
                break

    wall = round(time.time() - t0, 3)
    eff_par = round(total_cpu / wall, 2) if wall > 0 else 0.0
    save_ckpt(ckpt_path, t0, total_cpu, gate, tmeta, queue, q_idx, recube_queue, in_flight, final=True)

    print("\n=== RUN 010 FINAL SURGICAL CLOSER SUMMARY ===")
    for tid, tm in tmeta.items():
        if "status" not in tm:
            tm["status"] = "PARTIAL"
        eff_total = tm["jobs_queued"] - tm["jobs_recubed"]
        print(
            f"  {tid:15s}: {tm['status']:12s} | imp={tm['imported_unsat_count']:3d} + {tm['jobs_unsat']:4d}/{eff_total:4d} UNSAT+LRAT "
            f"(rec={tm['jobs_recubed']:2d}, to={tm['jobs_hard_timeout']:2d}) | "
            f"CPU={tm['total_cpu_sec']:7.1f}s | conf={tm['total_conflicts']:,}"
        )
    print(f"Queue Wall={wall}s | Total CPU={total_cpu:.1f}s | Effective Parallelism={eff_par:.2f}/16 | Total Script Wall={time.time()-t_start:.1f}s")


if __name__ == "__main__":
    main()
