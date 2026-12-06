"""
Run 009 — Phase 2: Main 16-Core Flat LPT Checkpoint Closer Campaign
(Zero-Trust LRAT + 2-Level Stabilizer Splitting + Deep Adaptive `march_cu` Cubing
 + Continuous Per-Leaf Persistent Checkpointing).

Imports exact Phase-1 verified UNSAT+LRAT orbits with ZERO recomputation
(st3_pp_f3_r7: 7/11 imported; wt3_pp_f3_r7: 7/11 imported; uw3_pp_f3_r8: 2/7 imported).

Priority Order (Single Flat 16-Core LPT Queue, Closest-to-Closure First):
  TIER 1 (MUST-CLOSE):
    1. ss3_f2_r10     (prio 120) — 6x6x9, |G_eff|=336, 37 br => raises ss3/sw3/ww3 over F_2/Z to 11!
    2. st3_pp_f3_r7   (prio 110) — 4x4x6, cost 2, |G|=144, 7 imp + 74 2-lvl => CLOSES st3 over Q at 10!
    3. wt3_pp_f3_r7   (prio 100) — 4x4x6, cost 2, |G|=144, 7 imp + 74 2-lvl => R_Q(wt3) >= 10!
    4. sk3_f3_r9      (prio  90) — 6x3x8, |G|=5616, 10 2-lvl => R_Q(sk3) >= 10!
  TIER 2 (BONUS CLOSERS):
    5. us3_pp_f3_r8   (prio  75) — 4x5x6, cost 4, |G|=20736, 14 2-lvl => R_Q(us3) >= 13!
    6. uw3_pp_f3_r8   (prio  65) — 4x5x6, cost 4, |G|=128, 2 imp + 157 2-lvl => R_Q(uw3) >= 13!
    7. kt4_d1_f2_r11  (prio  55) — 5x5x9, cost 1, |G|=256, 16 orbs => R_{F_2}(kt4) >= 13!
"""

from __future__ import annotations

import json
import sys
import time
from concurrent.futures import ProcessPoolExecutor, as_completed
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Tuple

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
WORK_DIR = REPO_ROOT / "work/scratch/run009_phase2"
WORK_DIR.mkdir(parents=True, exist_ok=True)

STAGE_WALL_GUARD_SEC = 2040.0   # 34 minutes max (keeps Run 009 well under 45-min cap)
MAX_REC_LEVEL = 3               # Allow L0 -> L1 -> L2 -> L3 adaptive cubing
MAX_HARD_TO_PER_TARGET = 12     # Starvation guard after 12 L3 hard timeouts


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

    ok, cubes = generate_march_cubes(cnf_path, cubes_path, depth=cube_depth, timeout_sec=12.0)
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
        "timeout_sec": max(40.0, timeout_sec),
        "priority": priority + 3,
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
    soft_cpu_cap: float,
    assume_minimal: bool = True,
    imported_a_orbit_ids: Optional[Sequence[int]] = None,
    imported_records: Optional[Dict[str, dict]] = None,
) -> None:
    imp_set = set(imported_a_orbit_ids or [])
    imp_records = imported_records or {}
    imp_cpu = 0.0
    imp_conf = 0
    imp_verified_tags: List[str] = []

    tmeta[tid] = {
        "q": q,
        "core_rank": rank,
        "peel_cost": peel_cost,
        "implied_full_lb_if_unsat": peel_cost + rank + 1,
        "core_dims": list(Tc.dims),
        "mode_perm": list(mp),
        "assume_minimal": assume_minimal,
        "aut_meta": aut_meta,
        "n_base_branches": len(specs),
        "imported_a_orbit_ids": sorted(imp_set),
        "imported_unsat_count": 0,
        "imported_cpu_sec": 0.0,
        "imported_conflicts": 0,
        "jobs_queued": 0,
        "jobs_done": 0,
        "jobs_unsat": 0,
        "jobs_recubed": 0,
        "jobs_hard_timeout": 0,
        "sat_found": False,
        "paused_by_guard": False,
        "soft_cpu_cap": soft_cpu_cap,
        "total_conflicts": 0,
        "total_cpu_sec": 0.0,
        "verified_leaf_tags": [],
        "hard_timeout_specs": [],
    }

    for i, sp in enumerate(specs):
        a_idx = sp.get("a_orbit_idx")
        b_idx = sp.get("b_orbit_idx")
        if a_idx in imp_set and b_idx is None:
            rec = imp_records.get(str(a_idx))
            assert rec is not None and rec.get("status") == "UNSAT" and rec.get("lrat_verified") is True, (
                f"Zero-trust import verification FAILED for {tid} a_orbit_idx={a_idx}!"
            )
            imp_cpu += float(rec.get("cpu_sec", 0.0))
            imp_conf += int(rec.get("conflicts", 0))
            imp_verified_tags.append(f"IMPORTED:{rec['branch_tag']}")
            continue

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

    tmeta[tid]["imported_unsat_count"] = len(imp_verified_tags)
    tmeta[tid]["imported_cpu_sec"] = round(imp_cpu, 3)
    tmeta[tid]["imported_conflicts"] = imp_conf
    tmeta[tid]["verified_leaf_tags"].extend(imp_verified_tags)


def load_phase1_checkpoints() -> Dict[str, dict]:
    p1_path = RES_DIR / "phase1_screening_and_seed.json"
    assert p1_path.exists(), f"Missing Phase 1 checkpoint: {p1_path}"
    return json.loads(p1_path.read_text())["targets"]


def build_initial_jobs() -> Tuple[List[Dict[str, object]], Dict[str, Dict[str, object]]]:
    p1 = load_phase1_checkpoints()
    all_jobs: List[Dict[str, object]] = []
    tmeta: Dict[str, Dict[str, object]] = {}

    # 1. TIER 1 (prio 120): ss3_f2_r10 (6x6x9, GL_3(F_2) ltimes Z_2 |G_eff|=336, 37 2-lvl branches)
    #    Deep initial cubing (d=5 on b0..b5, d=4 on b6..b9, raw on b10..b36) eliminates Run 008's wasted timeouts!
    T_ss = build_structured_tensor("ss", 3)
    Tc_ss2, lifts_ss2 = concise_reduction(T_ss, 2)
    mp_ss2 = _canonical_mode_perm(Tc_ss2.dims)
    specs_ss2, meta_ss2 = build_orbit_branch_specs(
        "ss", 3, 2, Tc_ss2, lifts_ss2, mp_ss2,
        split_B_orbit_indices=[0, 1, 2, 3], max_b_orbits_per_a=128, max_group_elements=8192, use_mode_swap=True
    )
    register_target(
        all_jobs, tmeta, "ss3_f2_r10", Tc_ss2, 2, 10, 0, mp_ss2, specs_ss2, meta_ss2,
        cube_depth_fn=lambda i, sp: 5 if i < 6 else (4 if i < 10 else 0),
        timeout_sec=45.0, priority=120, soft_cpu_cap=11000.0, assume_minimal=True,
    )

    # 2. TIER 1 (prio 110): st3_pp_f3_r7 (4x4x6, cost=2, |G|=144)
    #    Import verified Phase-1 orbits [4..10]; 2-level stabilizer split ONLY on hard orbits [0,1,2,3] (74 branches)!
    p1_st = p1["st3_pp_f3_r7"]
    imp_st = list(p1_st["verified_branch_ids"])
    hard_st = list(p1_st["timeout_branch_ids"])
    ch_st = apply_verified_lossy_chain(build_structured_tensor("st", 3), 3, [(1, 5), (0, 0)], True)
    Tc_st = ch_st["Tc_core"]
    mp_st = _canonical_mode_perm(Tc_st.dims)
    gens_st = discover_small_tensor_auts(permute_tensor(Tc_st, mp_st), 3)
    specs_st, meta_st = build_orbit_branch_specs_from_gens(
        Tc_st, 3, mp_st, gens_st,
        split_B_orbit_indices=hard_st, max_b_orbits_per_a=64, max_group_elements=4096, use_mode_swap=True,
    )
    assert meta_st["a_orbit_sizes"] == p1_st["aut_meta"]["a_orbit_sizes"], "st3_pp_f3 orbit mismatch!"
    register_target(
        all_jobs, tmeta, "st3_pp_f3_r7", Tc_st, 3, 7, ch_st["total_cost"], mp_st, specs_st, meta_st,
        cube_depth_fn=lambda i, sp: 0,
        timeout_sec=30.0, priority=110, soft_cpu_cap=10000.0, assume_minimal=False,
        imported_a_orbit_ids=imp_st, imported_records=p1_st["branch_records"],
    )

    # 3. TIER 1 (prio 100): wt3_pp_f3_r7 (4x4x6, cost=2, |G|=144)
    #    Import verified Phase-1 orbits [4..10]; 2-level stabilizer split ONLY on hard orbits [0,1,2,3] (74 branches)!
    p1_wt = p1["wt3_pp_f3_r7"]
    imp_wt = list(p1_wt["verified_branch_ids"])
    hard_wt = list(p1_wt["timeout_branch_ids"])
    ch_wt = apply_verified_lossy_chain(build_structured_tensor("wt", 3), 3, [(1, 5), (0, 0)], True)
    Tc_wt = ch_wt["Tc_core"]
    mp_wt = _canonical_mode_perm(Tc_wt.dims)
    gens_wt = discover_small_tensor_auts(permute_tensor(Tc_wt, mp_wt), 3)
    specs_wt, meta_wt = build_orbit_branch_specs_from_gens(
        Tc_wt, 3, mp_wt, gens_wt,
        split_B_orbit_indices=hard_wt, max_b_orbits_per_a=64, max_group_elements=4096, use_mode_swap=True,
    )
    assert meta_wt["a_orbit_sizes"] == p1_wt["aut_meta"]["a_orbit_sizes"], "wt3_pp_f3 orbit mismatch!"
    register_target(
        all_jobs, tmeta, "wt3_pp_f3_r7", Tc_wt, 3, 7, ch_wt["total_cost"], mp_wt, specs_wt, meta_wt,
        cube_depth_fn=lambda i, sp: 0,
        timeout_sec=30.0, priority=100, soft_cpu_cap=10000.0, assume_minimal=False,
        imported_a_orbit_ids=imp_wt, imported_records=p1_wt["branch_records"],
    )

    # 4. TIER 1 (prio 90): sk3_f3_r9 (6x3x8, PGL_3(F_3) |G|=5616 -> 10 2-level branches)
    #    Deep cubing on b0..b2 (d=5), d=3 on b3..b9!
    T_sk = build_structured_tensor("sk", 3)
    Tc_sk3, lifts_sk3 = concise_reduction(T_sk, 3)
    mp_sk3 = _canonical_mode_perm(Tc_sk3.dims)
    specs_sk3, meta_sk3 = build_orbit_branch_specs("sk", 3, 3, Tc_sk3, lifts_sk3, mp_sk3, split_B_orbit_indices=[0], max_group_elements=8192)
    register_target(
        all_jobs, tmeta, "sk3_f3_r9", Tc_sk3, 3, 9, 0, mp_sk3, specs_sk3, meta_sk3,
        cube_depth_fn=lambda i, sp: 5 if i < 3 else 3,
        timeout_sec=45.0, priority=90, soft_cpu_cap=9000.0, assume_minimal=True,
    )

    # 5. TIER 2 (prio 75): us3_pp_f3_r8 (4x5x6, cost=4, |G|=20,736, 14 2-level branches -> R_Q >= 13!)
    ch_us = apply_verified_lossy_chain(build_structured_tensor("us", 3), 3, [(0, 0)], True)
    Tc_us = ch_us["Tc_core"]
    mp_us = _canonical_mode_perm(Tc_us.dims)
    gens_us = build_us3_peeled_aut_generators(3, Tc_us, ch_us["lifts"], mp_us, is_depth2=True)
    specs_us, meta_us = build_orbit_branch_specs_from_gens(
        Tc_us, 3, mp_us, gens_us, split_B_orbit_indices=[0, 1], max_b_orbits_per_a=32, max_group_elements=25000
    )
    register_target(
        all_jobs, tmeta, "us3_pp_f3_r8", Tc_us, 3, 8, ch_us["total_cost"], mp_us, specs_us, meta_us,
        cube_depth_fn=lambda i, sp: 4,
        timeout_sec=45.0, priority=75, soft_cpu_cap=6000.0, assume_minimal=False,
    )

    # 6. TIER 2 (prio 65): uw3_pp_f3_r8 (4x5x6, cost=4, |G|=128, import [5,6] from Phase 1, 2-lvl on [0..4])
    p1_uw = p1["uw3_pp_f3_r8"]
    imp_uw = list(p1_uw["verified_branch_ids"])
    hard_uw = list(p1_uw["timeout_branch_ids"])
    ch_uw = apply_verified_lossy_chain(build_structured_tensor("uw", 3), 3, [(0, 0)], True)
    Tc_uw = ch_uw["Tc_core"]
    mp_uw = _canonical_mode_perm(Tc_uw.dims)
    gens_uw = discover_small_tensor_auts(permute_tensor(Tc_uw, mp_uw), 3)
    specs_uw, meta_uw = build_orbit_branch_specs_from_gens(
        Tc_uw, 3, mp_uw, gens_uw,
        split_B_orbit_indices=hard_uw, max_b_orbits_per_a=64, max_group_elements=4096, use_mode_swap=True,
    )
    register_target(
        all_jobs, tmeta, "uw3_pp_f3_r8", Tc_uw, 3, 8, ch_uw["total_cost"], mp_uw, specs_uw, meta_uw,
        cube_depth_fn=lambda i, sp: 0,
        timeout_sec=35.0, priority=65, soft_cpu_cap=6000.0, assume_minimal=False,
        imported_a_orbit_ids=imp_uw, imported_records=p1_uw["branch_records"],
    )

    # 7. TIER 2 (prio 55): kt4_d1_f2_r11 (5x5x9, cost=1, |G|=256, 16 orbs -> R_{F_2}(kt4) >= 13!)
    ch_kt = apply_verified_lossy_chain(build_structured_tensor("kt", 4), 2, [(0, 0)], True)
    Tc_kt = ch_kt["Tc_core"]
    mp_kt = _canonical_mode_perm(Tc_kt.dims)
    gens_kt = discover_small_tensor_auts(permute_tensor(Tc_kt, mp_kt), 2)
    specs_kt, meta_kt = build_orbit_branch_specs_from_gens(
        Tc_kt, 2, mp_kt, gens_kt, max_group_elements=4096, use_mode_swap=True,
    )
    register_target(
        all_jobs, tmeta, "kt4_d1_f2_r11", Tc_kt, 2, 11, ch_kt["total_cost"], mp_kt, specs_kt, meta_kt,
        cube_depth_fn=lambda i, sp: 4 if i < 4 else 0,
        timeout_sec=45.0, priority=55, soft_cpu_cap=5000.0, assume_minimal=True,
    )

    return all_jobs, tmeta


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


def save_checkpoint(
    path: Path,
    t0: float,
    total_cpu: float,
    tmeta: Dict[str, Dict[str, object]],
    queue: List[Dict[str, object]],
    q_idx: int,
    recube_queue: List[Dict[str, object]],
    in_flight: Dict[object, Dict[str, object]],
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
            d["status"] = "PAUSED_GUARD" if d["paused_by_guard"] else "PARTIAL"
        d["n_pending_unverified"] = len(pending_by_tid[tid]) + len(d["hard_timeout_specs"])
        # Save exact pending specs for any non-closed target so future runs can resume with 0 recomputation!
        if d.get("status") not in ("UNSAT_LRAT", "SAT"):
            d["pending_specs"] = pending_by_tid[tid]
        snap_targets[tid] = d

    payload = {
        "wall_sec": wall,
        "total_cpu_sec": round(total_cpu, 3),
        "effective_parallelism": eff_par,
        "final": final,
        "targets": snap_targets,
    }
    tmp = path.with_suffix(".json.tmp")
    tmp.write_text(json.dumps(payload, indent=2))
    tmp.replace(path)


def main() -> None:
    t0 = time.time()
    print("Run 009 Phase 2: Building & cubing 7 prioritized targets (Tier 1 closers + Tier 2 bonus)...")
    queue, tmeta = build_initial_jobs()
    queue.sort(key=lambda x: (-x["priority"], x["target_id"], x["branch_tag"]))
    print(f"Prepared {len(queue)} cubed/leaf/refutation jobs across {len(tmeta)} targets in {time.time()-t0:.2f}s:")
    for tid, tm in tmeta.items():
        print(
            f"  {tid:15s}: base={tm['n_base_branches']:3d} | imp={tm['imported_unsat_count']:2d} | "
            f"queued={tm['jobs_queued']:3d} | |G_eff|={tm['aut_meta']['effective_group_order']}"
        )

    ckpt_path = RES_DIR / "phase2_checkpoint.json"
    total_cpu = 0.0
    sat_targets = set()
    paused_targets = set()
    in_flight: Dict[object, Dict[str, object]] = {}
    q_idx = 0
    recube_queue: List[Dict[str, object]] = []

    with ProcessPoolExecutor(max_workers=16) as ex:
        def check_guard(tid: str) -> None:
            tm = tmeta[tid]
            if tid in paused_targets or tid in sat_targets or tm.get("status") == "UNSAT_LRAT":
                return
            eff_tot = max(1, tm["jobs_queued"] - tm["jobs_recubed"])
            frac = tm["jobs_unsat"] / eff_tot
            if tm["jobs_hard_timeout"] >= MAX_HARD_TO_PER_TARGET:
                tm["paused_by_guard"] = True
                paused_targets.add(tid)
                print(
                    f"  [GUARD PAUSE] {tid}: hit {tm['jobs_hard_timeout']} L{MAX_REC_LEVEL} hard timeouts "
                    f"({tm['jobs_unsat']}/{eff_tot} UNSAT, CPU={tm['total_cpu_sec']:.0f}s) -> yielding cores!"
                )
            elif tm["total_cpu_sec"] >= tm["soft_cpu_cap"] and not (frac >= 0.75 and tm["jobs_hard_timeout"] < 4):
                tm["paused_by_guard"] = True
                paused_targets.add(tid)
                print(
                    f"  [GUARD PAUSE] {tid}: hit soft CPU cap {tm['total_cpu_sec']:.0f}s "
                    f"({tm['jobs_unsat']}/{eff_tot} UNSAT, {frac*100:.0f}%) -> yielding cores!"
                )

        def next_job() -> Optional[Dict[str, object]]:
            nonlocal q_idx
            # Always pick highest priority across BOTH recube_queue and main queue!
            # (So Tier 1 recubes stay strictly ahead of Tier 2, and Tier 1 main jobs stay ahead of Tier 2 recubes.)
            best_rec_idx = -1
            best_rec_key = None
            for idx, j in enumerate(recube_queue):
                if j["target_id"] in sat_targets or j["target_id"] in paused_targets:
                    continue
                k = (-int(j["priority"]), -int(j.get("rec_level", 0)), j["branch_tag"])
                if best_rec_key is None or k < best_rec_key:
                    best_rec_key = k
                    best_rec_idx = idx

            while q_idx < len(queue) and (queue[q_idx]["target_id"] in sat_targets or queue[q_idx]["target_id"] in paused_targets):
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
                            "target_id": tid,
                            "q": tm["q"],
                            "rank": tm["core_rank"],
                            "dims": tm["core_dims"],
                            "factors_c": res["factors_c"],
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
                        and tid not in paused_targets
                    ):
                        tm["jobs_recubed"] += 1
                        children = cube_branch_to_tasks(
                            base_task=task,
                            cube_depth=4 if rec_lvl == 0 else 3,
                            rec_level=rec_lvl + 1,
                            timeout_sec=50.0 if rec_lvl < 2 else 65.0,
                            priority=int(task["priority"]) + 2,
                            parent_lits=list(task.get("cube_lits") or []),
                        )
                        tm["jobs_queued"] += len(children)
                        recube_queue.extend(children)
                    else:
                        tm["jobs_hard_timeout"] += 1
                        tm["hard_timeout_specs"].append(compact_pending_spec(task))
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
                    save_checkpoint(ckpt_path, t0, total_cpu, tmeta, queue, q_idx, recube_queue, in_flight, final=False)
                    last_log = time.time()

                fill_pool()
                break

    wall = round(time.time() - t0, 3)
    eff_par = round(total_cpu / wall, 2) if wall > 0 else 0.0
    save_checkpoint(ckpt_path, t0, total_cpu, tmeta, queue, q_idx, recube_queue, in_flight, final=True)

    print("\n=== RUN 009 PHASE 2 SUMMARY ===")
    for tid, tm in tmeta.items():
        if "status" not in tm:
            tm["status"] = "PAUSED_GUARD" if tm["paused_by_guard"] else "PARTIAL"
        eff_total = tm["jobs_queued"] - tm["jobs_recubed"]
        print(
            f"  {tid:15s}: {tm['status']:12s} | imp={tm['imported_unsat_count']:2d} + {tm['jobs_unsat']:4d}/{eff_total:4d} UNSAT+LRAT "
            f"(rec={tm['jobs_recubed']:2d}, to={tm['jobs_hard_timeout']:2d}) | "
            f"CPU={tm['total_cpu_sec']:7.1f}s | conf={tm['total_conflicts']:,}"
        )
    print(f"Wall={wall}s | Total CPU={total_cpu:.1f}s | Effective Parallelism={eff_par:.2f}/16")

    out_path = RES_DIR / "phase2_main_results.json"
    # Compact summary JSON (without huge verified_leaf_tags list) + full checkpoint stays in phase2_checkpoint.json
    summary_targets = {}
    for tid, tm in tmeta.items():
        d = {k: v for k, v in tm.items() if k != "verified_leaf_tags"}
        d["n_verified_leaf_tags"] = len(tm["verified_leaf_tags"])
        summary_targets[tid] = d
    out_path.write_text(json.dumps({
        "wall_sec": wall,
        "total_cpu_sec": round(total_cpu, 3),
        "effective_parallelism": eff_par,
        "targets": summary_targets,
    }, indent=2))
    print(f"Saved -> {out_path} and full per-leaf checkpoint -> {ckpt_path}")


if __name__ == "__main__":
    main()
