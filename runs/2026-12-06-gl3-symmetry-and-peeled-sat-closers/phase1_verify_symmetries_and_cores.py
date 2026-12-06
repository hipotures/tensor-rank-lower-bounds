"""
Run 008 — Phase 1: Zero-Trust Verification of Full GL_3 / Parabolic / Automatic
Symmetry Groups & Sound Lossy-Peel SAT Cores (n = 3, 4).
"""

from __future__ import annotations

import json
import sys
import time
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / "code"))

from peeling import apply_verified_lossy_chain
from sat_tensor_rank import (
    _canonical_mode_perm,
    build_orbit_branch_specs,
    build_orbit_branch_specs_from_gens,
    build_us3_peeled_aut_generators,
    discover_small_tensor_auts,
    solve_single_branch_task,
)
from structured_tensors import (
    build_structured_tensor,
    compute_algebraic_lbs,
    concise_reduction,
    permute_tensor,
)

RUN_DIR = Path(__file__).resolve().parent
RES_DIR = RUN_DIR / "results"
RES_DIR.mkdir(parents=True, exist_ok=True)


def main() -> None:
    t0 = time.time()
    report = {"symmetries": {}, "peeled_cores": {}, "soundness_gate": {}}

    # ------------------------------------------------------------------
    # 1. Zero-trust soundness gate for mode-swap forbidden_B_vecs on ss2 (F_2)
    #    Known from Run 006: R_{F_2}(ss2) = 6 (r=5 UNSAT, r=6 SAT).
    # ------------------------------------------------------------------
    T_ss2 = build_structured_tensor("ss", 2)
    Tc_ss2, lifts_ss2 = concise_reduction(T_ss2, 2)
    mp_ss2 = _canonical_mode_perm(Tc_ss2.dims)
    specs_ss2, meta_ss2 = build_orbit_branch_specs(
        "ss", 2, 2, Tc_ss2, lifts_ss2, mp_ss2, use_mode_swap=True
    )
    assert meta_ss2["mode_swap_active"], "ss2 F_2 mode_swap should be active!"
    gate_work = REPO_ROOT / "work/scratch/run008_gate"
    r5_all_unsat = True
    for i, sp in enumerate(specs_ss2):
        res = solve_single_branch_task({
            "target_id": "gate_ss2_r5",
            "branch_id": i,
            "branch_tag": f"ss2_r5_b{i}",
            "Tc_name": Tc_ss2.name,
            "Tc_dims": list(Tc_ss2.dims),
            "Tc_entries": dict(Tc_ss2.entries),
            "q": 2,
            "rank": 5,
            "mode_perm": list(mp_ss2),
            "work_dir": str(gate_work),
            "timeout_sec": 30.0,
            **sp,
        })
        assert res["status"] == "UNSAT" and res.get("lrat_verified"), f"ss2 r=5 failed: {res}"
    r6_sat = False
    for i, sp in enumerate(specs_ss2):
        res = solve_single_branch_task({
            "target_id": "gate_ss2_r6",
            "branch_id": i,
            "branch_tag": f"ss2_r6_b{i}",
            "Tc_name": Tc_ss2.name,
            "Tc_dims": list(Tc_ss2.dims),
            "Tc_entries": dict(Tc_ss2.entries),
            "q": 2,
            "rank": 6,
            "mode_perm": list(mp_ss2),
            "work_dir": str(gate_work),
            "timeout_sec": 30.0,
            **sp,
        })
        if res["status"] == "SAT":
            r6_sat = True
            break
    assert r6_sat, "ss2 r=6 with mode-swap MUST be SAT!"
    report["soundness_gate"]["ss2_f2_mode_swap"] = {
        "meta": meta_ss2,
        "r5_unsat_lrat": r5_all_unsat,
        "r6_sat_verified": r6_sat,
    }
    print(f"[GATE PASS] ss2 F_2 mode-swap (|G_eff|={meta_ss2['effective_group_order']}): r=5 UNSAT+LRAT, r=6 SAT")

    # ------------------------------------------------------------------
    # 2. Verify full algebraic symmetry groups on sk3 and ss3 (F_2, F_3)
    # ------------------------------------------------------------------
    for op, q, use_swap, split_b in [
        ("sk", 2, False, [0]),
        ("sk", 3, False, [0]),
        ("ss", 2, True, [0, 1, 2, 3]),
        ("ss", 3, True, []),
    ]:
        T = build_structured_tensor(op, 3)
        Tc, lifts = concise_reduction(T, q)
        mp = _canonical_mode_perm(Tc.dims)
        specs, meta = build_orbit_branch_specs(
            op, 3, q, Tc, lifts, mp,
            split_B_orbit_indices=split_b,
            max_b_orbits_per_a=128,
            max_group_elements=8192,
            use_mode_swap=use_swap,
        )
        key = f"{op}3_f{q}"
        report["symmetries"][key] = {
            "concise_dims": list(Tc.dims),
            "mode_perm": list(mp),
            "meta": meta,
        }
        print(
            f"[SYM] {key}: dims={Tc.dims} mp={mp} | gens={meta['n_aut_gens']} "
            f"|G|={meta['group_closure_size']} |G_eff|={meta['effective_group_order']} "
            f"swap={meta['mode_swap_active']} orbs_A={meta['n_a_orbits']} {meta['a_orbit_sizes']} "
            f"branches={meta['n_total_branches']}"
        )

    # ------------------------------------------------------------------
    # 3. Verify lossless + lossy peeled cores & their verified Aut(T) groups
    # ------------------------------------------------------------------
    core_specs = [
        ("us3_p", "us", 3, 2, [], "us3_p"),
        ("us3_p", "us", 3, 3, [], "us3_p"),
        ("us3_pp", "us", 3, 2, [(0, 0)], "us3_pp"),
        ("us3_pp", "us", 3, 3, [(0, 0)], "us3_pp"),
        ("st3_p", "st", 3, 2, [(1, 5)], "auto"),
        ("st3_p", "st", 3, 3, [(1, 5)], "auto"),
        ("st3_pp", "st", 3, 2, [(1, 5), (0, 0)], "auto"),
        ("st3_pp", "st", 3, 3, [(1, 5), (0, 0)], "auto"),
        ("wt3_p", "wt", 3, 3, [(1, 5)], "auto"),
        ("wt3_pp", "wt", 3, 3, [(1, 5), (0, 0)], "auto"),
        ("kt4_d1", "kt", 4, 2, [(0, 0)], "auto"),
        ("kt4_d2", "kt", 4, 2, [(0, 0), (0, 2)], "auto"),
        ("kt4_d3", "kt", 4, 2, [(0, 0), (0, 2), (0, 4)], "auto"),
        ("kt4_d1", "kt", 4, 3, [(0, 0)], "auto"),
        ("kt4_d2", "kt", 4, 3, [(0, 0), (0, 3)], "auto"),
        ("kt4_d3", "kt", 4, 3, [(0, 0), (0, 3), (0, 4)], "auto"),
    ]

    for cname, op, n, q, steps, sym_mode in core_specs:
        T = build_structured_tensor(op, n)
        res = apply_verified_lossy_chain(T, q, steps, initial_lossless=True)
        Tc = res["Tc_core"]
        lifts = res["lifts"]
        cost = res["total_cost"]
        mp = _canonical_mode_perm(Tc.dims)
        Tp = permute_tensor(Tc, mp)

        if sym_mode == "us3_p":
            gens = build_us3_peeled_aut_generators(q, Tc, lifts, mp, is_depth2=False)
            max_g = 8192
        elif sym_mode == "us3_pp":
            gens = build_us3_peeled_aut_generators(q, Tc, lifts, mp, is_depth2=True)
            max_g = 25000
        else:
            gens = discover_small_tensor_auts(Tp, q)
            max_g = 4096

        # Test 2-level split on orbit 0 if small enough
        split_b = [0] if (sym_mode in ("us3_p", "us3_pp") and q == 2) else []
        specs, meta = build_orbit_branch_specs_from_gens(
            Tc, q, mp, gens,
            split_B_orbit_indices=split_b,
            max_b_orbits_per_a=128,
            max_group_elements=max_g,
            use_mode_swap=True,
        )
        alg = compute_algebraic_lbs(Tc, q, n_rand_proj=15, seed=800 + q)
        key = f"{cname}_f{q}"
        report["peeled_cores"][key] = {
            "op": op,
            "n": n,
            "q": q,
            "lossy_steps": steps,
            "peel_cost": cost,
            "is_all_lossless": res["is_all_lossless"],
            "core_dims": list(Tc.dims),
            "core_nnz": len(Tc.entries),
            "mode_perm": list(mp),
            "core_alg_lb": alg["best_lb"],
            "core_alg_detail": alg["best_detail"],
            "total_alg_lb": cost + alg["best_lb"],
            "aut_meta": meta,
        }
        print(
            f"[CORE] {key:11s}: cost={cost:2d} dims={str(Tc.dims):10s} nnz={len(Tc.entries):2d} "
            f"alg={cost}+{alg['best_lb']}={cost+alg['best_lb']:2d} | gens={meta['n_aut_gens']:2d} "
            f"|G|={meta['group_closure_size']:5d} orbs_A={meta['n_a_orbits']:2d} branches={meta['n_total_branches']:2d}"
        )

    report["elapsed_sec"] = round(time.time() - t0, 3)
    out_path = RES_DIR / "phase1_symmetries_and_cores.json"
    out_path.write_text(json.dumps(report, indent=2))
    print(f"\nPhase 1 complete in {report['elapsed_sec']}s -> {out_path}")


if __name__ == "__main__":
    main()
