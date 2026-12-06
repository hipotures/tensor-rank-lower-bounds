"""
Phase 2: Mandatory Zero-Trust Calibration Gate for F_2 and F_3 SAT/LRAT Encoders.

Tests:
1. <2,2,2> (gg2) over F_2: r=7 SAT (verified) and r=6 UNSAT (lrat-check VERIFIED, both single-shot & orbit-CC).
2. C_mult (2x2x2 complex mult) over F_3: r=3 SAT (verified) and r=2 UNSAT (lrat-check VERIFIED).
3. kt3 over F_3 (r=6 SAT, r=5 UNSAT) and ss2 over F_3 (r=5 SAT, r=4 UNSAT).
4. Randomized encoder soundness check: test F_3 encoder on 3 known small structured tensors with signs.
"""

from __future__ import annotations

import json
import sys
import time
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / "code"))

from structured_tensors import build_complex_mult_tensor, build_structured_tensor
from sat_tensor_rank import (
    F3_GATES,
    solve_tensor_rank_certified,
    verify_decomposition,
)


def main() -> None:
    t0 = time.time()
    run_dir = REPO_ROOT / "runs/2026-12-06-sat-lrat-engine-and-issac-n2-n3"
    work_base = REPO_ROOT / "work/tmp/run006_calib"
    proofs_dir = run_dir / "results/proofs"
    proofs_dir.mkdir(parents=True, exist_ok=True)

    print("F_3 truth-table gate clause counts:", {k: len(v) for k, v in F3_GATES.items()})
    results = {}

    # 1. <2,2,2> over F_2: r=7 SAT, r=6 UNSAT (orbit-CC AND single-shot)
    T_gg2 = build_structured_tensor("gg", 2)
    print("\n--- Test 1a: <2,2,2> over F_2, r=7 (expect SAT) ---")
    r7 = solve_tensor_rank_certified(
        T_gg2, "gg", 2, q=2, rank=7, work_dir=work_base / "gg2_f2_r7",
        assume_minimal=True, single_timeout_sec=30.0, use_orbits=False
    )
    assert r7["status"] == "SAT" and r7["verified_witness"], f"gg2 F_2 r=7 failed: {r7}"
    assert verify_decomposition(T_gg2, r7["factors_orig"], 2)
    r7_summary = {k: v for k, v in r7.items() if k != "factors_orig"}
    print("PASS:", r7_summary)
    results["gg2_f2_r7"] = r7_summary

    print("\n--- Test 1b: <2,2,2> over F_2, r=6 (expect UNSAT + lrat-check VERIFIED, orbit-CC) ---")
    r6_cc = solve_tensor_rank_certified(
        T_gg2, "gg", 2, q=2, rank=6, work_dir=work_base / "gg2_f2_r6_cc",
        assume_minimal=True, force_orbits=True, branch_timeout_sec=120.0, max_workers=16
    )
    assert r6_cc["status"] == "UNSAT" and r6_cc.get("lrat_verified"), f"gg2 F_2 r=6 orbit-CC failed: {r6_cc}"
    print("PASS (orbit-CC):", r6_cc)
    results["gg2_f2_r6_orbit_cc"] = r6_cc

    print("\n--- Test 1c: <2,2,2> over F_2, r=6 (expect UNSAT + lrat-check VERIFIED, single-shot) ---")
    r6_s = solve_tensor_rank_certified(
        T_gg2, "gg", 2, q=2, rank=6, work_dir=work_base / "gg2_f2_r6_single",
        proof_archive_path=proofs_dir / "calib_gg2_f2_r6.lrat.gz",
        assume_minimal=True, single_timeout_sec=120.0, use_orbits=False
    )
    assert r6_s["status"] == "UNSAT" and r6_s.get("lrat_verified"), f"gg2 F_2 r=6 single failed: {r6_s}"
    print("PASS (single-shot):", r6_s)
    results["gg2_f2_r6_single"] = r6_s

    # 2. Complex multiplication C_mult (2x2x2, -1 entry) over F_3: r=3 SAT, r=2 UNSAT
    T_cm = build_complex_mult_tensor()
    print("\n--- Test 2a: C_mult over F_3, r=3 (expect SAT) ---")
    cm3 = solve_tensor_rank_certified(
        T_cm, "C_mult", 2, q=3, rank=3, work_dir=work_base / "cm_f3_r3",
        assume_minimal=True, single_timeout_sec=30.0, use_orbits=False
    )
    assert cm3["status"] == "SAT" and cm3["verified_witness"], f"C_mult F_3 r=3 failed: {cm3}"
    cm3_s = {k: v for k, v in cm3.items() if k != "factors_orig"}
    print("PASS:", cm3_s)
    results["C_mult_f3_r3"] = cm3_s

    print("\n--- Test 2b: C_mult over F_3, r=2 (expect UNSAT + lrat-check VERIFIED) ---")
    cm2 = solve_tensor_rank_certified(
        T_cm, "C_mult", 2, q=3, rank=2, work_dir=work_base / "cm_f3_r2",
        proof_archive_path=proofs_dir / "calib_C_mult_f3_r2.lrat.gz",
        assume_minimal=True, single_timeout_sec=30.0, use_orbits=False
    )
    assert cm2["status"] == "UNSAT" and cm2.get("lrat_verified"), f"C_mult F_3 r=2 failed: {cm2}"
    print("PASS:", cm2)
    results["C_mult_f3_r2"] = cm2

    # 3. kt3 (3x3 skew packed upper) over F_3: r=6 SAT, r=5 UNSAT
    T_kt3 = build_structured_tensor("kt", 3)
    print("\n--- Test 3a: kt3 over F_3, r=6 (expect SAT) ---")
    kt3_6 = solve_tensor_rank_certified(
        T_kt3, "kt", 3, q=3, rank=6, work_dir=work_base / "kt3_f3_r6",
        assume_minimal=True, single_timeout_sec=30.0, use_orbits=False
    )
    assert kt3_6["status"] == "SAT" and kt3_6["verified_witness"], f"kt3 F_3 r=6 failed: {kt3_6}"
    kt3_6_s = {k: v for k, v in kt3_6.items() if k != "factors_orig"}
    print("PASS:", kt3_6_s)
    results["kt3_f3_r6"] = kt3_6_s

    print("\n--- Test 3b: kt3 over F_3, r=5 (expect UNSAT + lrat-check VERIFIED) ---")
    kt3_5 = solve_tensor_rank_certified(
        T_kt3, "kt", 3, q=3, rank=5, work_dir=work_base / "kt3_f3_r5",
        proof_archive_path=proofs_dir / "calib_kt3_f3_r5.lrat.gz",
        assume_minimal=True, single_timeout_sec=30.0, use_orbits=False
    )
    assert kt3_5["status"] == "UNSAT" and kt3_5.get("lrat_verified"), f"kt3 F_3 r=5 failed: {kt3_5}"
    print("PASS:", kt3_5)
    results["kt3_f3_r5"] = kt3_5

    # 4. ss2 over F_3: r=5 SAT, r=4 UNSAT
    T_ss2 = build_structured_tensor("ss", 2)
    print("\n--- Test 4a: ss2 over F_3, r=5 (expect SAT) ---")
    ss2_5 = solve_tensor_rank_certified(
        T_ss2, "ss", 2, q=3, rank=5, work_dir=work_base / "ss2_f3_r5",
        assume_minimal=True, single_timeout_sec=30.0, use_orbits=False
    )
    assert ss2_5["status"] == "SAT" and ss2_5["verified_witness"], f"ss2 F_3 r=5 failed: {ss2_5}"
    ss2_5_s = {k: v for k, v in ss2_5.items() if k != "factors_orig"}
    print("PASS:", ss2_5_s)
    results["ss2_f3_r5"] = ss2_5_s

    print("\n--- Test 4b: ss2 over F_3, r=4 (expect UNSAT + lrat-check VERIFIED) ---")
    ss2_4 = solve_tensor_rank_certified(
        T_ss2, "ss", 2, q=3, rank=4, work_dir=work_base / "ss2_f3_r4",
        proof_archive_path=proofs_dir / "calib_ss2_f3_r4.lrat.gz",
        assume_minimal=True, single_timeout_sec=30.0, use_orbits=False
    )
    assert ss2_4["status"] == "UNSAT" and ss2_4.get("lrat_verified"), f"ss2 F_3 r=4 failed: {ss2_4}"
    print("PASS:", ss2_4)
    results["ss2_f3_r4"] = ss2_4

    out_path = run_dir / "results/calibration_gate.json"
    with open(out_path, "w") as f:
        json.dump({"elapsed_sec": round(time.time() - t0, 3), "all_passed": True, "tests": results}, f, indent=2)
    print(f"\n=== ALL CALIBRATION GATE CHECKS PASSED in {time.time() - t0:.2f}s ===")


if __name__ == "__main__":
    main()
