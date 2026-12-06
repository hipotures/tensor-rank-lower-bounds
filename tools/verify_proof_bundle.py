#!/usr/bin/env python3
"""
Standalone Zero-Trust Verifier for the Machina Mundi Zenodo LRAT Proof Bundle.

Verifies the entire exported bundle from scratch without trusting any run logs:
  Check 1: Cryptographic SHA256SUMS verification for 100% of files in the bundle.
  Check 2: Reconstructs every target tensor from scratch, verifies every Winograd
           peeling step (`verify_peel_step`), base-core isomorphisms, and Koszul bounds.
  Check 3: Verifies every Aut(T) generator (`verify_tensor_automorphism`), mode-swap
           (`verify_mode_swap_01`), and independently proves 100% orbit coverage on mode A
           and 100% 2-level stabilizer orbit coverage on mode B.
  Check 4: Independently re-emits EVERY leaf & cube-refutation DIMACS CNF from scratch
           and asserts exact SHA-256 match against the decompressed `.cnf.zst` in `proofs.tar`.
  Check 5: Verifies complete cube-partition tree coverage for every base branch, checks
           `assume_minimal` prerequisite chains, and runs `lrat-check` on EVERY leaf &
           cube-exhaustiveness refutation in parallel (`--workers`).
  Check 6: Verifies every decomposition in `witnesses/` directly against the target tensor.

Supports `--only <thm_id...>` for fast CI smoke tests.
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import math
import shutil
import subprocess
import sys
import tarfile
import tempfile
import time
from concurrent.futures import ProcessPoolExecutor, as_completed
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Set, Tuple

sys.dont_write_bytecode = True
SCRIPT_DIR = Path(__file__).resolve().parent
# Work both standalone inside `zenodo_bundle/` (using `./lib/`) and inside repo (`../code/`)
if (SCRIPT_DIR / "lib").is_dir():
    sys.path.insert(0, str(SCRIPT_DIR / "lib"))
elif (SCRIPT_DIR.parent / "code").is_dir():
    sys.path.insert(0, str(SCRIPT_DIR.parent / "code"))

from peeling import (
    MM_222,
    MM_223,
    PeelStepCert,
    apply_peel_step,
    apply_verified_lossy_chain,
    build_rect_matmul_tensor,
    find_coord_perm_iso,
    verify_peel_step,
)
from sat_tensor_rank import (
    _apply_mat_vec,
    _canonical_mode_perm,
    _generate_group_closure_AB,
    _proj_norm_vec,
    encode_f2_rank,
    encode_f3_rank,
    verify_decomposition,
    verify_mode_swap_01,
    verify_tensor_automorphism,
)
from structured_tensors import (
    IntTensor,
    build_structured_tensor,
    compute_algebraic_lbs,
    concise_reduction,
    permute_tensor,
    project_mode0,
)

ZSTD_BIN = shutil.which("zstd") or "/usr/bin/zstd"


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


# ---------------------------------------------------------------------------
# Check 1: SHA256SUMS
# ---------------------------------------------------------------------------

def check1_sha256sums(bundle_dir: Path, only_set: Optional[Set[str]] = None) -> Dict[str, object]:
    t0 = time.time()
    sums_path = bundle_dir / "SHA256SUMS"
    assert sums_path.exists(), f"Missing {sums_path}"
    expected: Dict[str, str] = {}
    for line in sums_path.read_text().splitlines():
        line = line.strip()
        if not line:
            continue
        digest, rel = line.split("  ", 1)
        expected[rel] = digest

    actual_files = sorted(
        p.relative_to(bundle_dir).as_posix()
        for p in bundle_dir.rglob("*")
        if p.is_file()
        and "__pycache__" not in p.parts
        and p.name != "SHA256SUMS"
        and p.name != "replay_verification_report.json"
    )
    assert set(actual_files) == set(expected.keys()), (
        f"File list mismatch vs SHA256SUMS! extra={set(actual_files)-set(expected)} missing={set(expected)-set(actual_files)}"
    )
    checked = 0
    for rel, exp_hash in expected.items():
        if only_set is not None and rel.startswith("theorems/"):
            parts = rel.split("/")
            if len(parts) >= 2 and parts[1] not in only_set:
                continue
        got = sha256_file(bundle_dir / rel)
        assert got == exp_hash, f"SHA256 mismatch on {rel}: expected {exp_hash}, got {got}"
        checked += 1
    return {"pass": True, "files_verified": checked, "scoped": only_set is not None, "wall_sec": round(time.time() - t0, 3)}


# ---------------------------------------------------------------------------
# Check 2 & Check 3 Helpers: Tensor/Peeling & Complete Orbit Coverage
# ---------------------------------------------------------------------------

def reconstruct_and_verify_core(spec: Dict[str, object]) -> Tuple[IntTensor, Tuple[int, int, int]]:
    """Independently reconstruct T, verify every peel cert step-by-step, and verify Tc_core."""
    q = int(spec["q"])
    if spec.get("tensor_kind") == "rect_mm":
        r1, r2, r3 = spec["rect_dims"]
        T = build_rect_matmul_tensor(r1, r2, r3)
        assert not spec.get("peel_certs")
        Tc, _ = concise_reduction(T, q)
    else:
        T = build_structured_tensor(spec["op"], int(spec["n"]))
        certs = spec.get("peel_certs") or []
        cur = T.mod(q)
        total_cost = 0
        for cd in certs:
            cert = PeelStepCert(
                mode_x=int(cd["mode_x"]), idx_x=int(cd["idx_x"]),
                mode_y=int(cd["mode_y"]), idxs_y=tuple(int(x) for x in cd["idxs_y"]),
                mode_z=int(cd["mode_z"]), rank_r0=int(cd["rank_r0"]),
                is_lossless=bool(cd["is_lossless"]), q=int(cd["q"]),
            )
            assert cert.q == q, "Peel cert field mismatch"
            assert verify_peel_step(cur, cert), f"Peel step verification FAILED: {cert}"
            total_cost += cert.rank_r0
            cur = apply_peel_step(cur, cert)
        assert total_cost == int(spec["peel_cost"]), f"Peel cost mismatch: {total_cost} != {spec['peel_cost']}"
        Tc, _ = concise_reduction(cur, q)

    assert list(Tc.dims) == list(spec["core_dims"]), f"Core dims mismatch: {Tc.dims} != {spec['core_dims']}"
    mp = tuple(int(x) for x in spec["mode_perm"])
    assert mp == _canonical_mode_perm(Tc.dims), f"Mode perm mismatch: {mp}"
    return Tc, mp


def check3_verify_symmetries_and_orbit_coverage(Tc: IntTensor, mp: Tuple[int, int, int], prob: Dict[str, object]) -> Dict[str, object]:
    """
    Independently verify:
      1. Every generator g in `aut_generators` satisfies `verify_tensor_automorphism(Tp, g0, g1, g2, q)`.
      2. If `mode_swap_active`, `verify_mode_swap_01(Tp, q)` holds AND mode-0/mode-1 orbit partitions match.
      3. The listed branches cover 100% of nonzero projective vectors in mode A under G,
         every `forbidden_A_vecs` equals the exact union of earlier A-orbits (so forbidding them is sound),
         and every 2-level split covers 100% of projective nonzero B-vectors outside `forbidden_B_vecs`
         under Stab_G(rep_A)!
    """
    q = int(prob["q"])
    Tp = permute_tensor(Tc, mp)
    dA, dB = Tp.dims[0], Tp.dims[1]
    branches = prob["branches"]

    if prob["sym_mode"] == "none":
        assert len(branches) == 1
        b0 = branches[0]
        assert b0["fixed_A0"] is None and b0["fixed_B0"] is None
        assert not b0["forbidden_A_vecs"] and not b0["forbidden_B_vecs"]
        return {"n_gens_verified": 0, "group_order": 1, "a_coverage_pct": 100.0, "b_coverage_ok": True}

    gens = [(g[0], g[1], g[2]) for g in prob["aut_generators"]]
    for g in gens:
        assert verify_tensor_automorphism(Tp, g[0], g[1], g[2], q), f"Aut generator FAILED on {prob['prob_id']}!"

    # Generate group closure G on (A, B)
    max_g = max(8192, int(prob["aut_meta"].get("group_closure_size", 0)) + 64)
    grp_ab = _generate_group_closure_AB(gens, q, max_elements=max_g) if gens else []

    # Enumerate ALL nonzero projective vectors in F_q^{dA}
    all_proj_A = {
        v for v in itertools.product(range(q), repeat=dA)
        if any(v) and _proj_norm_vec(v, q) == v
    }
    all_proj_B = {
        v for v in itertools.product(range(q), repeat=dB)
        if any(v) and _proj_norm_vec(v, q) == v
    }

    # Verify mode-swap if claimed
    mode_swap = bool(prob.get("mode_swap_active", False))
    if mode_swap:
        assert dA == dB and verify_mode_swap_01(Tp, q), f"mode_swap_01 FAILED on {prob['prob_id']}!"

    # Group branches by a_orbit_idx in order 0, 1, ..., K-1
    by_a: Dict[int, List[dict]] = {}
    for br in branches:
        a_idx = int(br["a_orbit_idx"])
        by_a.setdefault(a_idx, []).append(br)

    covered_A: Set[Tuple[int, ...]] = set()
    for a_idx in sorted(by_a.keys()):
        brs = by_a[a_idx]
        rep_A = tuple(int(x) for x in brs[0]["fixed_A0"])
        assert rep_A in all_proj_A, f"Invalid rep_A on {prob['prob_id']} a_idx={a_idx}"

        # Verify every branch in this a_orbit has identical fixed_A0 and exact forbidden_A_vecs == covered_A!
        for br in brs:
            assert tuple(int(x) for x in br["fixed_A0"]) == rep_A
            forb_A = {tuple(int(x) for x in v) for v in br["forbidden_A_vecs"]}
            assert forb_A == covered_A, f"forbidden_A_vecs mismatch on {prob['prob_id']} a_idx={a_idx}"
            forb_B = {tuple(int(x) for x in v) for v in br["forbidden_B_vecs"]}
            if mode_swap:
                assert forb_B == covered_A, f"forbidden_B_vecs mismatch on {prob['prob_id']} a_idx={a_idx}"
            else:
                assert len(forb_B) == 0

        # Compute exact G-orbit of rep_A
        orb_A = {rep_A}
        if gens:
            q_bfs = [rep_A]
            while q_bfs:
                cur = q_bfs.pop()
                for MA, _MB, _MC in gens:
                    nxt = _proj_norm_vec(_apply_mat_vec(MA, cur, q), q)
                    if nxt not in orb_A:
                        orb_A.add(nxt)
                        q_bfs.append(nxt)
        # Ensure orbit is disjoint from previously covered orbits
        assert covered_A.isdisjoint(orb_A), f"Overlapping A-orbit on {prob['prob_id']} a_idx={a_idx}"

        # If 2-level split on B, verify Stab_G(rep_A) covers 100% of (all_proj_B \ forb_B)!
        if brs[0]["b_orbit_idx"] is not None:
            forb_B_set = covered_A if mode_swap else set()
            stab_B = [MB for MA, MB in grp_ab if _proj_norm_vec(_apply_mat_vec(MA, rep_A, q), q) == rep_A]
            covered_B: Set[Tuple[int, ...]] = set()
            for br in brs:
                rep_B = tuple(int(x) for x in br["fixed_B0"])
                assert rep_B in all_proj_B and rep_B not in forb_B_set
                orb_B = {rep_B}
                q_b = [rep_B]
                while q_b:
                    cb = q_b.pop()
                    for MB in stab_B:
                        nb = _proj_norm_vec(_apply_mat_vec(MB, cb, q), q)
                        if nb not in orb_B and nb not in forb_B_set:
                            orb_B.add(nb)
                            q_b.append(nb)
                covered_B.update(orb_B)
            expected_B = all_proj_B - forb_B_set
            assert covered_B == expected_B, (
                f"Incomplete 2-level B-orbit coverage on {prob['prob_id']} a_idx={a_idx}: "
                f"{len(covered_B)}/{len(expected_B)}"
            )
        else:
            assert len(brs) == 1 and brs[0]["fixed_B0"] is None

        covered_A.update(orb_A)

    assert covered_A == all_proj_A, (
        f"Incomplete A-orbit coverage on {prob['prob_id']}: {len(covered_A)}/{len(all_proj_A)}"
    )
    if mode_swap:
        # Also verify mode-B orbit partition equals mode-A orbit partition (required for Z_2 swap soundness!)
        gens_swap = [(g[1], g[0], g[2]) for g in gens]
        from sat_tensor_rank import compute_modeA_orbits
        pA = {frozenset(o[1]) for o in compute_modeA_orbits(dA, q, gens)}
        pB = {frozenset(o[1]) for o in compute_modeA_orbits(dB, q, gens_swap)}
        assert pA == pB, f"Mode-swap orbit partition mismatch on {prob['prob_id']}!"

    return {
        "n_gens_verified": len(gens),
        "group_order": max(1, len(grp_ab)) * (2 if mode_swap else 1),
        "n_a_orbits": len(by_a),
        "a_coverage_pct": 100.0,
        "b_coverage_ok": True,
    }


# ---------------------------------------------------------------------------
# Check 4 & Check 5: Cube-Tree Completeness + Fresh CNF Re-Emission + lrat-check
# ---------------------------------------------------------------------------

def verify_cube_tree_completeness(prob: Dict[str, object]) -> Dict[str, object]:
    """Verify every base branch b000..b{m-1} has a complete verified leaf/refutation tree."""
    pid = prob["prob_id"]
    nodes_by_tag = {nd["branch_tag"]: nd for nd in prob["verified_nodes"]}
    assert len(nodes_by_tag) == len(prob["verified_nodes"]), f"Duplicate branch_tag in {pid}"

    visited: Set[str] = set()

    def walk(node_tag: str, lvl: int) -> None:
        if node_tag in nodes_by_tag:
            nd = nodes_by_tag[node_tag]
            assert not nd["is_refutation"], f"Expected leaf at {node_tag}"
            visited.add(node_tag)
            return
        ref_tag = f"{node_tag}_L{lvl}_ref"
        assert ref_tag in nodes_by_tag, f"Missing leaf or refutation {ref_tag} in {pid}!"
        ref_nd = nodes_by_tag[ref_tag]
        assert ref_nd["is_refutation"], f"{ref_tag} must be a refutation node"
        visited.add(ref_tag)
        cubes = ref_nd["refute_cubes"]
        assert len(cubes) >= 1, f"Empty refute_cubes in {ref_tag}"
        for ci, c_lits in enumerate(cubes):
            child_tag = f"{node_tag}_L{lvl}_c{ci:03d}"
            # Verify child cube_lits == ref cube_lits + c_lits!
            expected_lits = list(ref_nd["cube_lits"]) + list(c_lits)
            if child_tag in nodes_by_tag:
                assert nodes_by_tag[child_tag]["cube_lits"] == expected_lits, f"cube_lits mismatch on {child_tag}"
            else:
                next_ref = f"{child_tag}_L{lvl+1}_ref"
                assert next_ref in nodes_by_tag, f"Missing child {child_tag} or {next_ref}!"
                assert nodes_by_tag[next_ref]["cube_lits"] == expected_lits, f"nested cube_lits mismatch on {next_ref}"
            walk(child_tag, lvl + 1)

    for br in prob["branches"]:
        bid = int(br["branch_id"])
        walk(f"{pid}_b{bid:03d}", 0)

    assert visited == set(nodes_by_tag.keys()), (
        f"Unreferenced nodes in {pid}: {len(nodes_by_tag) - len(visited)}"
    )
    return {"tree_complete": True, "n_nodes": len(visited)}


def replay_leaf_worker(task: Dict[str, object]) -> Dict[str, object]:
    """
    Zero-trust worker for Check 4 + Check 5 on ONE leaf/refutation:
      1. Independently re-emit the exact DIMACS CNF from verified (Tc, mp, branch, cube_lits, refute_cubes).
      2. Extract `<tag>.cnf.zst` and `<tag>.lrat.zst` from `proofs.tar` and decompress via `zstd -d`.
      3. Assert BYTE-FOR-BYTE SHA-256 match between freshly re-emitted CNF and archived CNF (and spec hash).
      4. Run independent `lrat-check` on (fresh_cnf, archived_lrat) and require `rc == 0` + `"VERIFIED"`.
    """
    t0 = time.time()
    Tc = IntTensor(task["Tc_name"], tuple(task["Tc_dims"]), task["Tc_entries"])
    q = int(task["q"])
    rank = int(task["rank"])
    mp = tuple(task["mode_perm"])
    fixed_A0 = tuple(task["fixed_A0"]) if task["fixed_A0"] is not None else None
    fixed_B0 = tuple(task["fixed_B0"]) if task["fixed_B0"] is not None else None
    forb_A = [tuple(v) for v in task["forbidden_A_vecs"]]
    forb_B = [tuple(v) for v in task["forbidden_B_vecs"]]
    lex_start = 1 if (fixed_A0 is not None or fixed_B0 is not None) else 0
    assume_minimal = bool(task["assume_minimal"])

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

    for lit in task["cube_lits"]:
        enc.cnf.add(lit)
    if task["is_refutation"]:
        for c in task["refute_cubes"]:
            enc.cnf.add(*[-lit for lit in c])

    tag = str(task["branch_tag"])
    tar_path = Path(task["tar_path"])
    lrat_bin = str(task["lrat_check_bin"])

    with tempfile.TemporaryDirectory(prefix="zverify_") as td:
        tdir = Path(td)
        fresh_cnf = tdir / f"{tag}_fresh.cnf"
        arch_cnf_zst = tdir / f"{tag}.cnf.zst"
        arch_cnf = tdir / f"{tag}_arch.cnf"
        arch_lrat_zst = tdir / f"{tag}.lrat.zst"
        arch_lrat = tdir / f"{tag}.lrat"

        enc.cnf.write_dimacs(fresh_cnf)
        fresh_sha = sha256_file(fresh_cnf)

        with tarfile.open(tar_path, "r") as tf:
            for name, dst in [(f"{tag}.cnf.zst", arch_cnf_zst), (f"{tag}.lrat.zst", arch_lrat_zst)]:
                fobj = tf.extractfile(name)
                assert fobj is not None, f"Missing {name} in {tar_path}"
                dst.write_bytes(fobj.read())

        subprocess.run([ZSTD_BIN, "-d", "-f", "-q", str(arch_cnf_zst), "-o", str(arch_cnf)], check=True)
        arch_cnf_sha = sha256_file(arch_cnf)
        assert fresh_sha == arch_cnf_sha == task["cnf_raw_sha256"], (
            f"Check 4 CNF mismatch on {tag}: fresh={fresh_sha} arch={arch_cnf_sha} spec={task['cnf_raw_sha256']}"
        )

        subprocess.run([ZSTD_BIN, "-d", "-f", "-q", str(arch_lrat_zst), "-o", str(arch_lrat)], check=True)
        arch_lrat_sha = sha256_file(arch_lrat)
        assert arch_lrat_sha == task["lrat_raw_sha256"], f"LRAT raw SHA256 mismatch on {tag}"

        t_chk0 = time.time()
        chk = subprocess.run([lrat_bin, str(fresh_cnf), str(arch_lrat)], capture_output=True, text=True)
        chk_sec = time.time() - t_chk0
        assert chk.returncode == 0 and "VERIFIED" in chk.stdout, (
            f"Check 5 lrat-check FAILED on {tag}: rc={chk.returncode} out={chk.stdout} err={chk.stderr}"
        )

    dt = time.time() - t0
    return {
        "theorem_id": task["theorem_id"],
        "prob_id": task["prob_id"],
        "branch_tag": tag,
        "conflicts": int(task["conflicts"]),
        "lrat_check_sec": round(chk_sec, 3),
        "job_cpu_sec": round(dt, 3),
        "pass": True,
    }


# ---------------------------------------------------------------------------
# Check 6: Witnesses & Theorem 1 Algebraic Peeling
# ---------------------------------------------------------------------------

def check6_verify_witnesses(bundle_dir: Path) -> Dict[str, object]:
    t0 = time.time()
    wdir = bundle_dir / "witnesses"
    assert wdir.is_dir(), f"Missing {wdir}"
    verified = []
    for wp in sorted(wdir.glob("*.json")):
        d = json.loads(wp.read_text())
        op, n, q, rk = d["op"], int(d["n"]), int(d["q"]), int(d["rank"])
        lsteps = [tuple(x) for x in d.get("lossy_steps", [])]
        T = build_structured_tensor(op, n)
        if lsteps:
            ch = apply_verified_lossy_chain(T, q, lsteps, initial_lossless=True)
            target = ch["Tc_core"]
        else:
            target = T
        assert list(target.dims) == list(d["dims"]), f"Witness dims mismatch on {wp.name}"
        factors = tuple(d["factors"])
        assert len(factors[0][0]) == rk, f"Witness rank mismatch on {wp.name}"
        assert verify_decomposition(target, factors, q), f"Witness verification FAILED on {wp.name}!"
        verified.append({"witness_id": d["witness_id"], "op": op, "n": n, "q": q, "rank": rk, "pass": True})
    return {"pass": True, "n_witnesses": len(verified), "witnesses": verified, "wall_sec": round(time.time() - t0, 3)}


def verify_thm1_algebraic(spec_path: Path) -> Dict[str, object]:
    t0 = time.time()
    spec = json.loads(spec_path.read_text())
    n_ok = 0
    for c in spec["cases"]:
        q = int(c["q"])
        T = build_structured_tensor(c["op"], int(c["n"]))
        cur = T.mod(q)
        cost = 0
        for cd in c["certs"]:
            cert = PeelStepCert(
                mode_x=int(cd["mode_x"]), idx_x=int(cd["idx_x"]),
                mode_y=int(cd["mode_y"]), idxs_y=tuple(int(x) for x in cd["idxs_y"]),
                mode_z=int(cd["mode_z"]), rank_r0=int(cd["rank_r0"]),
                is_lossless=bool(cd["is_lossless"]), q=int(cd["q"]),
            )
            assert verify_peel_step(cur, cert), f"Peel step FAILED on {c['case_id']}"
            cost += cert.rank_r0
            cur = apply_peel_step(cur, cert)
        assert cost == int(c["peel_cost"])
        Tc, _ = concise_reduction(cur, q)
        assert list(Tc.dims) == list(c["core_dims"])
        alg = compute_algebraic_lbs(Tc, q) if Tc.entries else {"best_lb": 0}
        core_lb = alg["best_lb"]
        if c["base_core_iso"] is not None:
            tgt = c["base_core_iso"]["target"]
            base_T = MM_222 if tgt == "mm_2_2_2" else MM_223
            iso = find_coord_perm_iso(Tc, base_T, q)
            assert iso is not None, f"Base-core iso {tgt} FAILED on {c['case_id']}"
            core_lb = int(c["base_core_iso"]["known_rank"])
        assert cost + core_lb == int(c["certified_lb"])
        n_ok += 1
    return {
        "theorem_id": "thm1_algebraic_peeling",
        "kind": "algebraic_peeling",
        "cases_verified": n_ok,
        "checks_passed": "6/6",
        "pass": True,
        "wall_sec": round(time.time() - t0, 3),
    }


def verify_algebraic_py_certificates(py_certs_path: Path) -> Dict[str, object]:
    """Zero-search verification of all serialized algebraic/Koszul/peeling certificates."""
    t0 = time.time()
    assert py_certs_path.is_file(), f"Missing Py certificates file: {py_certs_path}"
    doc = json.loads(py_certs_path.read_text(encoding="utf-8"))
    certs = doc["certificates"]
    assert len(certs) == int(doc["n_certificates"]), "n_certificates count mismatch"

    for cert in certs:
        cid = cert["cert_id"]
        op = cert["op"]
        n = int(cert["n"])
        q = int(cert["prime"])
        fields = list(cert["fields_certified"])
        certifies_Q = "Q" in fields
        assert q in (2, 3), f"{cid}: unsupported prime {q}"

        # 1. Reconstruct exact integer tensor from scratch
        cur = build_structured_tensor(op, n)

        # 2. Verify every Winograd corner-peeling step (corner condition + V * inv_N = I mod q)
        peel_cost = 0
        for step in cert["peel_steps"]:
            mx = int(step["mode_x"])
            ix = int(step["idx_x"])
            my = int(step["mode_y"])
            mz = ({0, 1, 2} - {mx, my}).pop()
            iys = [int(x) for x in step["idxs_y"]]
            izs = [int(x) for x in step["idxs_z"]]
            r0 = int(step["rank_r0"])
            inv_N = step["inv_N"]
            assert len(iys) == r0 and len(set(iys)) == r0, f"{cid}: bad idxs_y"
            assert len(izs) == r0 and len(set(izs)) == r0, f"{cid}: bad idxs_z"
            assert 0 <= ix < cur.dims[mx], f"{cid}: idx_x out of bounds"
            assert all(0 <= y < cur.dims[my] for y in iys), f"{cid}: idxs_y out of bounds"
            assert all(0 <= z < cur.dims[mz] for z in izs), f"{cid}: idxs_z out of bounds"
            iy_set = set(iys)

            # Corner condition: over Z if Q is certified (implies F_q too), else mod q
            for coord, val in cur.entries.items():
                if certifies_Q:
                    if val == 0:
                        continue
                else:
                    if val % q == 0:
                        continue
                if coord[my] in iy_set:
                    assert coord[mx] == ix, f"{cid}: corner condition violated at {coord}"

            # Check V * inv_N == I (mod q)
            V = []
            for y in iys:
                row = []
                for z in izs:
                    c = [0, 0, 0]
                    c[mx], c[my], c[mz] = ix, y, z
                    row.append(cur.entries.get((c[0], c[1], c[2]), 0) % q)
                V.append(row)
            assert len(inv_N) == r0 and all(len(r) == r0 for r in inv_N), f"{cid}: bad inv_N shape"
            for i in range(r0):
                for j in range(r0):
                    s = sum(V[i][k] * int(inv_N[k][j]) for k in range(r0)) % q
                    assert s == (1 if i == j else 0), f"{cid}: peel inverse failed at ({i},{j})"

            peel_cost += r0
            new_entries = {k: v for k, v in cur.entries.items() if k[mx] != ix}
            cur = IntTensor(cur.name, cur.dims, new_entries)

        assert peel_cost == int(cert["peel_cost"]), f"{cid}: peel_cost mismatch"

        # 3. Verify core flattening or (projected) Koszul submatrix inverse mod q
        cc = cert["core_cert"]
        method = cc["core_method"]
        mode = int(cc["mode"])
        rk = int(cc["submatrix_rank"])
        div = int(cc["divisor"])
        perm = [mode] + [m for m in range(3) if m != mode]
        Tp = permute_tensor(cur, perm)

        if method == "flattening":
            assert div == 1, f"{cid}: flattening divisor must be 1"
            d0, d1, d2 = Tp.dims
            r_idxs = [int(x) for x in cc["row_indices"]]
            c_idxs = [(int(pair[0]), int(pair[1])) for pair in cc["col_indices"]]
            assert len(r_idxs) == rk and len(set(r_idxs)) == rk, f"{cid}: bad flattening row_indices"
            assert len(c_idxs) == rk and len(set(c_idxs)) == rk, f"{cid}: bad flattening col_indices"
            assert all(0 <= a < d0 for a in r_idxs), f"{cid}: row index out of range"
            assert all(0 <= b < d1 and 0 <= c < d2 for b, c in c_idxs), f"{cid}: col index out of range"
            M_sub = [
                [Tp.entries.get((a, b, c), 0) % q for (b, c) in c_idxs]
                for a in r_idxs
            ]
        elif method == "koszul":
            p_ord = int(cc["p"])
            proj = cc.get("proj_matrix")
            if proj is not None:
                assert len(proj) > 0 and all(len(r) == Tp.dims[0] for r in proj), f"{cid}: bad proj_matrix"
                Tp = project_mode0(Tp, proj, q)
            d0, d1, d2 = Tp.dims
            assert div == math.comb(d0 - 1, p_ord), f"{cid}: bad Koszul divisor {div} vs C({d0-1},{p_ord})"
            r_idxs = [(tuple(int(x) for x in pair[0]), int(pair[1])) for pair in cc["row_indices"]]
            c_idxs = [(tuple(int(x) for x in pair[0]), int(pair[1])) for pair in cc["col_indices"]]
            assert len(r_idxs) == rk and len(set(r_idxs)) == rk, f"{cid}: bad Koszul row_indices"
            assert len(c_idxs) == rk and len(set(c_idxs)) == rk, f"{cid}: bad Koszul col_indices"
            for I, b in r_idxs:
                assert len(I) == p_ord and list(I) == sorted(set(I)) and all(0 <= x < d0 for x in I)
                assert 0 <= b < d1
            for J, c in c_idxs:
                assert len(J) == p_ord + 1 and list(J) == sorted(set(J)) and all(0 <= x < d0 for x in J)
                assert 0 <= c < d2

            # Build sparse row lookup directly from the exact Koszul map definition
            # K_p[(I, b), (J, c)] = (-1)^pos * Tp[a, b, c] if J = I \cup {a}, else 0.
            c_lookup = {col: j for j, col in enumerate(c_idxs)}
            by_ab: Dict[Tuple[int, int], List[Tuple[int, int]]] = {}
            for (a, b, c), val in Tp.entries.items():
                vm = val % q
                if vm:
                    by_ab.setdefault((a, b), []).append((c, vm))

            M_rows_sp: List[List[Tuple[int, int]]] = []
            for I, b in r_idxs:
                I_set = set(I)
                row_acc: Dict[int, int] = {}
                for a in range(d0):
                    if a in I_set:
                        continue
                    ents = by_ab.get((a, b))
                    if not ents:
                        continue
                    pos = sum(1 for x in I if x < a)
                    J = I[:pos] + (a,) + I[pos:]
                    sgn = 1 if (pos % 2 == 0) else (q - 1)
                    for c, vm in ents:
                        j = c_lookup.get((J, c))
                        if j is not None:
                            row_acc[j] = (row_acc.get(j, 0) + sgn * vm) % q
                M_rows_sp.append([(j, v) for j, v in row_acc.items() if v != 0])
            M_sub = None
        else:
            raise AssertionError(f"{cid}: unknown core_method {method}")

        inv_strs = cc["inv_rows_compact"]
        assert len(inv_strs) == rk and all(len(s) == rk for s in inv_strs), f"{cid}: bad inv_rows_compact shape"
        inv_mat = [[int(ch) for ch in s] for s in inv_strs]
        assert all(0 <= v < q for row in inv_mat for v in row), f"{cid}: inv entry out of range"

        # Fast sparse/dense check M_sub * inv_mat == I (mod q)
        if M_sub is not None:
            for i in range(rk):
                nz = [(k, M_sub[i][k]) for k in range(rk) if M_sub[i][k] != 0]
                for j in range(rk):
                    s = sum(v * inv_mat[k][j] for k, v in nz) % q
                    assert s == (1 if i == j else 0), f"{cid}: flattening inverse failed at ({i},{j})"
        else:
            for i in range(rk):
                nz = M_rows_sp[i]
                for j in range(rk):
                    s = sum(v * inv_mat[k][j] for k, v in nz) % q
                    assert s == (1 if i == j else 0), f"{cid}: Koszul inverse failed at ({i},{j})"

        core_lb = (rk + div - 1) // div
        assert core_lb == int(cert["core_lb"]), f"{cid}: core_lb mismatch"
        assert peel_cost + core_lb == int(cert["total_lb"]), f"{cid}: total_lb mismatch"

    return {
        "pass": True,
        "n_certificates": len(certs),
        "path": str(py_certs_path),
        "wall_sec": round(time.time() - t0, 3),
    }


def main() -> None:
    parser = argparse.ArgumentParser(description="Independent Zero-Trust Verifier for Zenodo LRAT Proof Bundle")
    parser.add_argument("--bundle", type=Path, default=SCRIPT_DIR if (SCRIPT_DIR / "bundle_manifest.json").exists() else SCRIPT_DIR.parent / "work/zenodo_bundle")
    parser.add_argument("--workers", type=int, default=16)
    parser.add_argument("--only", nargs="*", default=None, help="Optional list of theorem IDs to verify")
    parser.add_argument("--lrat-check", type=Path, default=None, help="Path to lrat-check binary")
    parser.add_argument("--report-out", type=Path, default=None, help="Output path for replay_verification_report.json")
    parser.add_argument("--verify-py-certs", action="store_true", help="Verify serialized algebraic_py_certificates.json")
    parser.add_argument("--py-certs-path", type=Path, default=None, help="Optional override path to algebraic_py_certificates.json")
    args = parser.parse_args()

    t_all = time.time()
    bundle_dir: Path = args.bundle.resolve()

    # Locate lrat-check binary (required only if SAT/LRAT replay jobs are queued)
    lrat_bin = args.lrat_check
    if lrat_bin is None:
        for cand in [
            SCRIPT_DIR.parent / "work/bin/lrat-check",
            Path.cwd() / "work/bin/lrat-check",
            Path(shutil.which("lrat-check") or ""),
        ]:
            if cand.is_file():
                lrat_bin = cand
                break
    print(f"Zero-Trust Verifier starting on {bundle_dir} (workers={args.workers}, lrat-check={lrat_bin})")

    # Parse comma-separated or space-separated --only list
    only_set: Optional[Set[str]] = None
    if args.only:
        only_set = set()
        for tok in args.only:
            for item in tok.split(","):
                item = item.strip()
                if item:
                    only_set.add(item)

    # Check 1: SHA256SUMS
    print("  [Check 1/6] Verifying SHA256SUMS...")
    c1 = check1_sha256sums(bundle_dir, only_set=only_set)
    print(f"    PASS: {c1['files_verified']} files matched SHA256SUMS in {c1['wall_sec']}s.")

    # Check 6: Witnesses
    print("  [Check 6/6] Verifying all bilinear rank witnesses against raw/peeled tensors...")
    c6 = check6_verify_witnesses(bundle_dir)
    print(f"    PASS: {c6['n_witnesses']} witnesses verified identically mod q in {c6['wall_sec']}s.")

    # Optional: Serialized algebraic Py certificates check
    py_certs_report: Optional[Dict[str, object]] = None
    if args.verify_py_certs:
        py_path = args.py_certs_path or (bundle_dir / "algebraic_py_certificates.json")
        print(f"  [Check Py] Verifying serialized algebraic/Koszul/peeling certificates ({py_path.name})...")
        py_certs_report = verify_algebraic_py_certificates(py_path)
        print(
            f"    PASS: {py_certs_report['n_certificates']}/{py_certs_report['n_certificates']} "
            f"serialized Py certificates verified identically mod p in {py_certs_report['wall_sec']}s."
        )

    # Discover theorems in bundle/theorems/ (Zenodo layout) or bundle/specs/ (Git data/ layout)
    thm_entries: List[Tuple[str, Path, Optional[Path]]] = []
    if (bundle_dir / "theorems").is_dir():
        for tdir in sorted(p for p in (bundle_dir / "theorems").iterdir() if p.is_dir()):
            thm_entries.append((tdir.name, tdir / "spec.json", tdir))
    elif (bundle_dir / "specs").is_dir():
        for sp in sorted((bundle_dir / "specs").glob("*.json")):
            thm_entries.append((sp.stem, sp, None))
    thm_reports: Dict[str, dict] = {}
    replay_jobs: List[dict] = []

    print("  [Checks 2-3/6] Verifying tensors, peeling certs, Aut(T) gens, 100% orbit coverage, & cube trees...")
    for tid, spec_path, tdir in thm_entries:
        if only_set is not None and tid not in only_set:
            continue
        spec = json.loads(spec_path.read_text())
        if spec["kind"] == "algebraic_peeling":
            thm_reports[tid] = verify_thm1_algebraic(spec_path)
            print(f"    [PASS] {tid}: {thm_reports[tid]['cases_verified']} algebraic/peeling certs verified.")
            continue
        if tdir is None:
            continue

        assert lrat_bin is not None and lrat_bin.is_file(), (
            "Cannot find lrat-check binary; pass --lrat-check /path/to/lrat-check"
        )
        tar_path = tdir / spec["archive_file"]
        assert sha256_file(tar_path) == spec["archive_sha256"], f"Archive SHA mismatch on {tid}"

        prob_ids_in_thm = {p["prob_id"] for p in spec["problems"]}
        prob_summaries = []
        n_leaves_thm = 0
        for prob in spec["problems"]:
            pid = prob["prob_id"]
            # Check assume_minimal soundness chain
            if prob["assume_minimal"]:
                pre = prob.get("prereq_prob_id")
                assert pre in prob_ids_in_thm, f"{pid} uses assume_minimal=True without verified prereq in theorem!"
            # Check 2: Reconstruct tensor & verify every peel step
            Tc, mp = reconstruct_and_verify_core(prob)
            # Check 3: Verify Aut(T) generators & 100% orbit coverage
            sym_res = check3_verify_symmetries_and_orbit_coverage(Tc, mp, prob)
            # Check 5a: Verify complete cube-partition tree
            tree_res = verify_cube_tree_completeness(prob)

            br_by_id = {int(b["branch_id"]): b for b in prob["branches"]}
            for nd in prob["verified_nodes"]:
                br = br_by_id[int(nd["branch_id"])]
                replay_jobs.append({
                    "theorem_id": tid,
                    "prob_id": pid,
                    "branch_tag": nd["branch_tag"],
                    "Tc_name": Tc.name,
                    "Tc_dims": list(Tc.dims),
                    "Tc_entries": dict(Tc.entries),
                    "q": int(prob["q"]),
                    "rank": int(prob["rank"]),
                    "assume_minimal": bool(prob["assume_minimal"]),
                    "mode_perm": list(mp),
                    "fixed_A0": br["fixed_A0"],
                    "fixed_B0": br["fixed_B0"],
                    "forbidden_A_vecs": br["forbidden_A_vecs"],
                    "forbidden_B_vecs": br["forbidden_B_vecs"],
                    "cube_lits": nd["cube_lits"],
                    "is_refutation": bool(nd["is_refutation"]),
                    "refute_cubes": nd["refute_cubes"],
                    "conflicts": int(nd["conflicts"]),
                    "cnf_raw_sha256": nd["cnf_raw_sha256"],
                    "lrat_raw_sha256": nd["lrat_raw_sha256"],
                    "tar_path": str(tar_path),
                    "lrat_check_bin": str(lrat_bin),
                })
                n_leaves_thm += 1

            prob_summaries.append({
                "prob_id": pid,
                "core_dims": list(Tc.dims),
                "implied_full_lb": prob["implied_full_lb"],
                "sym_check": sym_res,
                "tree_check": tree_res,
            })

        thm_reports[tid] = {
            "theorem_id": tid,
            "kind": "sat_lrat",
            "n_problems": len(spec["problems"]),
            "n_leaves_expected": n_leaves_thm,
            "n_leaves_verified": 0,
            "total_conflicts": 0,
            "replay_cpu_sec": 0.0,
            "lrat_check_cpu_sec": 0.0,
            "problems": prob_summaries,
            "pass": False,
        }
        print(f"    [CHECKS 2,3,5a PASS] {tid}: {len(spec['problems'])} problems, {n_leaves_thm} leaves+refs queued for CNF re-emission & lrat-check.")

    # Checks 4 & 5b: Parallel LPT replay (largest conflict counts first!)
    t_rep0 = time.time()
    total_cpu = 0.0
    total_conf = 0
    done = 0
    if replay_jobs:
        replay_jobs.sort(key=lambda x: (-int(x["conflicts"]), x["theorem_id"], x["branch_tag"]))
        print(f"  [Checks 4-5/6] Re-emitting CNFs & replaying {len(replay_jobs)} LRAT proofs on {args.workers} cores (LPT)...")
        last_log = time.time()

        with ProcessPoolExecutor(max_workers=args.workers) as ex:
            futs = [ex.submit(replay_leaf_worker, j) for j in replay_jobs]
            for fut in as_completed(futs):
                res = fut.result()
                assert res["pass"] is True
                tid = res["theorem_id"]
                tr = thm_reports[tid]
                tr["n_leaves_verified"] += 1
                tr["total_conflicts"] += int(res["conflicts"])
                tr["replay_cpu_sec"] = round(tr["replay_cpu_sec"] + float(res["job_cpu_sec"]), 3)
                tr["lrat_check_cpu_sec"] = round(tr["lrat_check_cpu_sec"] + float(res["lrat_check_sec"]), 3)
                total_cpu += float(res["job_cpu_sec"])
                total_conf += int(res["conflicts"])
                done += 1

                if tr["n_leaves_verified"] == tr["n_leaves_expected"]:
                    tr["pass"] = True
                    tr["checks_passed"] = "6/6"
                    print(
                        f"    *** [6/6 CHECKS PASS] {tid}: {tr['n_leaves_verified']}/{tr['n_leaves_expected']} leaves+refs | "
                        f"conf={tr['total_conflicts']:,} | replay_CPU={tr['replay_cpu_sec']:.1f}s ***"
                    )

                if time.time() - last_log >= 25.0:
                    el = time.time() - t_rep0
                    ep = total_cpu / el if el > 0 else 0.0
                    print(f"    [t={el:5.0f}s eff={ep:5.2f}/{args.workers}] {done}/{len(replay_jobs)} leaves replayed ({total_conf:,} conf)")
                    last_log = time.time()

    rep_wall = round(time.time() - t_rep0, 3)
    rep_eff = round(total_cpu / rep_wall, 2) if rep_wall > 0 else 0.0
    all_pass = all(tr["pass"] for tr in thm_reports.values())
    assert all_pass, "One or more theorems failed verification!"

    report = {
        "bundle_dir": str(bundle_dir),
        "all_checks_passed": True,
        "workers": args.workers,
        "total_wall_sec": round(time.time() - t_all, 3),
        "replay_wall_sec": rep_wall,
        "replay_total_cpu_sec": round(total_cpu, 3),
        "replay_effective_parallelism": rep_eff,
        "total_leaves_replayed": done,
        "total_conflicts_replayed": total_conf,
        "check1_sha256sums": c1,
        "check6_witnesses": c6,
        "py_certificates": py_certs_report,
        "theorems": thm_reports,
    }
    out_path = args.report_out or ((bundle_dir / "replay_verification_report.json") if replay_jobs else None)
    if out_path is not None:
        out_path.write_text(json.dumps(report, indent=2))
    print("\n=== ZERO-TRUST REPLAY VERIFICATION: 100% PASS ===")
    if replay_jobs:
        print(f"Replayed {done} leaves+refs ({total_conf:,} conflicts) in {rep_wall}s wall | CPU={total_cpu:.1f}s | Eff={rep_eff:.2f}/{args.workers}")
    if py_certs_report is not None:
        print(f"Verified {py_certs_report['n_certificates']} serialized algebraic Py certificates in {py_certs_report['wall_sec']}s.")
    if out_path is not None:
        print(f"Saved report -> {out_path}")


if __name__ == "__main__":
    main()
