#!/usr/bin/env python3
"""
Deterministic Zenodo LRAT Proof Bundle Exporter (Phase B1 — Machina Mundi Compatible).

Regenerates, verifies (`work/bin/lrat-check`), compresses (`zstd -9` on ASCII LRAT),
and packages all 9 headline theorem groups across n = 2, 3, 4 into a self-contained,
zero-trust replayable archive under `work/zenodo_bundle/` (plus a compact Git-ready
metadata mirror for `machina-mundi/results/<slug>/data/`).

Supports `--only <thm_id...>` for fast CI smoke tests (e.g. `--only thm9_kt4_f2_ge_12`).
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import shutil
import subprocess
import sys
import tarfile
import time
from concurrent.futures import ProcessPoolExecutor, as_completed
from fractions import Fraction
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Tuple

REPO_ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO_ROOT / "code"))

from peeling import (
    MM_222,
    MM_223,
    PeelStepCert,
    apply_peel_step,
    apply_verified_lossy_chain,
    build_rect_matmul_tensor,
    find_coord_perm_iso,
    recursive_lossless_peel,
    verify_peel_step,
)
from sat_tensor_rank import (
    _canonical_mode_perm,
    build_orbit_branch_specs,
    build_orbit_branch_specs_from_gens,
    build_rect_mm_aut_generators,
    build_us3_peeled_aut_generators,
    decode_factors,
    discover_small_tensor_auts,
    encode_f2_rank,
    encode_f3_rank,
    generate_march_cubes,
    generate_tautology_cubes,
    lift_factors,
    solve_cnf_cadical,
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
)

CADICAL_BIN = REPO_ROOT / "work/bin/cadical"
LRAT_CHECK_BIN = REPO_ROOT / "work/bin/lrat-check"
ZSTD_BIN = shutil.which("zstd") or "/usr/bin/zstd"


# ---------------------------------------------------------------------------
# Helpers: Hashing, Compression, flip-cpd Witness Parsing
# ---------------------------------------------------------------------------

def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def zstd_compress(src: Path, dst: Path, level: int = 9) -> None:
    subprocess.run([ZSTD_BIN, f"-{level}", "-f", "-q", str(src), "-o", str(dst)], check=True)


def parse_flip_cpd_scheme_txt(path: Path, n_a: int, n_b: int, n_c: int, q: int) -> Tuple[List[List[int]], List[List[int]], List[List[int]]]:
    """Parse a flip-cpd rational scheme .txt file and reduce modulo prime q (asserting denom coprime to q)."""
    lines = [ln.strip() for ln in path.read_text().splitlines() if ln.strip()]
    m_lines = [ln for ln in lines if ln.startswith("m")]
    c_lines = [ln for ln in lines if ln.startswith("c")]
    rank = len(m_lines)

    U = [[0] * rank for _ in range(n_a)]
    V = [[0] * rank for _ in range(n_b)]
    W = [[0] * rank for _ in range(n_c)]

    def frac_mod(fr: Fraction) -> int:
        assert fr.denominator % q != 0, f"Denominator {fr.denominator} not invertible mod {q}!"
        return (fr.numerator * pow(fr.denominator, -1, q)) % q

    def parse_lincomb(expr: str, prefix: str) -> Dict[int, Fraction]:
        expr = expr.replace(" ", "")
        if expr == "0":
            return {}
        out: Dict[int, Fraction] = {}
        pat = re.compile(rf"([+-]?(?:\d+(?:/\d+)?)?){prefix}(\d+)")
        pos = 0
        for m in pat.finditer(expr):
            assert m.start() == pos, f"Unparsed token in {expr!r} at {pos}"
            pos = m.end()
            cs = m.group(1)
            idx = int(m.group(2)) - 1
            if cs in ("", "+"):
                fr = Fraction(1)
            elif cs == "-":
                fr = Fraction(-1)
            else:
                fr = Fraction(cs)
            out[idx] = out.get(idx, Fraction(0)) + fr
        assert pos == len(expr), f"Trailing text in {expr!r} at {pos}"
        return out

    for ln in m_lines:
        m = re.match(r"m(\d+)\s*=\s*\(([^)]+)\)\(([^)]+)\)", ln)
        assert m, f"Cannot parse m-line: {ln}"
        r = int(m.group(1)) - 1
        for idx, fr in parse_lincomb(m.group(2), "a").items():
            U[idx][r] = frac_mod(fr)
        for idx, fr in parse_lincomb(m.group(3), "b").items():
            V[idx][r] = frac_mod(fr)

    for ln in c_lines:
        m = re.match(r"c(\d+)\s*=\s*(.+)", ln)
        assert m, f"Cannot parse c-line: {ln}"
        c_idx = int(m.group(1)) - 1
        for r, fr in parse_lincomb(m.group(2), "m").items():
            W[c_idx][r] = frac_mod(fr)

    return U, V, W


def export_verified_witnesses(witness_dir: Path) -> List[Dict[str, object]]:
    """Build and zero-trust verify all headline witnesses (char-2 drops, separations, pinning)."""
    witness_dir.mkdir(parents=True, exist_ok=True)
    tmp_dir = witness_dir / "_tmp"
    tmp_dir.mkdir(exist_ok=True)
    manifest_list: List[Dict[str, object]] = []

    def save_w(wid: str, op: str, n: int, q: int, rank: int, lossy_steps: List[List[int]],
               dims: Sequence[int], factors: Tuple, note: str, source: str) -> None:
        p = witness_dir / f"{wid}.json"
        rec = {
            "witness_id": wid,
            "op": op,
            "n": n,
            "q": q,
            "rank": rank,
            "lossy_steps": lossy_steps,
            "dims": list(dims),
            "note": note,
            "source": source,
            "factors": [factors[0], factors[1], factors[2]],
        }
        p.write_text(json.dumps(rec))
        manifest_list.append({
            "witness_id": wid,
            "file": f"witnesses/{wid}.json",
            "op": op, "n": n, "q": q, "rank": rank,
            "lossy_steps": lossy_steps, "dims": list(dims),
            "sha256": sha256_file(p),
            "note": note,
        })

    # 1. ss2 over F_3 rank 5 (proves n=2 char-2 separation R_{F_2}=6 > 5=R_{F_3})
    T_ss2 = build_structured_tensor("ss", 2)
    Tc, lifts = concise_reduction(T_ss2, 3)
    mp = _canonical_mode_perm(Tc.dims)
    enc = encode_f3_rank(Tc, 5, assume_minimal=True, mode_perm=mp)
    cnf_p = tmp_dir / "ss2_f3_r5.cnf"
    enc.cnf.write_dimacs(cnf_p)
    res = solve_cnf_cadical(cnf_p, timeout_sec=20.0, verify_lrat=False)
    assert res["status"] == "SAT"
    fo = lift_factors(decode_factors(enc, res["model"]), lifts, 3)
    assert verify_decomposition(T_ss2, fo, 3)
    save_w("ss2_f3_r5", "ss", 2, 3, 5, [], T_ss2.dims, fo,
           "n=2 char-2 separation upper witness: R_{F_3}(ss2) = 5 < 6 = R_{F_2}(ss2)", "CaDiCaL 3.1.0")

    # 2. kk3 over F_2 rank 8 (proves n=3 char-2 drop R_{F_2}=8 < 9=R_{F_3})
    w_kk3_src = REPO_ROOT / "runs/2026-12-06-sat-lrat-engine-and-issac-n2-n3/results/witness_kk3_f2_r8.json"
    d_kk3 = json.loads(w_kk3_src.read_text())
    T_kk3 = build_structured_tensor("kk", 3)
    f_kk3 = tuple(d_kk3.get("factors") or d_kk3["factors_orig"])
    assert verify_decomposition(T_kk3, f_kk3, 2)
    save_w("kk3_f2_r8", "kk", 3, 2, 8, [], T_kk3.dims, f_kk3,
           "n=3 char-2 drop witness: R_{F_2}(kk3) = 8 < 9 = R_{F_3}(kk3) = R_Q(kk3)", "Run 006 SAT witness")

    # 3. uk3 over F_3 rank 10 (from flip-cpd Z[1/2] scheme reduced mod 3 -> char-2 sep 11 > 10!)
    T_uk3 = build_structured_tensor("uk", 3)
    f_uk3 = parse_flip_cpd_scheme_txt(
        REPO_ROOT / "work/ref/flip-cpd/data/schemes_paper/uk-333-rank10-rec-0-3-0-q.txt",
        T_uk3.dims[0], T_uk3.dims[1], T_uk3.dims[2], 3,
    )
    assert verify_decomposition(T_uk3, f_uk3, 3)
    save_w("uk3_f3_r10", "uk", 3, 3, 10, [], T_uk3.dims, f_uk3,
           "n=3 char-2 separation #1 upper witness (mod 3 of Z[1/2] flip-cpd scheme): R_{F_3}(uk3) = 10 < 11 = R_{F_2}(uk3)",
           "flip-cpd uk-333-rank10-rec-0-3-0-q.txt mod 3")

    # 4. st3 over F_3 rank 10 (from flip-cpd Z[1/2] scheme reduced mod 3 -> char-2 sep 11 > 10!)
    T_st3 = build_structured_tensor("st", 3)
    f_st3 = parse_flip_cpd_scheme_txt(
        REPO_ROOT / "work/ref/flip-cpd/data/schemes_paper/st-333-rank10-rec-0-3-0-q.txt",
        T_st3.dims[0], T_st3.dims[1], T_st3.dims[2], 3,
    )
    assert verify_decomposition(T_st3, f_st3, 3)
    save_w("st3_f3_r10", "st", 3, 3, 10, [], T_st3.dims, f_st3,
           "n=3 char-2 separation #2 upper witness (mod 3 of Z[1/2] flip-cpd scheme): R_{F_3}(st3) <= 10 < 11 = R_{F_2}(st3)",
           "flip-cpd st-333-rank10-rec-0-3-0-q.txt mod 3")

    # 5. kt4_d2 over F_2 rank 10 (pins exact F_2 rank of depth-2 core at 10)
    ch_kt2 = apply_verified_lossy_chain(build_structured_tensor("kt", 4), 2, [(0, 0), (0, 2)], True)
    Tc_kt2 = ch_kt2["Tc_core"]
    mp_kt2 = _canonical_mode_perm(Tc_kt2.dims)
    enc_kt2 = encode_f2_rank(Tc_kt2, 10, assume_minimal=True, mode_perm=mp_kt2)
    cnf_kt2 = tmp_dir / "kt4_d2_f2_r10.cnf"
    enc_kt2.cnf.write_dimacs(cnf_kt2)
    res_kt2 = solve_cnf_cadical(cnf_kt2, timeout_sec=20.0, verify_lrat=False)
    assert res_kt2["status"] == "SAT"
    f_kt2 = decode_factors(enc_kt2, res_kt2["model"])
    assert verify_decomposition(Tc_kt2, f_kt2, 2)
    save_w("kt4_d2_f2_r10", "kt", 4, 2, 10, [[0, 0], [0, 2]], Tc_kt2.dims, f_kt2,
           "Pins exact F_2 rank of depth-2 core kt4_d2 (4x5x8, cost 2) at 10 (=> depth-2 bound R>=12 is sharp)",
           "CaDiCaL 3.1.0")

    # 6. kt4_d2 over F_3 rank 10 (pins F_3 rank of depth-2 core <= 10)
    w_kt3_src = REPO_ROOT / "runs/2026-12-06-checkpoint-closers-f2-f3/results/witness_kt4_d2_f3_r10_kissat.json"
    d_kt3 = json.loads(w_kt3_src.read_text())
    ch_kt3 = apply_verified_lossy_chain(build_structured_tensor("kt", 4), 3, [(0, 0), (0, 3)], True)
    Tc_kt3 = ch_kt3["Tc_core"]
    f_kt3 = tuple(d_kt3["factors"])
    assert verify_decomposition(Tc_kt3, f_kt3, 3)
    save_w("kt4_d2_f3_r10", "kt", 4, 3, 10, [[0, 0], [0, 3]], Tc_kt3.dims, f_kt3,
           "Pins F_3 rank of depth-2 core kt4_d2 (4x5x9, cost 2) <= 10 (rules out depth-2 core for R_Q(kt4) >= 13)",
           "Run 009 Kissat 4.0.4")

    shutil.rmtree(tmp_dir)
    return manifest_list


# ---------------------------------------------------------------------------
# Theorem 1: Pure Algebraic Peeling + Koszul Certificates
# ---------------------------------------------------------------------------

def build_thm1_algebraic_spec() -> Dict[str, object]:
    """Build deterministic algebraic peeling + base-core + Koszul certificates for Theorem 1."""
    peel_cases = []
    for label, op, n, q, lossy_steps, expected_base, expected_lb in [
        ("uu3_f2", "uu", 3, 2, [], None, 10),
        ("uu3_f3", "uu", 3, 3, [], None, 10),
        ("ut3_f2", "ut", 3, 2, [], None, 10),
        ("ut3_f3", "ut", 3, 3, [], None, 10),
        ("ul3_f2", "ul", 3, 2, [], "mm_2_2_2", 13),
        ("ul3_f3", "ul", 3, 3, [], "mm_2_2_2", 13),
        ("ug3_f2", "ug", 3, 2, [], "mm_2_2_3", 17),
        ("ug3_f3", "ug", 3, 3, [], "mm_2_2_3", 17),
        ("gt3_f2", "gt", 3, 2, [], "mm_2_2_3", 17),
        ("gt3_f3", "gt", 3, 3, [], "mm_2_2_3", 17),
        ("uu4_f2", "uu", 4, 2, [], "mm_2_2_2", 19),
        ("uu4_f3", "uu", 4, 3, [], "mm_2_2_2", 19),
        ("ut4_f2", "ut", 4, 2, [], "mm_2_2_2", 19),
        ("ut4_f3", "ut", 4, 3, [], "mm_2_2_2", 19),
        ("uk3_f3", "uk", 3, 3, [], None, 10),
        ("kg3_f3", "kg", 3, 3, [], None, 14),
        ("kk3_f3", "kk", 3, 3, [], None, 9),
        ("sg3_f2", "sg", 3, 2, [], None, 15),
        ("sg3_f3", "sg", 3, 3, [], None, 15),
        ("wg3_f3", "wg", 3, 3, [], None, 15),
        ("kt4_f3_d3", "kt", 4, 3, [(0, 0), (0, 3), (0, 4)], None, 12),
        ("uk4_f2_d3", "uk", 4, 2, [(1, 5), (1, 3), (0, 0)], None, 20),
        ("uk4_f3_d3", "uk", 4, 3, [(1, 5), (1, 3), (0, 0)], None, 20),
        ("ul4_f2", "ul", 4, 2, [], None, 21),
        ("ug4_f2", "ug", 4, 2, [], None, 28),
        ("gt4_f2", "gt", 4, 2, [], None, 28),
        ("us4_f2_d1", "us", 4, 2, [(0, 0)], None, 20),
    ]:
        T = build_structured_tensor(op, n)
        ch = apply_verified_lossy_chain(T, q, lossy_steps, initial_lossless=True)
        Tc = ch["Tc_core"]
        cost = ch["total_cost"]
        alg = compute_algebraic_lbs(Tc, q) if Tc.entries else {"best_lb": 0}
        base_iso = None
        core_lb = alg["best_lb"]
        if expected_base == "mm_2_2_2":
            iso = find_coord_perm_iso(Tc, MM_222, q)
            assert iso is not None, f"Failed <2,2,2> iso on {label}"
            base_iso = {"target": "mm_2_2_2", "mode_perm": list(iso["mode_perm"]), "known_rank": 7}
            core_lb = 7
        elif expected_base == "mm_2_2_3":
            iso = find_coord_perm_iso(Tc, MM_223, q)
            assert iso is not None, f"Failed <2,2,3> iso on {label}"
            base_iso = {"target": "mm_2_2_3", "mode_perm": list(iso["mode_perm"]), "known_rank": 11}
            core_lb = 11

        assert cost + core_lb >= expected_lb, f"{label}: got {cost}+{core_lb} < {expected_lb}"
        peel_cases.append({
            "case_id": label,
            "op": op,
            "n": n,
            "q": q,
            "lossy_steps": [list(x) for x in lossy_steps],
            "peel_cost": cost,
            "core_dims": list(Tc.dims),
            "alg_lb_core": alg["best_lb"],
            "base_core_iso": base_iso,
            "certified_lb": cost + core_lb,
            "certs": [
                {
                    "mode_x": c.mode_x, "idx_x": c.idx_x,
                    "mode_y": c.mode_y, "idxs_y": list(c.idxs_y),
                    "mode_z": c.mode_z, "rank_r0": c.rank_r0,
                    "is_lossless": c.is_lossless, "q": c.q,
                }
                for c in ch["certs"]
            ],
        })

    return {
        "theorem_id": "thm1_algebraic_peeling",
        "kind": "algebraic_peeling",
        "statement": "Zero-Garbage Winograd Corner Peeling Lemma + Koszul/base-core closures (uu3=ut3=10, ul3=13, ug3=gt3=17, uu4=ut4=19, uk3_f3>=10, kg3_f3=14, sg3/wg3>=15, n=4 peeled bounds)",
        "cases": peel_cases,
    }


# ---------------------------------------------------------------------------
# SAT/LRAT Theorem Specifications & Worker
# ---------------------------------------------------------------------------

def _serialize_gens(gens: List[Tuple]) -> List[List[List[List[int]]]]:
    return [[g[0], g[1], g[2]] for g in gens]


def _build_sat_problem_spec(
    prob_id: str,
    thm_id: str,
    tensor_kind: str,
    op: str,
    n: int,
    rect_dims: Optional[Tuple[int, int, int]],
    q: int,
    rank: int,
    lossy_steps: List[Tuple[int, int]],
    assume_minimal: bool,
    prereq_prob_id: Optional[str],
    sym_mode: str,
    split_B_orbit_indices: Sequence[int],
    max_b_orbits_per_a: int,
    max_group_elements: int,
    use_mode_swap: bool,
    cube_depth_fn,
    priority: int,
    timeout_sec: float,
    tmp_dir: Path,
) -> Tuple[Dict[str, object], List[Dict[str, object]]]:
    """Build exact deterministic spec + initial cubed/leaf jobs for one SAT UNSAT+LRAT problem."""
    if tensor_kind == "rect_mm":
        assert rect_dims is not None
        T = build_rect_matmul_tensor(*rect_dims)
        Tc, lifts = concise_reduction(T, q)
        peel_cost = 0
        certs = []
    else:
        T = build_structured_tensor(op, n)
        if lossy_steps or sym_mode in ("us3_pp", "uk3_ll"):
            ch = apply_verified_lossy_chain(T, q, lossy_steps, initial_lossless=True)
            Tc, lifts, peel_cost, certs = ch["Tc_core"], ch["lifts"], ch["total_cost"], ch["certs"]
        else:
            Tc, lifts = concise_reduction(T, q)
            peel_cost, certs = 0, []

    mp = _canonical_mode_perm(Tc.dims)
    Tp = permute_tensor(Tc, mp)

    if sym_mode == "none":
        gens = []
        specs = [{
            "a_orbit_idx": None, "b_orbit_idx": None,
            "fixed_A0": None, "fixed_B0": None,
            "forbidden_A_vecs": [], "forbidden_B_vecs": [],
            "a_orbit_size": None, "b_orbit_size": None,
        }]
        meta = {"n_aut_gens": 0, "group_closure_size": 1, "effective_group_order": 1, "mode_swap_active": False, "n_a_orbits": 0, "a_orbit_sizes": [], "n_total_branches": 1}
    elif sym_mode == "rect_mm":
        assert rect_dims is not None
        gens = build_rect_mm_aut_generators(rect_dims[0], rect_dims[1], rect_dims[2], q, Tp, mp)
        specs, meta = build_orbit_branch_specs_from_gens(
            Tc, q, mp, gens,
            split_B_orbit_indices=split_B_orbit_indices,
            max_b_orbits_per_a=max_b_orbits_per_a,
            max_group_elements=max_group_elements,
            use_mode_swap=use_mode_swap,
        )
    elif sym_mode == "us3_pp":
        gens = build_us3_peeled_aut_generators(q, Tc, lifts, mp, is_depth2=True)
        specs, meta = build_orbit_branch_specs_from_gens(
            Tc, q, mp, gens,
            split_B_orbit_indices=split_B_orbit_indices,
            max_b_orbits_per_a=max_b_orbits_per_a,
            max_group_elements=max_group_elements,
            use_mode_swap=use_mode_swap,
        )
    elif sym_mode == "structured_gl":
        # Extract verified generators directly via build_orbit_branch_specs path
        specs, meta = build_orbit_branch_specs(
            op, n, q, Tc, lifts, mp,
            split_B_orbit_indices=split_B_orbit_indices,
            max_b_orbits_per_a=max_b_orbits_per_a,
            max_group_elements=max_group_elements,
            use_mode_swap=use_mode_swap,
        )
        # Re-obtain exact generator matrices for zero-trust archival in spec.json
        from sat_tensor_rank import build_verified_aut_generators
        gens = build_verified_aut_generators(op, n, q, Tc, lifts, mp)
    elif sym_mode in ("auto", "uk3_ll"):
        gens = discover_small_tensor_auts(Tp, q)
        specs, meta = build_orbit_branch_specs_from_gens(
            Tc, q, mp, gens,
            split_B_orbit_indices=split_B_orbit_indices,
            max_b_orbits_per_a=max_b_orbits_per_a,
            max_group_elements=max_group_elements,
            use_mode_swap=use_mode_swap,
        )
    else:
        raise ValueError(f"Unknown sym_mode: {sym_mode}")

    # Double-check every generator before recording!
    for g in gens:
        assert verify_tensor_automorphism(Tp, g[0], g[1], g[2], q), f"Aut gen failed on {prob_id}!"

    # Build initial jobs (with march_cu cubing where cube_depth > 0)
    jobs: List[Dict[str, object]] = []
    branch_records: List[Dict[str, object]] = []
    for i, sp in enumerate(specs):
        base = {
            "theorem_id": thm_id,
            "prob_id": prob_id,
            "branch_id": i,
            "branch_tag": f"{prob_id}_b{i:03d}",
            "Tc_name": Tc.name,
            "Tc_dims": list(Tc.dims),
            "Tc_entries": dict(Tc.entries),
            "q": q,
            "rank": rank,
            "assume_minimal": assume_minimal,
            "mode_perm": list(mp),
            **sp,
        }
        d = cube_depth_fn(i, sp)
        if d > 0:
            sub = _cube_task_to_jobs(base, cube_depth=d, rec_level=0, timeout_sec=timeout_sec, priority=priority, tmp_dir=tmp_dir)
            jobs.extend(sub)
        else:
            leaf = dict(base)
            leaf.update({
                "cube_lits": [], "is_refutation": False, "refute_cubes": [],
                "rec_level": 0, "timeout_sec": timeout_sec, "priority": priority,
            })
            jobs.append(leaf)
        branch_records.append({
            "branch_id": i,
            "a_orbit_idx": sp["a_orbit_idx"],
            "b_orbit_idx": sp["b_orbit_idx"],
            "fixed_A0": list(sp["fixed_A0"]) if sp["fixed_A0"] is not None else None,
            "fixed_B0": list(sp["fixed_B0"]) if sp["fixed_B0"] is not None else None,
            "forbidden_A_vecs": [list(v) for v in (sp["forbidden_A_vecs"] or [])],
            "forbidden_B_vecs": [list(v) for v in (sp["forbidden_B_vecs"] or [])],
            "a_orbit_size": sp["a_orbit_size"],
            "b_orbit_size": sp["b_orbit_size"],
        })

    prob_spec = {
        "prob_id": prob_id,
        "theorem_id": thm_id,
        "tensor_kind": tensor_kind,
        "op": op,
        "n": n,
        "rect_dims": list(rect_dims) if rect_dims is not None else None,
        "q": q,
        "rank": rank,
        "peel_cost": peel_cost,
        "implied_full_lb": peel_cost + rank + 1,
        "lossy_steps": [list(x) for x in lossy_steps],
        "initial_lossless": bool(lossy_steps or sym_mode in ("us3_pp", "uk3_ll")),
        "peel_certs": [
            {
                "mode_x": c.mode_x, "idx_x": c.idx_x,
                "mode_y": c.mode_y, "idxs_y": list(c.idxs_y),
                "mode_z": c.mode_z, "rank_r0": c.rank_r0,
                "is_lossless": c.is_lossless, "q": c.q,
            }
            for c in certs
        ],
        "core_dims": list(Tc.dims),
        "mode_perm": list(mp),
        "assume_minimal": assume_minimal,
        "prereq_prob_id": prereq_prob_id,
        "sym_mode": sym_mode,
        "mode_swap_active": bool(meta["mode_swap_active"]),
        "aut_generators": _serialize_gens(gens),
        "aut_meta": meta,
        "branches": branch_records,
        "verified_nodes": [],  # Populated with exact leaf/refutation specs + SHA-256 as jobs complete
    }
    return prob_spec, jobs


def _cube_task_to_jobs(
    base_task: Dict[str, object],
    cube_depth: int,
    rec_level: int,
    timeout_sec: float,
    priority: int,
    tmp_dir: Path,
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
    cnf_p = tmp_dir / f"csrc_{tag_prefix}_L{rec_level}.cnf"
    cub_p = tmp_dir / f"cout_{tag_prefix}_L{rec_level}.cubes"
    enc.cnf.write_dimacs(cnf_p)
    ok, cubes = generate_march_cubes(cnf_p, cub_p, depth=cube_depth, timeout_sec=12.0)
    cnf_p.unlink(missing_ok=True)
    cub_p.unlink(missing_ok=True)

    if not ok:
        used = {abs(x) for x in p_lits}
        cand = []
        dA = enc.dims_abc[0]
        for m in range(1, rank):
            for a in range(dA):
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
        "branch_tag": f"{tag_prefix}_L{rec_level}_ref",
        "parent_tag": tag_prefix,
        "cube_lits": p_lits,
        "is_refutation": True,
        "refute_cubes": cubes,
        "rec_level": rec_level,
        "timeout_sec": max(45.0, timeout_sec),
        "priority": priority + 2,
    })
    out.append(ref)

    for ci, cl in enumerate(cubes):
        leaf = dict(base_task)
        leaf.update({
            "branch_tag": f"{tag_prefix}_L{rec_level}_c{ci:03d}",
            "parent_tag": tag_prefix,
            "cube_lits": p_lits + list(cl),
            "is_refutation": False,
            "refute_cubes": [],
            "rec_level": rec_level,
            "timeout_sec": timeout_sec,
            "priority": priority,
        })
        out.append(leaf)
    return out


def export_solve_worker(task: Dict[str, object]) -> Dict[str, object]:
    """
    Worker: emit CNF, run CaDiCaL (--lrat --binary=false --modelalllits=true),
    independently verify with `lrat-check`, immediately compress CNF + LRAT with `zstd -9`
    into the theorem's staging dir, and remove raw uncompressed files!
    """
    t0 = time.time()
    Tc = IntTensor(task["Tc_name"], tuple(task["Tc_dims"]), task["Tc_entries"])
    q = int(task["q"])
    rank = int(task["rank"])
    mp = tuple(task["mode_perm"])
    fixed_A0 = task.get("fixed_A0")
    fixed_B0 = task.get("fixed_B0")
    forb_A = task.get("forbidden_A_vecs") or []
    forb_B = task.get("forbidden_B_vecs") or []
    lex_start = 1 if (fixed_A0 is not None or fixed_B0 is not None) else 0
    assume_minimal = bool(task.get("assume_minimal", True))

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

    cube_lits = list(task.get("cube_lits") or [])
    for lit in cube_lits:
        enc.cnf.add(lit)
    refute_cubes = list(task.get("refute_cubes") or [])
    if task.get("is_refutation", False):
        for c in refute_cubes:
            enc.cnf.add(*[-lit for lit in c])

    tag = str(task["branch_tag"])
    stage_dir = Path(task["stage_dir"])
    stage_dir.mkdir(parents=True, exist_ok=True)
    cnf_p = stage_dir / f"{tag}.cnf"
    lrat_p = stage_dir / f"{tag}.lrat"
    enc.cnf.write_dimacs(cnf_p)

    # Solve with CaDiCaL (ASCII LRAT verified in Step 0!)
    t_s0 = time.time()
    try:
        proc = subprocess.run(
            [str(CADICAL_BIN), "--lrat", "--binary=false", "--modelalllits=true", str(cnf_p), str(lrat_p)],
            capture_output=True, text=True, timeout=float(task["timeout_sec"]),
        )
        solve_sec = time.time() - t_s0
    except subprocess.TimeoutExpired:
        cnf_p.unlink(missing_ok=True)
        lrat_p.unlink(missing_ok=True)
        return {
            "theorem_id": task["theorem_id"],
            "prob_id": task["prob_id"],
            "branch_tag": tag,
            "status": "TIMEOUT",
            "conflicts": 0,
            "job_cpu_sec": float(task["timeout_sec"]),
        }

    conflicts = 0
    for line in proc.stdout.splitlines():
        if "conflicts:" in line:
            parts = line.split()
            for idx, tok in enumerate(parts):
                if tok == "conflicts:" and idx + 1 < len(parts):
                    try:
                        conflicts = int(parts[idx + 1])
                    except ValueError:
                        pass

    if proc.returncode != 20:
        cnf_p.unlink(missing_ok=True)
        lrat_p.unlink(missing_ok=True)
        return {
            "theorem_id": task["theorem_id"],
            "prob_id": task["prob_id"],
            "branch_tag": tag,
            "status": f"UNEXPECTED_RC_{proc.returncode}",
            "conflicts": conflicts,
            "job_cpu_sec": solve_sec,
        }

    # Immediate independent lrat-check verification
    t_c0 = time.time()
    chk = subprocess.run([str(LRAT_CHECK_BIN), str(cnf_p), str(lrat_p)], capture_output=True, text=True)
    chk_sec = time.time() - t_c0
    assert chk.returncode == 0 and "VERIFIED" in chk.stdout, f"lrat-check FAILED on {tag}: {chk.stdout} {chk.stderr}"

    # Hash raw CNF + LRAT, compress immediately with zstd -9, delete raw files!
    cnf_sha = sha256_file(cnf_p)
    lrat_sha = sha256_file(lrat_p)
    raw_lrat_bytes = lrat_p.stat().st_size

    cnf_zst = stage_dir / f"{tag}.cnf.zst"
    lrat_zst = stage_dir / f"{tag}.lrat.zst"
    t_z0 = time.time()
    zstd_compress(cnf_p, cnf_zst, level=9)
    zstd_compress(lrat_p, lrat_zst, level=9)
    comp_sec = time.time() - t_z0

    cnf_p.unlink()
    lrat_p.unlink()

    return {
        "theorem_id": task["theorem_id"],
        "prob_id": task["prob_id"],
        "branch_id": int(task["branch_id"]),
        "branch_tag": tag,
        "parent_tag": task.get("parent_tag"),
        "is_refutation": bool(task.get("is_refutation", False)),
        "rec_level": int(task.get("rec_level", 0)),
        "cube_lits": cube_lits,
        "refute_cubes": refute_cubes,
        "status": "UNSAT",
        "lrat_verified": True,
        "conflicts": conflicts,
        "solve_sec": round(solve_sec, 3),
        "lrat_check_sec": round(chk_sec, 3),
        "comp_sec": round(comp_sec, 3),
        "job_cpu_sec": round(solve_sec + chk_sec + comp_sec, 3),
        "job_wall_sec": round(time.time() - t0, 3),
        "raw_lrat_bytes": raw_lrat_bytes,
        "cnf_zst_bytes": cnf_zst.stat().st_size,
        "lrat_zst_bytes": lrat_zst.stat().st_size,
        "cnf_raw_sha256": cnf_sha,
        "lrat_raw_sha256": lrat_sha,
    }


def register_all_theorems(
    only_set: Optional[set],
    bundle_dir: Path,
    tmp_dir: Path,
) -> Tuple[Dict[str, dict], Dict[str, dict], List[dict]]:
    """Register all 9 headline theorem groups (or subset selected by --only)."""
    theorems_meta: Dict[str, dict] = {}
    probs_meta: Dict[str, dict] = {}
    all_jobs: List[dict] = []

    def want(tid: str) -> bool:
        return (only_set is None) or (tid in only_set)

    def add_sat_theorem(tid: str, statement: str, prob_defs: List[Tuple]) -> None:
        if not want(tid):
            return
        stage_dir = bundle_dir / "theorems" / tid / "_stage"
        stage_dir.mkdir(parents=True, exist_ok=True)
        theorems_meta[tid] = {
            "theorem_id": tid,
            "kind": "sat_lrat",
            "statement": statement,
            "stage_dir": str(stage_dir),
            "prob_ids": [],
            "jobs_queued": 0,
            "jobs_done": 0,
            "jobs_unsat": 0,
            "jobs_recubed": 0,
            "total_conflicts": 0,
            "total_cpu_sec": 0.0,
            "total_solve_sec": 0.0,
            "total_chk_sec": 0.0,
            "total_raw_lrat_bytes": 0,
            "total_zst_bytes": 0,
        }
        for pdef in prob_defs:
            (
                pid, tkind, op, n, rdims, q, rk, lsteps, am, prereq,
                smode, splitB, maxB, maxG, swap, dfn, prio, to_s
            ) = pdef
            pspec, pjobs = _build_sat_problem_spec(
                pid, tid, tkind, op, n, rdims, q, rk, lsteps, am, prereq,
                smode, splitB, maxB, maxG, swap, dfn, prio, to_s, tmp_dir,
            )
            for j in pjobs:
                j["stage_dir"] = str(stage_dir)
            probs_meta[pid] = pspec
            theorems_meta[tid]["prob_ids"].append(pid)
            theorems_meta[tid]["jobs_queued"] += len(pjobs)
            all_jobs.extend(pjobs)

    # Thm 1: Pure algebraic peeling + Koszul certificates
    if want("thm1_algebraic_peeling"):
        spec1 = build_thm1_algebraic_spec()
        tdir = bundle_dir / "theorems" / "thm1_algebraic_peeling"
        tdir.mkdir(parents=True, exist_ok=True)
        (tdir / "spec.json").write_text(json.dumps(spec1, indent=2))
        theorems_meta["thm1_algebraic_peeling"] = {
            "theorem_id": "thm1_algebraic_peeling",
            "kind": "algebraic_peeling",
            "statement": spec1["statement"],
            "n_cases": len(spec1["cases"]),
            "status": "EXPORTED",
            "total_conflicts": 0,
            "total_cpu_sec": 0.0,
            "total_zst_bytes": (tdir / "spec.json").stat().st_size,
        }

    # Thm 2: Base cores <2,2,2> = 7 and <2,2,3> = 11 over F_2 (closes ul3, ug3, gt3, uu4, ut4!)
    add_sat_theorem(
        "thm2_base_cores_mm222_mm223",
        "Self-contained SAT/LRAT proofs: R_{F_2}(<2,2,2>) = 7 and R_{F_2}(<2,2,3>) = 11 (closes ul3=13, ug3=gt3=17, uu4=ut4=19)",
        [
            ("mm_222_f2_r6", "rect_mm", "mm", 2, (2, 2, 2), 2, 6, [], False, None,
             "none", [], 0, 0, False, lambda i, s: 0, 140, 60.0),
            ("mm_223_f2_r9", "rect_mm", "mm", 2, (2, 2, 3), 2, 9, [], False, None,
             "rect_mm", [0, 1], 32, 8192, False, lambda i, s: 3 if i < 2 else 0, 138, 60.0),
            ("mm_223_f2_r10", "rect_mm", "mm", 2, (2, 2, 3), 2, 10, [], True, "mm_223_f2_r9",
             "rect_mm", [0, 1], 32, 8192, False, lambda i, s: 5 if i < 3 else 4, 158, 65.0),
        ],
    )

    # Thm 3: Complete n=2 19/19 classification over F_2 and F_3 (incl. char-2 sep ss2: 6 > 5)
    add_sat_theorem(
        "thm3_n2_complete_19",
        "Complete n=2 classification (19/19 families over Z and Q; char-2 separation ss2/sw2/ww2: 6 > 5)",
        [
            ("uu2_f2_r3", "struct", "uu", 2, None, 2, 3, [], False, None, "none", [], 0, 0, False, lambda i, s: 0, 150, 30.0),
            ("ul2_f2_r4", "struct", "ul", 2, None, 2, 4, [], False, None, "none", [], 0, 0, False, lambda i, s: 0, 150, 30.0),
            ("ug2_f2_r5", "struct", "ug", 2, None, 2, 5, [], False, None, "none", [], 0, 0, False, lambda i, s: 0, 150, 30.0),
            ("ss2_f2_r5", "struct", "ss", 2, None, 2, 5, [], False, None, "none", [], 0, 0, False, lambda i, s: 0, 150, 30.0),
            ("kg2_f2_r3", "struct", "kg", 2, None, 2, 3, [], False, None, "none", [], 0, 0, False, lambda i, s: 0, 150, 30.0),
            ("uk2_f2_r2", "struct", "uk", 2, None, 2, 2, [], False, None, "none", [], 0, 0, False, lambda i, s: 0, 150, 30.0),
            ("uu2_f3_r3", "struct", "uu", 2, None, 3, 3, [], False, None, "none", [], 0, 0, False, lambda i, s: 0, 150, 30.0),
            ("ul2_f3_r4", "struct", "ul", 2, None, 3, 4, [], False, None, "none", [], 0, 0, False, lambda i, s: 0, 150, 30.0),
            ("ug2_f3_r5", "struct", "ug", 2, None, 3, 5, [], False, None, "none", [], 0, 0, False, lambda i, s: 0, 150, 30.0),
            ("sg2_f3_r5", "struct", "sg", 2, None, 3, 5, [], False, None, "none", [], 0, 0, False, lambda i, s: 0, 150, 60.0),
            ("ss2_f3_r4", "struct", "ss", 2, None, 3, 4, [], False, None, "none", [], 0, 0, False, lambda i, s: 0, 150, 30.0),
            ("kg2_f3_r3", "struct", "kg", 2, None, 3, 3, [], False, None, "none", [], 0, 0, False, lambda i, s: 0, 150, 30.0),
            ("uk2_f3_r2", "struct", "uk", 2, None, 3, 2, [], False, None, "none", [], 0, 0, False, lambda i, s: 0, 150, 30.0),
            ("sk2_f3_r2", "struct", "sk", 2, None, 3, 2, [], False, None, "none", [], 0, 0, False, lambda i, s: 0, 150, 30.0),
        ],
    )

    # Thm 4: kt3 = 6 and kk3 char-2 drop (8 < 9)
    add_sat_theorem(
        "thm4_kt3_and_kk3",
        "R(kt3) = 6 over F_2/F_3/Z/Q and char-2 drop R_{F_2}(kk3) = 8 < 9 = R_{F_3}(kk3) = R_Q(kk3)",
        [
            ("kt3_f2_r5", "struct", "kt", 3, None, 2, 5, [], False, None, "none", [], 0, 0, False, lambda i, s: 0, 148, 30.0),
            ("kt3_f3_r5", "struct", "kt", 3, None, 3, 5, [], False, None, "none", [], 0, 0, False, lambda i, s: 0, 148, 60.0),
        ],
    )

    # Thm 5: uk3 char-2 separation (R_{F_2}(uk3) = 11 > 10 = R_{F_3}(uk3) = R_Q(uk3))
    add_sat_theorem(
        "thm5_uk3_char2_sep",
        "n=3 char-2 separation #1: R_Z(uk3) = R_{F_2}(uk3) = 11 > 10 = R_{F_3}(uk3) = R_Q(uk3)",
        [
            ("uk3_core_f2_r7", "struct", "uk", 3, None, 2, 7, [], False, None,
             "uk3_ll", [], 0, 4096, False, lambda i, s: 0, 146, 45.0),
            ("uk3_core_f2_r8", "struct", "uk", 3, None, 2, 8, [], True, "uk3_core_f2_r7",
             "uk3_ll", [], 0, 4096, False, lambda i, s: 3 if i < 2 else 0, 145, 60.0),
        ],
    )

    # Thm 6: us3 = uw3 = 14 over F_2/Z
    add_sat_theorem(
        "thm6_us3_uw3_f2_eq_14",
        "Exact Z/F_2 closure: R_Z(us3) = R_{F_2}(us3) = R_Z(uw3) = R_{F_2}(uw3) = 14 via depth-4 core us3'' (4x5x6, |G|=144)",
        [
            ("us3_pp_f2_r8", "struct", "us", 3, None, 2, 8, [(0, 0)], False, None,
             "us3_pp", [0, 1], 32, 25000, False, lambda i, s: 0, 144, 60.0),
            ("us3_pp_f2_r9", "struct", "us", 3, None, 2, 9, [(0, 0)], True, "us3_pp_f2_r8",
             "us3_pp", [0, 1], 32, 25000, False, lambda i, s: 4 if i < 10 else 3, 142, 65.0),
        ],
    )

    # Thm 7: sk3 = 11 over F_2/Z
    add_sat_theorem(
        "thm7_sk3_f2_eq_11",
        "Exact Z/F_2 closure: R_Z(sk3) = R_{F_2}(sk3) = 11 via full congruence GL_3(F_2) (|G|=168, 10 2-level branches)",
        [
            ("sk3_f2_r9", "struct", "sk", 3, None, 2, 9, [], False, None,
             "structured_gl", [0], 32, 8192, False, lambda i, s: 0, 140, 60.0),
            ("sk3_f2_r10", "struct", "sk", 3, None, 2, 10, [], True, "sk3_f2_r9",
             "structured_gl", [0], 32, 8192, False, lambda i, s: 4, 155, 65.0),
        ],
    )

    # Thm 8: st3 = wt3 = 11 over F_2/Z + 2nd char-2 separation (11 > 10 >= R_Q(st3))
    add_sat_theorem(
        "thm8_st3_wt3_f2_eq_11",
        "Exact Z/F_2 closure & n=3 char-2 separation #2: R_Z(st3) = R_{F_2}(st3) = 11 > 10 >= R_Q(st3) and R_Z(wt3) = 11",
        [
            ("st3_pp_f2_r7", "struct", "st", 3, None, 2, 7, [(1, 5), (0, 0)], False, None,
             "auto", [], 0, 4096, False, lambda i, s: 0, 139, 45.0),
            ("st3_p_f2_r9", "struct", "st", 3, None, 2, 9, [(1, 5)], True, "st3_pp_f2_r7",
             "auto", [], 0, 4096, False, lambda i, s: 4 if i < 8 else (3 if i < 14 else 0), 160, 65.0),
        ],
    )

    # Thm 9: kt4 >= 12 over F_2 (1st beyond-peeling n=4 SAT/LRAT bound!)
    add_sat_theorem(
        "thm9_kt4_f2_ge_12",
        "First beyond-peeling n=4 SAT/LRAT lower bound: R_{F_2}(kt4) >= 12 via depth-2 core kt4_d2 (4x5x8, |G|=1024)",
        [
            ("kt4_d2_f2_r8", "struct", "kt", 4, None, 2, 8, [(0, 0), (0, 2)], False, None,
             "auto", [], 0, 4096, True, lambda i, s: 0, 149, 45.0),
            ("kt4_d2_f2_r9", "struct", "kt", 4, None, 2, 9, [(0, 0), (0, 2)], True, "kt4_d2_f2_r8",
             "auto", [], 0, 4096, True, lambda i, s: 4 if i == 0 else 0, 147, 60.0),
        ],
    )

    return theorems_meta, probs_meta, all_jobs


def pack_theorem_tar(tid: str, tmeta: dict, probs_meta: Dict[str, dict], bundle_dir: Path) -> None:
    """Pack all compressed `.cnf.zst` and `.lrat.zst` files of theorem `tid` into one `proofs.tar` + `spec.json`."""
    tdir = bundle_dir / "theorems" / tid
    stage_dir = Path(tmeta["stage_dir"])
    tar_path = tdir / "proofs.tar"
    files = sorted(stage_dir.iterdir())
    with tarfile.open(tar_path, "w") as tf:
        for f in files:
            tf.add(f, arcname=f.name)
    shutil.rmtree(stage_dir)

    spec_payload = {
        "theorem_id": tid,
        "kind": "sat_lrat",
        "statement": tmeta["statement"],
        "lrat_format": "ascii",
        "compression": "zstd-9",
        "archive_file": "proofs.tar",
        "archive_bytes": tar_path.stat().st_size,
        "archive_sha256": sha256_file(tar_path),
        "problems": [probs_meta[pid] for pid in tmeta["prob_ids"]],
    }
    (tdir / "spec.json").write_text(json.dumps(spec_payload, indent=2))
    tmeta["archive_bytes"] = tar_path.stat().st_size
    tmeta["status"] = "EXPORTED"


def write_bundle_readme(bundle_dir: Path, manifest: dict) -> None:
    readme = f"""# Machina Mundi — Replayable LRAT Proof Bundle for Structured Matrix Multiplication Lower Bounds (n = 2, 3, 4)

**Author:** Andrzej Marszałek (Independent Researcher, ORCID [0009-0006-6148-2965](https://orcid.org/0009-0006-6148-2965))  
**License:** CC0 1.0 Universal (Public Domain)  
**Repository:** [https://github.com/hipotures/machina-mundi](https://github.com/hipotures/machina-mundi) (concept DOI `10.5281/zenodo.24588312`)  
**Generated:** {manifest['generated_utc']}  
**LRAT Format & Compression:** ASCII LRAT (`cadical 3.1.0 --lrat --binary=false --modelalllits=true`), verified by `lrat-check` (from `drat-trim`), compressed with `zstd -9` inside per-theorem `proofs.tar` containers.

## Contents

- `bundle_manifest.json` — Complete catalog of all {len(manifest['theorems'])} exported theorem groups, conflict counts, timings, and sizes.
- `SHA256SUMS` — Cryptographic checksums for 100% of files in this archive.
- `verify_bundle.py` + `lib/` — Standalone zero-trust verifier (Python 3 standard library only + `lrat-check` + `zstd`).
- `witnesses/` — Verified exact bilinear rank decompositions (characteristic-2 drops, characteristic-2 separation upper bounds, and depth-2 core pinning witnesses).
- `theorems/<theorem_id>/spec.json` — Complete mathematical specification: tensor definition, verified Winograd corner peeling chain, verified `Aut(T)` symmetry generators, orbit representatives, and cube-partition trees.
- `theorems/<theorem_id>/proofs.tar` — Compressed `.cnf.zst` and `.lrat.zst` proof artifacts for every UNSAT leaf and every `march_cu` cube-exhaustiveness refutation.

## Independent Zero-Trust Verification

To verify the entire archive from scratch (all 6 independent checks: `SHA256SUMS`, tensor + peeling verification, `Aut(T)` generator & 100% orbit coverage verification, fresh CNF re-emission hash match, `lrat-check` on every leaf & cube refutation, and exact witness verification):

```bash
python3 verify_bundle.py --workers 16 --lrat-check /path/to/lrat-check
```

For a fast smoke test on a single theorem (e.g., the n = 4 bound `kt4 >= 12`):

```bash
python3 verify_bundle.py --workers 4 --only thm9_kt4_f2_ge_12 --lrat-check /path/to/lrat-check
```
"""
    (bundle_dir / "README.md").write_text(readme)


def main() -> None:
    parser = argparse.ArgumentParser(description="Deterministic Zenodo LRAT Proof Bundle Exporter")
    parser.add_argument("--out", type=Path, default=REPO_ROOT / "work/zenodo_bundle", help="Output bundle directory")
    parser.add_argument("--compact-out", type=Path, default=None, help="Optional compact metadata mirror (without proofs.tar)")
    parser.add_argument("--workers", type=int, default=16, help="Number of parallel workers")
    parser.add_argument("--only", nargs="*", default=None, help="Optional list of theorem IDs to export")
    args = parser.parse_args()

    t0 = time.time()
    bundle_dir: Path = args.out.resolve()
    if args.only is None and bundle_dir.exists():
        shutil.rmtree(bundle_dir)
    bundle_dir.mkdir(parents=True, exist_ok=True)
    tmp_dir = REPO_ROOT / "work/scratch/run011_export_tmp"
    tmp_dir.mkdir(parents=True, exist_ok=True)

    # Copy standalone library + verifier into bundle
    lib_dir = bundle_dir / "lib"
    lib_dir.mkdir(exist_ok=True)
    for fn in ("structured_tensors.py", "peeling.py", "sat_tensor_rank.py"):
        shutil.copy2(REPO_ROOT / "code" / fn, lib_dir / fn)
    verifier_src = REPO_ROOT / "tools/verify_proof_bundle.py"
    if verifier_src.exists():
        shutil.copy2(verifier_src, bundle_dir / "verify_bundle.py")

    print("Step 1: Exporting & verifying headline witnesses...")
    witnesses_manifest = export_verified_witnesses(bundle_dir / "witnesses")
    print(f"  Verified {len(witnesses_manifest)} witnesses in {time.time()-t0:.2f}s.")

    only_set: Optional[set] = None
    if args.only:
        only_set = set()
        for tok in args.only:
            for item in tok.split(","):
                item = item.strip()
                if item:
                    only_set.add(item)
    print(f"Step 2: Building specs & cubing SAT/LRAT theorem groups (only={args.only})...")
    theorems_meta, probs_meta, queue = register_all_theorems(only_set, bundle_dir, tmp_dir)
    queue.sort(key=lambda x: (-int(x["priority"]), x["theorem_id"], x["branch_tag"]))
    print(f"  Prepared {len(queue)} initial SAT/LRAT jobs across {len(theorems_meta)} theorem groups in {time.time()-t0:.2f}s:")
    for tid, tm in theorems_meta.items():
        if tm["kind"] == "sat_lrat":
            print(f"    {tid:28s}: {len(tm['prob_ids']):2d} problems | {tm['jobs_queued']:4d} initial jobs")
        else:
            print(f"    {tid:28s}: {tm['n_cases']} algebraic/peeling certificates")

    t_q0 = time.time()
    total_cpu = 0.0
    in_flight: Dict[object, dict] = {}
    q_idx = 0
    recube_queue: List[dict] = []

    with ProcessPoolExecutor(max_workers=args.workers) as ex:
        def next_job() -> Optional[dict]:
            nonlocal q_idx
            if recube_queue:
                recube_queue.sort(key=lambda x: (-int(x["priority"]), -int(x["rec_level"]), x["branch_tag"]))
                return recube_queue.pop(0)
            if q_idx < len(queue):
                j = queue[q_idx]
                q_idx += 1
                return j
            return None

        def fill_pool() -> None:
            while len(in_flight) < args.workers:
                j = next_job()
                if j is None:
                    break
                in_flight[ex.submit(export_solve_worker, j)] = j

        fill_pool()
        last_log = time.time()

        while in_flight:
            for fut in as_completed(list(in_flight.keys())):
                task = in_flight.pop(fut)
                res = fut.result()
                tid = res["theorem_id"]
                pid = res["prob_id"]
                tm = theorems_meta[tid]
                tm["jobs_done"] += 1
                cpu = float(res.get("job_cpu_sec", 0.0))
                tm["total_cpu_sec"] = round(tm["total_cpu_sec"] + cpu, 3)
                total_cpu += cpu

                if res["status"] == "UNSAT":
                    assert res.get("lrat_verified")
                    tm["jobs_unsat"] += 1
                    tm["total_conflicts"] += int(res["conflicts"])
                    tm["total_solve_sec"] = round(tm["total_solve_sec"] + float(res["solve_sec"]), 3)
                    tm["total_chk_sec"] = round(tm["total_chk_sec"] + float(res["lrat_check_sec"]), 3)
                    tm["total_raw_lrat_bytes"] += int(res["raw_lrat_bytes"])
                    tm["total_zst_bytes"] += int(res["cnf_zst_bytes"]) + int(res["lrat_zst_bytes"])
                    probs_meta[pid]["verified_nodes"].append({
                        "branch_id": res["branch_id"],
                        "branch_tag": res["branch_tag"],
                        "parent_tag": res["parent_tag"],
                        "is_refutation": res["is_refutation"],
                        "rec_level": res["rec_level"],
                        "cube_lits": res["cube_lits"],
                        "refute_cubes": res["refute_cubes"],
                        "conflicts": res["conflicts"],
                        "cnf_raw_sha256": res["cnf_raw_sha256"],
                        "lrat_raw_sha256": res["lrat_raw_sha256"],
                        "cnf_zst_bytes": res["cnf_zst_bytes"],
                        "lrat_zst_bytes": res["lrat_zst_bytes"],
                    })
                    if tm["jobs_unsat"] + tm["jobs_recubed"] == tm["jobs_queued"]:
                        pack_theorem_tar(tid, tm, probs_meta, bundle_dir)
                        print(
                            f"  *** [EXPORTED & PACKED] {tid}: {tm['jobs_unsat']} leaves+refs | "
                            f"conf={tm['total_conflicts']:,} | tar={tm['archive_bytes']/1e6:.2f} MB | "
                            f"CPU={tm['total_cpu_sec']:.1f}s ***"
                        )
                elif res["status"] == "TIMEOUT":
                    rec_lvl = int(task.get("rec_level", 0))
                    assert not task.get("is_refutation", False), f"Refutation timed out on {task['branch_tag']}!"
                    assert rec_lvl < 6, f"Hit rec_level=6 timeout on {task['branch_tag']}!"
                    tm["jobs_recubed"] += 1
                    children = _cube_task_to_jobs(
                        base_task=task,
                        cube_depth=4 if rec_lvl == 0 else 3,
                        rec_level=rec_lvl + 1,
                        timeout_sec=75.0 if rec_lvl < 3 else 120.0,
                        priority=int(task["priority"]) + 3,
                        tmp_dir=tmp_dir,
                        parent_lits=list(task.get("cube_lits") or []),
                    )
                    for c in children:
                        c["stage_dir"] = task["stage_dir"]
                    tm["jobs_queued"] += len(children)
                    recube_queue.extend(children)
                else:
                    raise RuntimeError(f"Unexpected solver status on {res['branch_tag']}: {res}")

                if time.time() - last_log >= 30.0:
                    el = time.time() - t_q0
                    ep = total_cpu / el if el > 0 else 0.0
                    parts = []
                    for k, v in theorems_meta.items():
                        if v["kind"] != "sat_lrat":
                            continue
                        et = v["jobs_queued"] - v["jobs_recubed"]
                        st = "DONE" if v.get("status") == "EXPORTED" else f"{v['jobs_unsat']}/{et}"
                        parts.append(f"{k.split('_')[0]}:{st}")
                    print(f"  [t={el:5.0f}s eff={ep:5.2f}/{args.workers}] " + " | ".join(parts))
                    last_log = time.time()

                fill_pool()
                break

    q_wall = round(time.time() - t_q0, 3)
    eff_par = round(total_cpu / q_wall, 2) if q_wall > 0 else 0.0
    shutil.rmtree(tmp_dir, ignore_errors=True)

    # Finalize bundle_manifest.json, README.md, and SHA256SUMS
    manifest_theorems = {}
    for tid, tm in theorems_meta.items():
        manifest_theorems[tid] = {k: v for k, v in tm.items() if k != "stage_dir"}

    manifest = {
        "generated_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "lrat_format": "ascii",
        "compression": "zstd-9",
        "workers": args.workers,
        "export_queue_wall_sec": q_wall,
        "export_total_cpu_sec": round(total_cpu, 3),
        "effective_parallelism": eff_par,
        "witnesses": witnesses_manifest,
        "theorems": manifest_theorems,
    }
    (bundle_dir / "bundle_manifest.json").write_text(json.dumps(manifest, indent=2))
    write_bundle_readme(bundle_dir, manifest)

    # Write SHA256SUMS for 100% of files in bundle_dir (excluding SHA256SUMS itself)
    sha_lines = []
    total_bundle_bytes = 0
    for p in sorted(bundle_dir.rglob("*")):
        if p.is_file() and p.name != "SHA256SUMS":
            rel = p.relative_to(bundle_dir).as_posix()
            sha_lines.append(f"{sha256_file(p)}  {rel}")
            total_bundle_bytes += p.stat().st_size
    (bundle_dir / "SHA256SUMS").write_text("\n".join(sha_lines) + "\n")

    # Optional compact Git-ready metadata mirror (for machina-mundi/results/<slug>/data/)
    if args.compact_out is not None:
        cdir: Path = args.compact_out.resolve()
        if cdir.exists():
            shutil.rmtree(cdir)
        cdir.mkdir(parents=True, exist_ok=True)
        shutil.copy2(bundle_dir / "bundle_manifest.json", cdir / "bundle_manifest.json")
        shutil.copy2(bundle_dir / "SHA256SUMS", cdir / "ZENODO_SHA256SUMS")
        shutil.copytree(bundle_dir / "witnesses", cdir / "witnesses")
        specs_dir = cdir / "specs"
        specs_dir.mkdir(exist_ok=True)
        for tid in theorems_meta:
            sp_src = bundle_dir / "theorems" / tid / "spec.json"
            if sp_src.exists():
                shutil.copy2(sp_src, specs_dir / f"{tid}.json")
        c_sha_lines = []
        for p in sorted(cdir.rglob("*")):
            if p.is_file() and p.name != "SHA256SUMS":
                c_sha_lines.append(f"{sha256_file(p)}  {p.relative_to(cdir).as_posix()}")
        (cdir / "SHA256SUMS").write_text("\n".join(c_sha_lines) + "\n")

    print("\n=== EXPORT COMPLETE ===")
    print(f"Bundle dir: {bundle_dir} | Total size: {total_bundle_bytes/1e9:.3f} GB ({len(sha_lines)} files)")
    print(f"Queue Wall: {q_wall}s | Total CPU: {total_cpu:.1f}s | Effective Parallelism: {eff_par:.2f}/{args.workers}")


if __name__ == "__main__":
    main()
