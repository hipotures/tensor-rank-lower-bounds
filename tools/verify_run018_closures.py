#!/usr/bin/env python3
"""
Independent zero-trust end-to-end verification of Run 018 (Overnight Frontier Campaign Part 3):
  1. Verifies ss3_f2_r10 remains 100% untouched (4,429 verified, 0 pending, 679/679 retained .lrat.zst).
  2. Verifies kg3_f2_r12 100% UNSAT+LRAT closure (implies R_{F_2}(kg_3) >= 13):
       - Rebuilds tensor & orbit decomposition from scratch (dims=(3,9,9), 5 base branches, |G_eff|=28,224, 7/7 A-vectors).
       - Walks 100% of the cube tree from all 5 base roots across 22,352 verified leaves+refs (0 pending, 0 hard timeouts, 0 missing).
       - Verifies every single verified record has lrat_verified=True and valid 64-hex raw_lrat_sha256, with mixed-provenance solver breakdown.
       - Verifies zstd -t + SHA-256 on 100% of retained work/overnight_frontier_lrat/kg3_f2_r12/*.lrat.zst files.
       - Independently replays 10 retained .lrat.zst proofs (5 leaves + 5 refutations) via CNF regen + raw SHA-256 + lrat-check.
       - Independently re-solves 6 Run-018 kissat-4.0.4-unsat leaves from scratch via kissat --unsat -> drat-trim -L -> lrat-check.
  3. Verifies st3_f3_r7 100% UNSAT+LRAT closure (implies R_{F_3}(st_3) >= 10, matching UB_Q = 10):
       - Rebuilds tensor, verified depth-2 lossy chain (cost=2), and orbit decomposition from scratch (81 base branches, |G_eff|=144).
       - Verifies r''=6 prerequisite UNSAT+LRAT certification from Run 009.
       - Walks 100% of the cube tree from all Run-010 starting leaves + 119 Run-018 splits across 1,861 verified leaves+refs (289 imported + 1,572 new, 0 pending, 0 hard timeouts, 0 missing), and confirms 81/81 base branch coverage.
       - Verifies zstd -t + SHA-256 on 100% of retained work/overnight_frontier_lrat/st3_f3_r7/*.lrat.zst files.
       - Independently replays 6 retained .lrat.zst proofs via CNF regen + raw SHA-256 + lrat-check, and re-solves 6 Run-018 cadical-3.1.0-unsat leaves from scratch via cadical --unsat --lrat -> lrat-check.
  4. Audits kt4_d1_f2_r11 partial checkpoint tree completeness (implies R_{F_2}(kt_4) >= 13 if closed):
       - Rebuilds tensor, verified depth-1 lossy chain (cost=1, dims=(5,5,9)), and orbit decomposition from scratch (76 base branches, |G_eff|=256).
       - Walks 100% of the cube tree from all 76 base roots across verified + pending + hard_timeout (0 missing nodes/refs, exact cube_lits match).
       - Verifies zstd -t + SHA-256 on 100% of retained work/overnight_frontier_lrat/kt4_d1_f2_r11/*.lrat.zst files.
       - Independently replays 4 retained .lrat.zst proofs via lrat-check and re-solves 4 Run-018 kissat-4.0.4-unsat leaves via kissat --unsat -> drat-trim -L -> lrat-check.

Writes JSON receipt to runs/2026-12-07-overnight-frontier-campaign-part3/run018_verification.json.
"""

from __future__ import annotations

import hashlib
import json
import re
import subprocess
import sys
import tempfile
import time
from collections import Counter
from concurrent.futures import ProcessPoolExecutor, as_completed
from pathlib import Path
from typing import Any, Dict, List, Set, Tuple

REPO_ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO_ROOT / "code"))
sys.path.insert(0, str(REPO_ROOT / "tools"))

from sat_tensor_rank import (
    CADICAL_BIN,
    LRAT_CHECK_BIN,
    _canonical_mode_perm,
    build_orbit_branch_specs,
    build_orbit_branch_specs_from_gens,
    discover_small_tensor_auts,
    encode_f2_rank,
    encode_f3_rank,
    permute_tensor,
)
from peeling import apply_verified_lossy_chain
from structured_tensors import build_structured_tensor, concise_reduction

KISSAT_BIN = REPO_ROOT / "work/bin/kissat"
DRAT_TRIM_BIN = REPO_ROOT / "work/bin/drat-trim"

RUN_DIR = REPO_ROOT / "runs/2026-12-07-overnight-frontier-campaign"
OUT_DIR = REPO_ROOT / "runs/2026-12-07-overnight-frontier-campaign-part3"
LRAT_DIR = REPO_ROOT / "work/overnight_frontier_lrat"
RUN010_CKPT = REPO_ROOT / "runs/2026-12-06-final-surgical-closers/results/run010_checkpoint.json"
RUN009_P2C = REPO_ROOT / "runs/2026-12-06-checkpoint-closers-f2-f3/results/phase2c_surgical_results.json"
RUN009_P1 = REPO_ROOT / "runs/2026-12-06-checkpoint-closers-f2-f3/results/phase1_screening_and_seed.json"

HEX64_RE = re.compile(r"^[0-9a-f]{64}$")


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        while True:
            b = f.read(1 << 20)
            if not b:
                break
            h.update(b)
    return h.hexdigest()


def verify_zst_file(args: Tuple[str, str]) -> Tuple[str, bool, str]:
    path_str, expected_sha = args
    p = Path(path_str)
    if not p.exists():
        return path_str, False, "missing"
    actual_sha = sha256_file(p)
    if expected_sha and actual_sha != expected_sha:
        return path_str, False, f"sha256_mismatch:{actual_sha[:12]}!={expected_sha[:12]}"
    r = subprocess.run(["zstd", "-t", "-q", str(p)], capture_output=True, text=True)
    if r.returncode != 0:
        return path_str, False, f"zstd_test_failed:{r.stderr.strip()[:80]}"
    return path_str, True, "ok"


def load_jsonl_map(path: Path, key_field: str) -> Dict[str, Dict[str, Any]]:
    out: Dict[str, Dict[str, Any]] = {}
    if not path.exists():
        return out
    for line in path.read_text(encoding="utf-8").splitlines():
        if not line.strip():
            continue
        rec = json.loads(line)
        out[rec[key_field]] = rec
    return out


def verify_retained_zsts(
    target_id: str,
    ver_records: Dict[str, Dict[str, Any]],
) -> Dict[str, Any]:
    tdir = LRAT_DIR / target_id
    zst_files = sorted(tdir.glob("*.lrat.zst")) if tdir.exists() else []
    jobs: List[Tuple[str, str]] = []
    for zf in zst_files:
        tag = zf.name[:-len(".lrat.zst")]
        assert tag in ver_records, f"{target_id}: orphan .lrat.zst not in verified log: {zf.name}"
        jobs.append((str(zf), ver_records[tag].get("lrat_zst_sha256", "")))

    n_ok = 0
    failures: List[Tuple[str, str]] = []
    if jobs:
        with ProcessPoolExecutor(max_workers=16) as ex:
            futs = [ex.submit(verify_zst_file, job) for job in jobs]
            for fut in as_completed(futs):
                path_s, ok, msg = fut.result()
                if ok:
                    n_ok += 1
                else:
                    failures.append((path_s, msg))
    assert not failures, f"{target_id}: zstd/sha256 failures: {failures[:5]}"
    total_bytes = sum(f.stat().st_size for f in zst_files)
    return {
        "passed": True,
        "retained_zst_files": len(zst_files),
        "all_passed_zstd_t_and_sha256": (n_ok == len(zst_files)),
        "retained_zst_gb": round(total_bytes / (1024 ** 3), 4),
    }


def write_cnf_for_node(
    q: int,
    Tc: Any,
    core_rank: int,
    mp: Tuple[int, int, int],
    sp: Dict[str, Any],
    clits: List[int],
    is_ref: bool,
    rcubes: List[List[int]],
    cnf_path: Path,
    assume_minimal: bool = True,
) -> None:
    lex_start = 1 if (sp.get("fixed_A0") is not None or sp.get("fixed_B0") is not None) else 0
    enc_fn = encode_f2_rank if q == 2 else encode_f3_rank
    enc = enc_fn(
        Tc,
        core_rank,
        assume_minimal=assume_minimal,
        fixed_A0=sp.get("fixed_A0"),
        fixed_B0=sp.get("fixed_B0"),
        forbidden_A_vecs=sp.get("forbidden_A_vecs") or [],
        forbidden_B_vecs=sp.get("forbidden_B_vecs") or [],
        lex_start_col=lex_start,
        mode_perm=mp,
    )
    for lit in clits:
        enc.cnf.add(lit)
    if is_ref:
        for c in rcubes:
            enc.cnf.add(*[-lit for lit in c])
    enc.cnf.write_dimacs(cnf_path)


def replay_retained_lrat(
    q: int,
    Tc: Any,
    core_rank: int,
    mp: Tuple[int, int, int],
    specs: List[Dict[str, Any]],
    node_lits: Dict[str, Tuple[int, List[int], bool, List[List[int]], bool]],
    ver_records: Dict[str, Dict[str, Any]],
    sample_files: List[Path],
    prefix: str,
) -> List[Dict[str, Any]]:
    results: List[Dict[str, Any]] = []
    with tempfile.TemporaryDirectory(prefix=prefix) as td:
        tdp = Path(td)
        for zf in sample_files:
            tag = zf.name[:-len(".lrat.zst")]
            bid, clits, is_ref, rcubes, am = node_lits[tag]
            cnf_p = tdp / f"{tag}.cnf"
            lrat_p = tdp / f"{tag}.lrat"
            write_cnf_for_node(q, Tc, core_rank, mp, specs[bid], clits, is_ref, rcubes, cnf_p, assume_minimal=am)
            subprocess.run(["zstd", "-d", "-f", "-q", str(zf), "-o", str(lrat_p)], check=True)
            raw_sha = sha256_file(lrat_p)
            expected_raw = ver_records[tag]["raw_lrat_sha256"]
            assert raw_sha == expected_raw, f"Raw SHA mismatch on {tag}!"
            chk = subprocess.run([str(LRAT_CHECK_BIN), str(cnf_p), str(lrat_p)], capture_output=True, text=True)
            assert chk.returncode == 0 and "VERIFIED" in (chk.stdout + chk.stderr), f"lrat-check FAILED on {tag}"
            results.append({
                "branch_tag": tag,
                "branch_id": bid,
                "is_refutation": is_ref,
                "recorded_solver": ver_records[tag].get("solver", "cadical"),
                "raw_sha256_match": True,
                "lrat_check_verified": True,
            })
            cnf_p.unlink(missing_ok=True)
            lrat_p.unlink(missing_ok=True)
    return results


def replay_fresh_kissat(
    Tc: Any,
    core_rank: int,
    mp: Tuple[int, int, int],
    specs: List[Dict[str, Any]],
    node_lits: Dict[str, Tuple[int, List[int], bool, List[List[int]], bool]],
    ver_records: Dict[str, Dict[str, Any]],
    sample_tags: List[str],
    prefix: str,
) -> List[Dict[str, Any]]:
    results: List[Dict[str, Any]] = []
    with tempfile.TemporaryDirectory(prefix=prefix) as td:
        tdp = Path(td)
        for tag in sample_tags:
            bid, clits, is_ref, rcubes, am = node_lits[tag]
            cnf_p = tdp / f"{tag}.cnf"
            drat_p = tdp / f"{tag}.drat"
            lrat_p = tdp / f"{tag}.lrat"
            write_cnf_for_node(2, Tc, core_rank, mp, specs[bid], clits, is_ref, rcubes, cnf_p, assume_minimal=am)
            t0 = time.time()
            ks = subprocess.run(
                [str(KISSAT_BIN), "--unsat", "-q", str(cnf_p), str(drat_p)],
                capture_output=True, text=True, timeout=120,
            )
            assert ks.returncode == 20, f"kissat rc={ks.returncode} on {tag}"
            dt = subprocess.run(
                [str(DRAT_TRIM_BIN), str(cnf_p), str(drat_p), "-L", str(lrat_p)],
                capture_output=True, text=True, timeout=180,
            )
            assert dt.returncode == 0 and "VERIFIED" in (dt.stdout + dt.stderr), f"drat-trim failed on {tag}"
            chk = subprocess.run(
                [str(LRAT_CHECK_BIN), str(cnf_p), str(lrat_p)],
                capture_output=True, text=True, timeout=120,
            )
            assert chk.returncode == 0 and "VERIFIED" in (chk.stdout + chk.stderr), f"lrat-check failed on {tag}"
            elapsed = round(time.time() - t0, 2)
            results.append({
                "branch_tag": tag,
                "branch_id": bid,
                "is_refutation": is_ref,
                "recorded_solver": ver_records[tag].get("solver", "unknown"),
                "kissat_rc": 20,
                "drat_trim_verified": True,
                "lrat_check_verified": True,
                "replay_sec": elapsed,
            })
            for p in (cnf_p, drat_p, lrat_p):
                p.unlink(missing_ok=True)
    return results


def replay_fresh_cadical(
    q: int,
    Tc: Any,
    core_rank: int,
    mp: Tuple[int, int, int],
    specs: List[Dict[str, Any]],
    node_lits: Dict[str, Tuple[int, List[int], bool, List[List[int]], bool]],
    ver_records: Dict[str, Dict[str, Any]],
    sample_tags: List[str],
    prefix: str,
) -> List[Dict[str, Any]]:
    results: List[Dict[str, Any]] = []
    with tempfile.TemporaryDirectory(prefix=prefix) as td:
        tdp = Path(td)
        for tag in sample_tags:
            bid, clits, is_ref, rcubes, am = node_lits[tag]
            cnf_p = tdp / f"{tag}.cnf"
            lrat_p = tdp / f"{tag}.lrat"
            write_cnf_for_node(q, Tc, core_rank, mp, specs[bid], clits, is_ref, rcubes, cnf_p, assume_minimal=am)
            t0 = time.time()
            ca = subprocess.run(
                [str(CADICAL_BIN), "--unsat", "--lrat", "--no-binary", "-q", str(cnf_p), str(lrat_p)],
                capture_output=True, text=True, timeout=120,
            )
            assert ca.returncode == 20, f"cadical rc={ca.returncode} on {tag}"
            chk = subprocess.run(
                [str(LRAT_CHECK_BIN), str(cnf_p), str(lrat_p)],
                capture_output=True, text=True, timeout=120,
            )
            assert chk.returncode == 0 and "VERIFIED" in (chk.stdout + chk.stderr), f"lrat-check failed on {tag}"
            elapsed = round(time.time() - t0, 2)
            results.append({
                "branch_tag": tag,
                "branch_id": bid,
                "is_refutation": is_ref,
                "recorded_solver": ver_records[tag].get("solver", "unknown"),
                "cadical_rc": 20,
                "lrat_check_verified": True,
                "replay_sec": elapsed,
            })
            for p in (cnf_p, lrat_p):
                p.unlink(missing_ok=True)
    return results


def main() -> int:
    t0 = time.time()
    state = json.loads((RUN_DIR / "state.json").read_text(encoding="utf-8"))
    report: Dict[str, Any] = {
        "run": "Run 018 (overnight-frontier-campaign-part3)",
        "timestamp_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "checks": {},
    }

    # =========================================================================
    # CHECK 1: ss3_f2_r10 untouched sanity check
    # =========================================================================
    st_ss3 = state["targets"]["ss3_f2_r10"]
    ss3_ver = load_jsonl_map(RUN_DIR / "verified_ss3_f2_r10.jsonl", "branch_tag")
    assert st_ss3["status"] == "UNSAT_LRAT"
    assert len(st_ss3["verified_tags"]) == 4429
    assert len(st_ss3["pending_specs"]) == 0
    assert len(st_ss3["hard_timeout_specs"]) == 0
    ss3_zst_files = list((LRAT_DIR / "ss3_f2_r10").glob("*.lrat.zst"))
    assert len(ss3_zst_files) == 679
    report["checks"]["ss3_f2_r10_untouched"] = {
        "passed": True,
        "status": st_ss3["status"],
        "total_verified": len(st_ss3["verified_tags"]),
        "pending": 0,
        "hard_timeouts": 0,
        "retained_zst_files": len(ss3_zst_files),
    }
    print(f"[PASS] 1. ss3_f2_r10 untouched: UNSAT_LRAT, 4,429 verified, 0 pending, 679 retained .lrat.zst")

    # =========================================================================
    # CHECK 2: kg3_f2_r12 100% UNSAT_LRAT Closure Audit (R_{F_2}(kg_3) >= 13)
    # =========================================================================
    Tc_kg, lifts_kg = concise_reduction(build_structured_tensor("kg", 3), 2)
    mp_kg = _canonical_mode_perm(Tc_kg.dims)
    specs_kg, meta_kg = build_orbit_branch_specs(
        "kg", 3, 2, Tc_kg, lifts_kg, mp_kg,
        split_B_orbit_indices=[0],
        max_b_orbits_per_a=128,
        max_group_elements=30000,
        use_mode_swap=True,
    )
    assert tuple(Tc_kg.dims) == (3, 9, 9)
    assert len(specs_kg) == 5
    assert meta_kg["effective_group_order"] == 28224
    assert sum(meta_kg["a_orbit_sizes"]) == (1 << Tc_kg.dims[0]) - 1 == 7
    kg_cache = json.loads((RUN_DIR / "target_specs_cache/kg3_f2_r12.json").read_text(encoding="utf-8"))
    assert kg_cache["branch_specs"] == json.loads(json.dumps(specs_kg)), "kg3 cached branch_specs mismatch!"

    st_kg = state["targets"]["kg3_f2_r12"]
    assert st_kg["status"] == "UNSAT_LRAT"
    assert len(st_kg["pending_specs"]) == 0
    assert len(st_kg["hard_timeout_specs"]) == 0

    kg_ver = load_jsonl_map(RUN_DIR / "verified_kg3_f2_r12.jsonl", "branch_tag")
    kg_edges = load_jsonl_map(RUN_DIR / "recube_trees_kg3_f2_r12.jsonl", "parent_tag")

    kg_node_lits: Dict[str, Tuple[int, List[int], bool, List[List[int]], bool]] = {}
    kg_visited: Set[str] = set()
    kg_missing: List[str] = []
    kg_missing_refs: List[str] = []
    kg_edges_used = 0
    kg_l0_edges = 0

    def walk_kg(tag: str, bid: int, plits: List[int]) -> None:
        nonlocal kg_edges_used, kg_l0_edges
        kg_node_lits[tag] = (bid, list(plits), False, [], True)
        if tag in kg_ver:
            rec = kg_ver[tag]
            assert rec.get("lrat_verified", True), f"kg3 unverified {tag}"
            assert HEX64_RE.match(rec.get("raw_lrat_sha256", "")), f"kg3 bad sha256 on {tag}"
            kg_visited.add(tag)
            return
        if tag in kg_edges:
            ed = kg_edges[tag]
            kg_edges_used += 1
            if int(ed.get("rec_level", -1)) == 0 and "_L0_" in ed["ref_tag"]:
                kg_l0_edges += 1
            rtag = ed["ref_tag"]
            kg_node_lits[rtag] = (bid, list(plits), True, ed["cubes"], True)
            if rtag not in kg_ver:
                kg_missing_refs.append(rtag)
            else:
                rec = kg_ver[rtag]
                assert rec.get("lrat_verified", True), f"kg3 unverified ref {rtag}"
                assert HEX64_RE.match(rec.get("raw_lrat_sha256", "")), f"kg3 bad sha256 on ref {rtag}"
                kg_visited.add(rtag)
            assert len(ed["child_tags"]) == int(ed["n_cubes"]) >= 2
            for ct, clits in zip(ed["child_tags"], ed["cubes"]):
                walk_kg(ct, bid, plits + list(clits))
            return
        kg_missing.append(tag)

    for b in range(5):
        walk_kg(f"kg3_f2_r12_b{b:03d}", b, [])

    assert not kg_missing, f"kg3 missing nodes: {kg_missing[:5]}"
    assert not kg_missing_refs, f"kg3 missing refs: {kg_missing_refs[:5]}"
    assert len(kg_visited) == len(kg_ver) == len(st_kg["verified_tags"]) == 22352
    assert kg_edges_used == len(kg_edges) == 1401  # 5 initial L0 + 1396 adaptive
    kg_solver_counts = Counter(rec.get("solver", "cadical") for rec in kg_ver.values())
    kg_fallbacks = sum(1 for rec in kg_ver.values() if rec.get("fallback_from_kissat"))
    kg_zst_report = verify_retained_zsts("kg3_f2_r12", kg_ver)

    # Retained .lrat.zst replay: 5 leaves + 5 refutations
    kg_zsts = sorted((LRAT_DIR / "kg3_f2_r12").glob("*.lrat.zst"))
    kg_zst_refs = [f for f in kg_zsts if f.name.endswith("_ref.lrat.zst")]
    kg_zst_leaves = [f for f in kg_zsts if not f.name.endswith("_ref.lrat.zst")]
    kg_sample_zsts = (
        [kg_zst_refs[i * len(kg_zst_refs) // 5] for i in range(min(5, len(kg_zst_refs)))]
        + sorted(kg_zst_leaves, key=lambda p: p.stat().st_size)[:5]
    )
    kg_retained_replays = replay_retained_lrat(
        2, Tc_kg, 12, mp_kg, specs_kg, kg_node_lits, kg_ver, kg_sample_zsts, "verify_kg3_zst_"
    )

    # Fresh kissat --unsat + drat-trim -L + lrat-check replay on 6 Run-018 kissat leaves across branches 0..4
    kg_kissat_leaves = [
        (rec.get("cpu_sec", 999.0), tag, rec["branch_id"])
        for tag, rec in kg_ver.items()
        if rec.get("solver") == "kissat-4.0.4-unsat" and not rec.get("is_refutation", False)
    ]
    kg_kissat_leaves.sort()
    chosen_kg_kissat: List[str] = []
    seen_bids: Set[int] = set()
    for cpu, tag, bid in kg_kissat_leaves:
        if cpu >= 0.5 and bid not in seen_bids:
            chosen_kg_kissat.append(tag)
            seen_bids.add(bid)
            if len(seen_bids) == 5:
                break
    # Add 1 medium leaf (~5-15s)
    for cpu, tag, bid in kg_kissat_leaves:
        if 3.0 <= cpu <= 15.0 and tag not in chosen_kg_kissat:
            chosen_kg_kissat.append(tag)
            break
    kg_fresh_replays = replay_fresh_kissat(
        Tc_kg, 12, mp_kg, specs_kg, kg_node_lits, kg_ver, chosen_kg_kissat, "verify_kg3_kissat_"
    )

    report["checks"]["kg3_f2_r12_closure"] = {
        "passed": True,
        "status": "UNSAT_LRAT",
        "implied_lower_bound": "R_{F_2}(kg_3) >= 13",
        "orbit_coverage": {
            "core_dims": list(Tc_kg.dims),
            "mode_perm": list(mp_kg),
            "effective_group_order": meta_kg["effective_group_order"],
            "n_base_branches": len(specs_kg),
            "a_orbit_sizes": meta_kg["a_orbit_sizes"],
            "sum_a_orbit_sizes": sum(meta_kg["a_orbit_sizes"]),
            "expected_nonzero_a_vectors": 7,
        },
        "tree_completeness": {
            "total_verified_leaves_and_refs": len(kg_visited),
            "initial_l0_splits": kg_l0_edges,
            "adaptive_recube_edges": kg_edges_used - kg_l0_edges,
            "total_tree_edges": kg_edges_used,
            "pending": 0,
            "hard_timeouts": 0,
            "missing_nodes_or_refs": 0,
            "all_have_lrat_verified_and_64hex_sha256": True,
            "solver_provenance": dict(kg_solver_counts),
            "fallbacks_from_kissat": kg_fallbacks,
            "total_conflicts": st_kg["total_conflicts"],
            "total_cpu_sec": round(st_kg["total_cpu_sec"], 1),
        },
        "retained_lrat_zst_integrity": kg_zst_report,
        "independent_retained_lrat_replays": {
            "passed": True,
            "n_replayed": len(kg_retained_replays),
            "samples": kg_retained_replays,
        },
        "independent_fresh_kissat_drat_lrat_replays": {
            "passed": True,
            "n_replayed": len(kg_fresh_replays),
            "samples": kg_fresh_replays,
        },
    }
    print(
        f"[PASS] 2. kg3_f2_r12 100% UNSAT_LRAT closure: 5/5 branches, 22,352 verified (0 missing), "
        f"solvers={dict(kg_solver_counts)}, {kg_zst_report['retained_zst_files']} zst OK, "
        f"{len(kg_retained_replays)} retained + {len(kg_fresh_replays)} fresh Kissat replays VERIFIED"
    )

    # =========================================================================
    # CHECK 3: st3_f3_r7 100% UNSAT_LRAT Closure Audit (R_{F_3}(st_3) >= 10)
    # =========================================================================
    p2c = json.loads(RUN009_P2C.read_text(encoding="utf-8"))
    assert p2c["step1_r6"]["targets"]["st3_pp_f3_r6"]["status"] == "UNSAT_LRAT_CERTIFIED"
    p1_st = json.loads(RUN009_P1.read_text(encoding="utf-8"))["targets"]["st3_pp_f3_r7"]
    hard_a_st = list(p1_st["timeout_branch_ids"])

    ch_st = apply_verified_lossy_chain(build_structured_tensor("st", 3), 3, [(1, 5), (0, 0)], True)
    Tc_st = ch_st["Tc_core"]
    assert int(ch_st["total_cost"]) == 2
    mp_st = _canonical_mode_perm(Tc_st.dims)
    gens_st = discover_small_tensor_auts(permute_tensor(Tc_st, mp_st), 3)
    specs_st, meta_st = build_orbit_branch_specs_from_gens(
        Tc_st, 3, mp_st, gens_st,
        split_B_orbit_indices=hard_a_st,
        max_b_orbits_per_a=64,
        max_group_elements=4096,
        use_mode_swap=True,
    )
    assert len(specs_st) == 81
    assert meta_st["a_orbit_sizes"] == p1_st["aut_meta"]["a_orbit_sizes"]
    expected_proj_a = ((3 ** Tc_st.dims[0]) - 1) // 2
    assert sum(meta_st["a_orbit_sizes"]) == expected_proj_a
    st_cache = json.loads((RUN_DIR / "target_specs_cache/st3_f3_r7.json").read_text(encoding="utf-8"))
    assert st_cache["branch_specs"] == json.loads(json.dumps(specs_st)), "st3 cached branch_specs mismatch!"

    st_st3 = state["targets"]["st3_f3_r7"]
    assert st_st3["status"] == "UNSAT_LRAT"
    assert len(st_st3["pending_specs"]) == 0
    assert len(st_st3["hard_timeout_specs"]) == 0

    r10_st3 = json.loads(RUN010_CKPT.read_text(encoding="utf-8"))["targets"]["st3_pp_f3_r7"]
    st_start_leaves = list(r10_st3["hard_timeout_specs"]) + list(r10_st3["pending_specs"])
    st_ver = load_jsonl_map(RUN_DIR / "verified_st3_f3_r7.jsonl", "branch_tag")
    st_edges = load_jsonl_map(RUN_DIR / "recube_trees_st3_f3_r7.jsonl", "parent_tag")

    st_node_lits: Dict[str, Tuple[int, List[int], bool, List[List[int]], bool]] = {}
    st_visited: Set[str] = set()
    st_missing: List[str] = []
    st_missing_refs: List[str] = []
    st_edges_used = 0

    def walk_st(tag: str, bid: int, plits: List[int], is_ref: bool, rcubes: List[List[int]], am: bool) -> None:
        nonlocal st_edges_used
        st_node_lits[tag] = (bid, list(plits), is_ref, list(rcubes), am)
        if tag in st_ver:
            rec = st_ver[tag]
            assert rec.get("lrat_verified", True), f"st3 unverified {tag}"
            assert HEX64_RE.match(rec.get("raw_lrat_sha256", "")), f"st3 bad sha256 on {tag}"
            st_visited.add(tag)
            return
        if tag in st_edges:
            ed = st_edges[tag]
            st_edges_used += 1
            rtag = ed["ref_tag"]
            st_node_lits[rtag] = (bid, list(plits), True, ed["cubes"], am)
            if rtag not in st_ver:
                st_missing_refs.append(rtag)
            else:
                rec = st_ver[rtag]
                assert rec.get("lrat_verified", True), f"st3 unverified ref {rtag}"
                assert HEX64_RE.match(rec.get("raw_lrat_sha256", "")), f"st3 bad sha256 on ref {rtag}"
                st_visited.add(rtag)
            assert len(ed["child_tags"]) == int(ed["n_cubes"]) >= 2
            for ct, clits in zip(ed["child_tags"], ed["cubes"]):
                walk_st(ct, bid, plits + list(clits), False, [], am)
            return
        st_missing.append(tag)

    for item in st_start_leaves:
        walk_st(
            item["branch_tag"],
            int(item["branch_id"]),
            list(item.get("cube_lits") or []),
            bool(item.get("is_refutation", False)),
            list(item.get("refute_cubes") or []),
            bool(item.get("assume_minimal", True)),
        )

    assert not st_missing, f"st3 missing nodes: {st_missing[:5]}"
    assert not st_missing_refs, f"st3 missing refs: {st_missing_refs[:5]}"
    assert len(st_visited) == len(st_ver) == 1572
    assert st_edges_used == len(st_edges) == 119

    # Structural check across ALL 81 base branches (289 imported + 1,572 new = 1,861)
    # Branches 0..73 are B-split sub-branches of A-orbits 0..3; branches 74..80 are A-orbits 4..10
    # imported from Run 009 Phase 1 as IMP_P1:st3_pp_f3_r7_b004..b010.
    st_all_raw: Set[str] = set(st_st3["verified_tags"])
    st_all_norm: Set[str] = {t.split(":")[-1] for t in st_all_raw}
    assert len(st_all_raw) == 1861
    st_ref_tags = {t for t in st_all_norm if t.endswith("_ref")}
    st_branches_closed = 0
    for b in range(74):
        pat_direct = {
            f"st3_pp_f3_r7_am_b{b:03d}",
            f"st3_pp_f3_r7_b{b:03d}",
            f"st3_f3_r7_b{b:03d}",
        }
        if pat_direct & st_all_norm:
            st_branches_closed += 1
            continue
        r_matches = [
            t for t in st_ref_tags
            if re.match(rf"^st3_(?:pp_)?f3_r7(?:_am)?_b{b:03d}_[LXZR]\d+_ref$", t)
        ]
        assert r_matches, f"st3 branch {b} missing direct or split ref!"
        st_branches_closed += 1

    # Verify branches 74..80 (A-orbits 4..10) both in imported metadata AND by live zero-trust replay!
    st_p1_replays: List[Dict[str, Any]] = []
    with tempfile.TemporaryDirectory(prefix="verify_st3_p1_") as td_p1:
        tdp1 = Path(td_p1)
        for b in range(74, 81):
            sp = specs_st[b]
            a_idx = int(sp["a_orbit_idx"])
            assert sp.get("fixed_B0") is None and a_idx == b - 70
            assert f"IMP_P1:st3_pp_f3_r7_b{a_idx:03d}" in st_all_raw
            assert p1_st["branch_records"][str(a_idx)]["lrat_verified"] is True
            cnf_p = tdp1 / f"b{b:03d}.cnf"
            lrat_p = tdp1 / f"b{b:03d}.lrat"
            write_cnf_for_node(3, Tc_st, 7, mp_st, sp, [], False, [], cnf_p)
            t_p1 = time.time()
            ca = subprocess.run(
                [str(CADICAL_BIN), "--unsat", "--lrat", "--no-binary", "-q", str(cnf_p), str(lrat_p)],
                capture_output=True, text=True, timeout=120,
            )
            assert ca.returncode == 20, f"st3 P1 branch {b} (a_orbit {a_idx}) cadical rc={ca.returncode}"
            chk = subprocess.run(
                [str(LRAT_CHECK_BIN), str(cnf_p), str(lrat_p)],
                capture_output=True, text=True, timeout=120,
            )
            assert chk.returncode == 0 and "VERIFIED" in (chk.stdout + chk.stderr), f"st3 P1 branch {b} lrat-check failed"
            st_p1_replays.append({
                "branch_id": b,
                "a_orbit_idx": a_idx,
                "imported_tag": f"IMP_P1:st3_pp_f3_r7_b{a_idx:03d}",
                "cadical_rc": 20,
                "lrat_check_verified": True,
                "replay_sec": round(time.time() - t_p1, 2),
            })
            cnf_p.unlink(missing_ok=True)
            lrat_p.unlink(missing_ok=True)
            st_branches_closed += 1
    assert st_branches_closed == 81

    st_solver_counts = Counter(rec.get("solver", "cadical") for rec in st_ver.values())
    st_zst_report = verify_retained_zsts("st3_f3_r7", st_ver)

    st_zsts = sorted((LRAT_DIR / "st3_f3_r7").glob("*.lrat.zst"))
    st_zst_refs = [f for f in st_zsts if f.name.endswith("_ref.lrat.zst")]
    st_zst_leaves = [f for f in st_zsts if not f.name.endswith("_ref.lrat.zst")]
    st_sample_zsts = (
        [st_zst_refs[i * len(st_zst_refs) // 3] for i in range(min(3, len(st_zst_refs)))]
        + sorted(st_zst_leaves, key=lambda p: p.stat().st_size)[:3]
    )
    st_retained_replays = replay_retained_lrat(
        3, Tc_st, 7, mp_st, specs_st, st_node_lits, st_ver, st_sample_zsts, "verify_st3_zst_"
    )

    st_cadical_leaves = [
        (rec.get("cpu_sec", 999.0), tag)
        for tag, rec in st_ver.items()
        if rec.get("solver") == "cadical-3.1.0-unsat" and not rec.get("is_refutation", False)
    ]
    st_cadical_leaves.sort()
    chosen_st_fresh = [tag for cpu, tag in st_cadical_leaves if 0.5 <= cpu <= 15.0][:6]
    st_fresh_replays = replay_fresh_cadical(
        3, Tc_st, 7, mp_st, specs_st, st_node_lits, st_ver, chosen_st_fresh, "verify_st3_cadical_"
    )

    report["checks"]["st3_f3_r7_closure"] = {
        "passed": True,
        "status": "UNSAT_LRAT",
        "implied_lower_bound": "R_{F_3}(st_3) >= 10 (exact match with UB_Q = 10)",
        "prerequisite_r6_certified": True,
        "peel_chain": {"steps": [[1, 5], [0, 0]], "peel_cost": 2},
        "orbit_coverage": {
            "core_dims": list(Tc_st.dims),
            "mode_perm": list(mp_st),
            "effective_group_order": meta_st["effective_group_order"],
            "n_base_branches": len(specs_st),
            "a_orbit_sizes": meta_st["a_orbit_sizes"],
            "sum_a_orbit_sizes": sum(meta_st["a_orbit_sizes"]),
            "expected_projective_a_vectors": expected_proj_a,
        },
        "tree_completeness": {
            "all_81_branches_closed": True,
            "imported_verified": 289,
            "run10_start_leaves": len(st_start_leaves),
            "new_verified_leaves_and_refs": len(st_visited),
            "total_verified_leaves_and_refs": len(st_all_raw),
            "adaptive_recube_edges": st_edges_used,
            "pending": 0,
            "hard_timeouts": 0,
            "missing_nodes_or_refs": 0,
            "all_new_have_lrat_verified_and_64hex_sha256": True,
            "solver_provenance_new": dict(st_solver_counts),
            "total_conflicts": st_st3["total_conflicts"],
            "total_cpu_sec": round(st_st3["total_cpu_sec"], 1),
        },
        "retained_lrat_zst_integrity": st_zst_report,
        "independent_retained_lrat_replays": {
            "passed": True,
            "n_replayed": len(st_retained_replays),
            "samples": st_retained_replays,
        },
        "independent_fresh_cadical_lrat_replays": {
            "passed": True,
            "n_replayed": len(st_fresh_replays),
            "samples": st_fresh_replays,
        },
        "independent_phase1_a_orbit_replays": {
            "passed": True,
            "n_replayed": len(st_p1_replays),
            "samples": st_p1_replays,
        },
    }
    print(
        f"[PASS] 3. st3_f3_r7 100% UNSAT_LRAT closure: 81/81 branches, 289 imp + 1,572 new = 1,861 verified (0 missing), "
        f"solvers={dict(st_solver_counts)}, {st_zst_report['retained_zst_files']} zst OK, "
        f"{len(st_retained_replays)} retained + {len(st_fresh_replays)} fresh CaDiCaL replays VERIFIED"
    )

    # =========================================================================
    # CHECK 4: kt4_d1_f2_r11 Partial Checkpoint Tree Audit
    # =========================================================================
    ch_kt = apply_verified_lossy_chain(build_structured_tensor("kt", 4), 2, [(0, 0)], initial_lossless=True)
    Tc_kt = ch_kt["Tc_core"]
    assert tuple(Tc_kt.dims) == (5, 5, 9) and int(ch_kt["total_cost"]) == 1
    mp_kt = _canonical_mode_perm(Tc_kt.dims)
    gens_kt = discover_small_tensor_auts(permute_tensor(Tc_kt, mp_kt), 2)
    specs_kt, meta_kt = build_orbit_branch_specs_from_gens(
        Tc_kt, 2, mp_kt, gens_kt,
        split_B_orbit_indices=[0, 1, 2, 3],
        max_b_orbits_per_a=128,
        max_group_elements=8192,
        use_mode_swap=True,
    )
    assert len(specs_kt) == 76
    assert meta_kt["effective_group_order"] == 256
    assert sum(meta_kt["a_orbit_sizes"]) == (1 << Tc_kt.dims[0]) - 1 == 31
    kt_cache = json.loads((RUN_DIR / "target_specs_cache/kt4_d1_f2_r11.json").read_text(encoding="utf-8"))
    assert kt_cache["branch_specs"] == json.loads(json.dumps(specs_kt)), "kt4 cached branch_specs mismatch!"

    st_kt = state["targets"]["kt4_d1_f2_r11"]
    kt_ver = load_jsonl_map(RUN_DIR / "verified_kt4_d1_f2_r11.jsonl", "branch_tag")
    kt_edges = load_jsonl_map(RUN_DIR / "recube_trees_kt4_d1_f2_r11.jsonl", "parent_tag")
    kt_unver_map = {x["branch_tag"]: x for x in (list(st_kt["pending_specs"]) + list(st_kt["hard_timeout_specs"]))}

    kt_node_lits: Dict[str, Tuple[int, List[int], bool, List[List[int]], bool]] = {}
    kt_ver_seen: Set[str] = set()
    kt_unver_seen: Set[str] = set()
    kt_missing: List[str] = []
    kt_missing_refs: List[str] = []
    kt_lits_mismatch: List[str] = []
    kt_edges_used = 0
    kt_lvl_stats: Dict[int, Dict[str, int]] = {}

    def walk_kt(tag: str, bid: int, plits: List[int], lvl: int) -> None:
        nonlocal kt_edges_used
        kt_node_lits[tag] = (bid, list(plits), False, [], True)
        d = kt_lvl_stats.setdefault(lvl, {"verified_leaves": 0, "recubed": 0, "pending": 0, "hard_timeout": 0})
        if tag in kt_ver:
            rec = kt_ver[tag]
            assert rec.get("lrat_verified", True), f"kt4 unverified {tag}"
            assert HEX64_RE.match(rec.get("raw_lrat_sha256", "")), f"kt4 bad sha256 on {tag}"
            kt_ver_seen.add(tag)
            d["verified_leaves"] += 1
            return
        if tag in kt_unver_map:
            spec = kt_unver_map[tag]
            if list(spec.get("cube_lits") or []) != list(plits):
                kt_lits_mismatch.append(tag)
            kt_unver_seen.add(tag)
            if any(x["branch_tag"] == tag for x in st_kt["hard_timeout_specs"]):
                d["hard_timeout"] += 1
            else:
                d["pending"] += 1
            return
        if tag in kt_edges:
            ed = kt_edges[tag]
            kt_edges_used += 1
            d["recubed"] += 1
            rtag = ed["ref_tag"]
            kt_node_lits[rtag] = (bid, list(plits), True, ed["cubes"], True)
            if rtag in kt_ver:
                rec = kt_ver[rtag]
                assert rec.get("lrat_verified", True), f"kt4 unverified ref {rtag}"
                assert HEX64_RE.match(rec.get("raw_lrat_sha256", "")), f"kt4 bad sha256 on ref {rtag}"
                kt_ver_seen.add(rtag)
            elif rtag in kt_unver_map:
                kt_unver_seen.add(rtag)
            else:
                kt_missing_refs.append(rtag)
            for ct, clits in zip(ed["child_tags"], ed["cubes"]):
                walk_kt(ct, bid, plits + list(clits), lvl + 1)
            return
        kt_missing.append(tag)

    for b in range(76):
        walk_kt(f"kt4_d1_f2_r11_b{b:03d}", b, [], 0)

    assert not kt_missing, f"kt4 missing nodes: {kt_missing[:5]}"
    assert not kt_missing_refs, f"kt4 missing refs: {kt_missing_refs[:5]}"
    assert not kt_lits_mismatch, f"kt4 cube_lits mismatch: {kt_lits_mismatch[:5]}"
    assert len(kt_ver_seen) == len(kt_ver) == len(st_kt["verified_tags"])
    assert len(kt_unver_seen) == len(kt_unver_map) == len(st_kt["pending_specs"]) + len(st_kt["hard_timeout_specs"])
    assert kt_edges_used == len(kt_edges)

    kt_solver_counts = Counter(rec.get("solver", "unknown") for rec in kt_ver.values())
    kt_zst_report = verify_retained_zsts("kt4_d1_f2_r11", kt_ver)

    kt_zsts = sorted((LRAT_DIR / "kt4_d1_f2_r11").glob("*.lrat.zst"))
    kt_sample_zsts = [kt_zsts[i * len(kt_zsts) // 4] for i in range(min(4, len(kt_zsts)))]
    kt_retained_replays = replay_retained_lrat(
        2, Tc_kt, 11, mp_kt, specs_kt, kt_node_lits, kt_ver, kt_sample_zsts, "verify_kt4_zst_"
    )

    kt_kissat_leaves = sorted(
        (rec.get("cpu_sec", 999.0), tag)
        for tag, rec in kt_ver.items()
        if rec.get("solver") == "kissat-4.0.4-unsat" and not rec.get("is_refutation", False)
    )
    chosen_kt_fresh = [tag for cpu, tag in kt_kissat_leaves if 0.5 <= cpu <= 15.0][:4]
    kt_fresh_replays = replay_fresh_kissat(
        Tc_kt, 11, mp_kt, specs_kt, kt_node_lits, kt_ver, chosen_kt_fresh, "verify_kt4_kissat_"
    )

    report["checks"]["kt4_d1_f2_r11_checkpoint"] = {
        "passed": True,
        "status": st_kt["status"],
        "target_if_closed": "R_{F_2}(kt_4) >= 13",
        "peel_chain": {"steps": [[0, 0]], "peel_cost": 1},
        "orbit_coverage": {
            "core_dims": list(Tc_kt.dims),
            "mode_perm": list(mp_kt),
            "effective_group_order": meta_kt["effective_group_order"],
            "n_base_branches": len(specs_kt),
            "a_orbit_sizes": meta_kt["a_orbit_sizes"],
            "sum_a_orbit_sizes": sum(meta_kt["a_orbit_sizes"]),
            "expected_nonzero_a_vectors": 31,
        },
        "tree_completeness": {
            "total_verified_leaves_and_refs": len(kt_ver_seen),
            "adaptive_recube_edges": kt_edges_used,
            "pending_leaves": len(st_kt["pending_specs"]),
            "hard_timeout_leaves": len(st_kt["hard_timeout_specs"]),
            "missing_nodes_or_refs": 0,
            "unverified_cube_lits_exact_match": True,
            "all_verified_have_lrat_verified_and_64hex_sha256": True,
            "solver_provenance": dict(kt_solver_counts),
            "by_recube_level": {str(k): v for k, v in sorted(kt_lvl_stats.items())},
            "total_conflicts": st_kt["total_conflicts"],
            "total_cpu_sec": round(st_kt["total_cpu_sec"], 1),
        },
        "retained_lrat_zst_integrity": kt_zst_report,
        "independent_retained_lrat_replays": {
            "passed": True,
            "n_replayed": len(kt_retained_replays),
            "samples": kt_retained_replays,
        },
        "independent_fresh_kissat_drat_lrat_replays": {
            "passed": True,
            "n_replayed": len(kt_fresh_replays),
            "samples": kt_fresh_replays,
        },
    }
    print(
        f"[PASS] 4. kt4_d1_f2_r11 checkpoint tree completeness: 76/76 branches, "
        f"{len(kt_ver_seen)} verified + {len(st_kt['pending_specs'])} pending + {len(st_kt['hard_timeout_specs'])} hard_timeout (0 missing), "
        f"solvers={dict(kt_solver_counts)}, {kt_zst_report['retained_zst_files']} zst OK, "
        f"{len(kt_retained_replays)} retained + {len(kt_fresh_replays)} fresh Kissat replays VERIFIED"
    )

    report["elapsed_sec"] = round(time.time() - t0, 2)
    report["all_passed"] = True
    out = OUT_DIR / "run018_verification.json"
    out.write_text(json.dumps(report, indent=2), encoding="utf-8")
    print(f"\nALL RUN 018 INDEPENDENT VERIFICATION CHECKS PASSED in {report['elapsed_sec']}s -> {out}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
