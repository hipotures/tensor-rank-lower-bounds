#!/usr/bin/env python3
"""
Independent zero-trust closure verification of ONE target in ONE run directory.

Generalizes the per-target checks of `verify_run018_closures.py` (whose proof-replay helpers now
live here) to any run produced by the Python orchestrator or the Rust `frontier-orch`:

  1. Rebuilds the target geometry from scratch (tensor, lossy chain, orbit branch specs) with the
     orchestrator's canonical builder in an empty temporary cache, and compares it with the run's
     cached `target_specs_cache/<target>.json` when present.
  2. Optionally (`--base-cnf-cache`) checks that every cached base-branch DIMACS body the Rust
     orchestrator fed to solvers is byte-identical to the freshly regenerated Python encoding.
  3. Walks the cube tree from all base roots (or from `--start-specs` checkpoint leaves for runs
     that resumed from an older checkpoint) through `recube_trees_<target>.jsonl`. Splits may mix
     cube widths (e.g. depth-4 Python splits and depth-2 Rust splits); every split is checked for
     shape, and per-width / per-level statistics are reported.
       - Every node is either verified in this run, imported (`IMP_*:` tags in state.json),
         pending / hard-timeout (exact cube_lits match), or split by an edge; nothing is missing.
       - No verified record or edge lies outside the tree.
       - Every verified record has lrat_verified != False and a 64-hex raw_lrat_sha256.
  4. Verifies SHA-256 + `zstd -t` of 100% of retained `.lrat.zst` archives (pruned archives must be
     logged in `pruned_lrat_archives.jsonl`; orphans fail).
  5. Replays a seeded random sample of retained proofs: CNF regenerated from scratch, raw SHA-256
     match, then `lrat-check`.
  6. Re-solves a few small verified leaves from scratch (F_2: kissat --unsat -> drat-trim -L ->
     lrat-check; F_3: cadical --lrat -> lrat-check).

Writes a JSON report (default: `<run-dir>/<target>_closure_verification.json`). Exit code 0 when
every check passes (and, with `--require-closed`, the target is fully closed).

Example:
  python3 tools/verify_target_closure.py --run-dir runs/<run> --target kg3_f2_r12 \
      --lrat-dir /path/to/lrat --base-cnf-cache /path/to/scratch/base_cnf_cache
"""

from __future__ import annotations

import argparse
import hashlib
import json
import random
import re
import subprocess
import sys
import tempfile
import time
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import Any, Dict, List, Optional, Set, Tuple

REPO_ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO_ROOT / "code"))
sys.path.insert(0, str(REPO_ROOT / "tools"))

from sat_tensor_rank import CADICAL_BIN, LRAT_CHECK_BIN, encode_f2_rank, encode_f3_rank

if (REPO_ROOT / "work/bin/lrat-check-frontier").exists():
    LRAT_CHECK_BIN = REPO_ROOT / "work/bin/lrat-check-frontier"

KISSAT_BIN = REPO_ROOT / "work/bin/kissat"
DRAT_TRIM_BIN = REPO_ROOT / "work/bin/drat-trim"
HEX64_RE = re.compile(r"^[0-9a-f]{64}$")

# (branch_id, cube_lits, is_refutation, refute_cubes, assume_minimal)
NodeLits = Tuple[int, List[int], bool, List[List[int]], bool]


# ---------------------------------------------------------------------------------------------
# Shared helpers (also used by verify_run018_closures.py)
# ---------------------------------------------------------------------------------------------

def checker_success(text: str) -> bool:
    lines = {line.strip() for line in text.splitlines()}
    return bool(lines & {"c VERIFIED", "s VERIFIED"}) and not any(
        "NOT VERIFIED" in line or "Verification incomplete" in line for line in lines)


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


def verify_zst_files(jobs: List[Tuple[str, str]], workers: int = 16) -> Tuple[int, List[Tuple[str, str]]]:
    """SHA-256 + zstd -t on (path, expected_sha) jobs. Threads suffice: hashing and zstd release the GIL."""
    failures: List[Tuple[str, str]] = []
    n_ok = 0
    if jobs:
        with ThreadPoolExecutor(max_workers=workers) as ex:
            for path_s, ok, msg in ex.map(verify_zst_file, jobs):
                if ok:
                    n_ok += 1
                else:
                    failures.append((path_s, msg))
    return n_ok, failures


def load_jsonl_map(path: Path, key_field: str) -> Dict[str, Dict[str, Any]]:
    out: Dict[str, Dict[str, Any]] = {}
    if not path.exists():
        return out
    for line in path.read_text(encoding="utf-8").splitlines():
        if not line.strip():
            continue
        rec = json.loads(line)
        if rec[key_field] in out:
            raise ValueError(f"Duplicate {key_field} in {path}: {rec[key_field]}")
        out[rec[key_field]] = rec
    return out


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
    encoding: Optional[str] = None,
) -> None:
    """Base branch encoding + cube unit clauses (+ negated cubes for a refutation), in the exact
    clause order both orchestrators use, so LRAT clause ids line up."""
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
    if any(type(x) is not int or not 1 <= abs(x) <= enc.cnf.n_vars
           for cube in [clits, *rcubes] for x in cube):
        raise ValueError("Persistent cube outside the base variable space")
    for lit in clits:
        enc.cnf.add(lit)
    if is_ref:
        for c in rcubes:
            enc.cnf.add(*[-lit for lit in c])
    if encoding is not None:
        from contraction_tight import (ENCODING as SYMBOLIC_ENCODING,
                                       ENCODING_V2 as SYMBOLIC_V2_ENCODING,
                                       ENCODING_V3 as SYMBOLIC_V3_ENCODING,
                                       ENCODING_V4 as SYMBOLIC_V4_ENCODING,
                                       ENCODING_F3_V1 as SYMBOLIC_F3_V1_ENCODING,
                                       ENCODING_F3_V2 as SYMBOLIC_F3_V2_ENCODING,
                                       AUTO_ENCODING,
                                       append_symbolic_clauses,
                                       append_symbolic_v2_clauses,
                                       append_symbolic_v3_clauses,
                                       append_symbolic_v4_clauses,
                                       append_f3_v1_clauses,
                                       append_f3_v2_clauses,
                                       append_auto_clauses)
        if is_ref:
            raise ValueError(f"Unsupported refutation encoding {encoding}")
        if encoding == SYMBOLIC_ENCODING and q == 2:
            append_symbolic_clauses(enc, Tc)
        elif encoding == SYMBOLIC_V2_ENCODING and q == 2:
            append_symbolic_v2_clauses(enc, Tc)
        elif encoding == SYMBOLIC_V3_ENCODING and q == 2:
            append_symbolic_v3_clauses(enc, Tc)
        elif encoding == SYMBOLIC_V4_ENCODING and q == 2:
            append_symbolic_v4_clauses(enc, Tc)
        elif encoding == SYMBOLIC_F3_V1_ENCODING and q == 3:
            append_f3_v1_clauses(enc, Tc)
        elif encoding == SYMBOLIC_F3_V2_ENCODING and q == 3:
            append_f3_v2_clauses(enc, Tc)
        elif encoding == AUTO_ENCODING and q == 2:
            append_auto_clauses(enc, Tc, sp, assume_minimal)
        else:
            from experimental_kg3_tight_cnf import ENCODING, append_tight_clauses
            if q != 2 or encoding != ENCODING or not assume_minimal:
                raise ValueError(f"Unsupported leaf encoding {encoding}")
            append_tight_clauses(enc, Tc, sp, clits)
    enc.cnf.write_dimacs(cnf_path)


def replay_retained_lrat(
    q: int,
    Tc: Any,
    core_rank: int,
    mp: Tuple[int, int, int],
    specs: List[Dict[str, Any]],
    node_lits: Dict[str, NodeLits],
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
            t0 = time.time()
            write_cnf_for_node(q, Tc, core_rank, mp, specs[bid], clits, is_ref, rcubes, cnf_p,
                               assume_minimal=am, encoding=ver_records[tag].get("cnf_encoding"))
            subprocess.run(["zstd", "-d", "-f", "-q", str(zf), "-o", str(lrat_p)], check=True)
            raw_sha = sha256_file(lrat_p)
            expected_raw = ver_records[tag]["raw_lrat_sha256"]
            if raw_sha != expected_raw:
                raise ValueError(f"Raw SHA mismatch on {tag}")
            saved = ver_records[tag].get("lrat_zst_sha256")
            if saved and saved != sha256_file(zf):
                raise ValueError(f"Compressed SHA mismatch on {tag}")
            chk = subprocess.run([str(LRAT_CHECK_BIN), str(cnf_p), str(lrat_p)], capture_output=True, text=True)
            if chk.returncode or not checker_success(chk.stdout + chk.stderr):
                raise ValueError(f"lrat-check failed on {tag}")
            results.append({
                "branch_tag": tag,
                "branch_id": bid,
                "is_refutation": is_ref,
                "cube_width": len(clits),
                "recorded_solver": ver_records[tag].get("solver", "cadical"),
                "raw_sha256_match": True,
                "lrat_check_verified": True,
                "replay_sec": round(time.time() - t0, 2),
            })
            cnf_p.unlink(missing_ok=True)
            lrat_p.unlink(missing_ok=True)
    return results


def replay_fresh_kissat(
    Tc: Any,
    core_rank: int,
    mp: Tuple[int, int, int],
    specs: List[Dict[str, Any]],
    node_lits: Dict[str, NodeLits],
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
            write_cnf_for_node(2, Tc, core_rank, mp, specs[bid], clits, is_ref, rcubes, cnf_p,
                               assume_minimal=am, encoding=ver_records[tag].get("cnf_encoding"))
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
            if dt.returncode or not checker_success(dt.stdout + dt.stderr):
                raise ValueError(f"drat-trim failed on {tag}")
            chk = subprocess.run(
                [str(LRAT_CHECK_BIN), str(cnf_p), str(lrat_p)],
                capture_output=True, text=True, timeout=120,
            )
            if chk.returncode or not checker_success(chk.stdout + chk.stderr):
                raise ValueError(f"lrat-check failed on {tag}")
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
    node_lits: Dict[str, NodeLits],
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
            write_cnf_for_node(q, Tc, core_rank, mp, specs[bid], clits, is_ref, rcubes, cnf_p,
                               assume_minimal=am, encoding=ver_records[tag].get("cnf_encoding"))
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
            if chk.returncode or not checker_success(chk.stdout + chk.stderr):
                raise ValueError(f"lrat-check failed on {tag}")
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


# ---------------------------------------------------------------------------------------------
# Generic per-target checks
# ---------------------------------------------------------------------------------------------

def rebuild_target_context(target_id: str) -> Any:
    """Canonical geometry, rebuilt from scratch: an empty temporary cache forces a full rebuild."""
    from overnight_frontier_orchestrator import load_or_build_target_context

    with tempfile.TemporaryDirectory(prefix=f"verify_ctx_{target_id}_") as td:
        return load_or_build_target_context(target_id, Path(td))


def norm_tag(tag: str) -> str:
    """`IMP_P1:st3_pp_f3_r7_b004` -> `st3_pp_f3_r7_b004` (imported-tag prefixes)."""
    return tag.split(":")[-1]


def audit_tree(
    target_id: str,
    n_base: int,
    ver: Dict[str, Dict[str, Any]],
    edges: Dict[str, Dict[str, Any]],
    st: Dict[str, Any],
    start_specs: Optional[List[Dict[str, Any]]] = None,
    default_minimal: bool = True,
) -> Tuple[Dict[str, Any], Dict[str, NodeLits]]:
    imported = {norm_tag(t) for t in st.get("verified_tags", []) if ":" in t} - set(ver)
    unver = {x["branch_tag"]: (x, "pending") for x in st.get("pending_specs", [])}
    unver.update({x["branch_tag"]: (x, "hard_timeout") for x in st.get("hard_timeout_specs", [])})

    node_lits: Dict[str, NodeLits] = {}
    visited: Set[str] = set()
    imported_seen: Set[str] = set()
    unver_seen: Counter = Counter()
    missing: List[str] = []
    missing_refs: List[str] = []
    lits_mismatch: List[str] = []
    bad_records: List[str] = []
    bad_edges: List[str] = []
    used_edges: Set[str] = set()
    width_hist: Counter = Counter()
    mixed_width_edges = 0
    by_level: Dict[int, Counter] = {}
    max_depth = 0

    def check_record(tag: str) -> None:
        rec = ver[tag]
        from contraction_tight import (ENCODING, ENCODING_V2, ENCODING_V3, ENCODING_V4,
                                       ENCODING_F3_V1, ENCODING_F3_V2, AUTO_ENCODING)
        from experimental_kg3_tight_cnf import ENCODING as KG, TARGET
        bid, _, ref, _, minimal = node_lits[tag]
        encoding = rec.get("cnf_encoding")
        q_val = st.get("q", 2)
        f2_encodings = (KG, ENCODING, ENCODING_V2, ENCODING_V3, ENCODING_V4, AUTO_ENCODING)
        f3_encodings = (ENCODING_F3_V1, ENCODING_F3_V2)
        if (rec.get("lrat_verified", True) is not True
                or not HEX64_RE.fullmatch(rec.get("raw_lrat_sha256") or "")
                or rec.get("branch_id", bid) != bid or rec.get("is_refutation", ref) != ref
                or encoding not in (None, *f2_encodings, *f3_encodings)
                or (encoding and ref)
                or (encoding in f2_encodings and q_val != 2)
                or (encoding in f3_encodings and q_val != 3)
                or (encoding == KG and (target_id != TARGET or not minimal))):
            bad_records.append(tag)
        visited.add(tag)

    roots: List[Tuple[str, NodeLits, int]] = []
    if start_specs is None:
        for b in range(n_base):
            roots.append((f"{target_id}_b{b:03d}", (b, [], False, [], default_minimal), 0))
    else:
        for it in start_specs:
            roots.append((
                it["branch_tag"],
                (int(it["branch_id"]), list(it.get("cube_lits") or []), bool(it.get("is_refutation", False)),
                 list(it.get("refute_cubes") or []), bool(it.get("assume_minimal", True))),
                int(it.get("rec_level", 0)),
            ))

    stack = list(reversed(roots))
    while stack:
        tag, info, depth = stack.pop()
        if tag in node_lits:
            bad_edges.append(tag)
            continue
        bid, plits, is_ref, rcubes, am = info
        rec = ver.get(tag)
        if rec is not None and "assume_minimal" in rec:
            am = bool(rec["assume_minimal"])
        node_lits[tag] = (bid, list(plits), is_ref, list(rcubes), am)
        max_depth = max(max_depth, depth)
        if tag in ver:
            check_record(tag)
            by_level.setdefault(depth, Counter())["verified"] += 1
            continue
        if tag in imported:
            imported_seen.add(tag)
            by_level.setdefault(depth, Counter())["imported"] += 1
            continue
        if tag in unver:
            spec, kind = unver[tag]
            if list(spec.get("cube_lits") or []) != list(plits):
                lits_mismatch.append(tag)
            unver_seen[kind] += 1
            by_level.setdefault(depth, Counter())[kind] += 1
            continue
        if tag in edges:
            ed = edges[tag]
            used_edges.add(tag)
            by_level.setdefault(depth, Counter())["split"] += 1
            cubes = ed.get("cubes")
            if (not isinstance(cubes, list) or not isinstance(ed.get("child_tags"), list)
                    or not isinstance(ed.get("n_cubes"), int) or not ed.get("ref_tag")
                    or ed.get("branch_id", bid) != bid or is_ref
                    or any(not isinstance(c, list) or any(type(x) is not int or not 0 < abs(x) < 2**31
                                                        for x in c) for c in cubes)):
                bad_edges.append(tag)
                continue
            widths = {len(c) for c in cubes}
            if not (len(ed["child_tags"]) == int(ed["n_cubes"]) == len(cubes) >= 2) or 0 in widths or any(
                len({abs(x) for x in c}) != len(c) for c in cubes
            ):
                bad_edges.append(tag)
            for w in widths:
                width_hist[w] += 1
            if len(widths) > 1:
                mixed_width_edges += 1
            rtag = ed["ref_tag"]
            if rtag in node_lits:
                bad_edges.append(tag)
                continue
            ref_am = bool(ver.get(rtag, {}).get("assume_minimal", am))
            node_lits[rtag] = (bid, list(plits), True, [list(c) for c in cubes], ref_am)
            if rtag in ver:
                check_record(rtag)
            elif rtag in imported:
                imported_seen.add(rtag)
            elif rtag in unver:
                spec = unver[rtag][0]
                if (not spec.get("is_refutation") or spec.get("refute_cubes") != cubes
                        or (spec.get("cube_lits") or []) != plits):
                    lits_mismatch.append(rtag)
                unver_seen[unver[rtag][1]] += 1
            else:
                missing_refs.append(rtag)
            for ct, clits in reversed(list(zip(ed["child_tags"], cubes))):
                stack.append((ct, (bid, list(plits) + list(clits), False, [], am), depth + 1))
            continue
        missing.append(tag)

    orphan_records = sorted(set(ver) - visited)
    orphan_edges = sorted(set(edges) - used_edges)
    if len(unver) != len(st.get("pending_specs", [])) + len(st.get("hard_timeout_specs", [])):
        bad_edges.append("duplicate pending node")
    if not roots:
        bad_edges.append("empty forest")
    if start_specs is None:
        bad_edges.extend(sorted(set(unver) - set(node_lits)))
    bad_edges.extend(sorted(set(unver) & set(ver)))
    passed = not (missing or missing_refs or lits_mismatch or bad_records or bad_edges or orphan_records or orphan_edges)
    report = {
        "passed": passed,
        "walk_from": "base_roots" if start_specs is None else "start_specs",
        "n_roots": len(roots),
        "verified_leaves_and_refs_reached": len(visited),
        "verified_records_in_log": len(ver),
        "imported_closed_nodes": len(imported_seen),
        "pending": unver_seen["pending"],
        "hard_timeouts": unver_seen["hard_timeout"],
        "split_edges_used": len(used_edges),
        "split_edges_in_log": len(edges),
        "cube_width_histogram": {str(k): v for k, v in sorted(width_hist.items())},
        "mixed_width_splits": mixed_width_edges,
        "max_tree_depth": max_depth,
        "by_tree_depth": {str(k): dict(v) for k, v in sorted(by_level.items())},
        "missing_nodes": missing[:20],
        "missing_refs": missing_refs[:20],
        "unverified_cube_lits_mismatch": lits_mismatch[:20],
        "bad_records": bad_records[:20],
        "bad_split_edges": bad_edges[:20],
        "orphan_records": orphan_records[:20],
        "orphan_edges": orphan_edges[:20],
    }
    return report, node_lits


def compare_base_cnf_cache(ctx: Any, cache_dir: Path) -> Dict[str, Any]:
    """Byte-compare cached Rust base bodies (`<tid>_b<bid>_m<0|1>.body`) with fresh encodings."""
    results = []
    mismatches = []
    with tempfile.TemporaryDirectory(prefix="verify_base_cnf_") as td:
        for body in sorted(cache_dir.glob(f"{ctx.target_id}_b*_m[01].body")):
            m = re.match(rf"^{re.escape(ctx.target_id)}_b(\d+)_m([01])\.body$", body.name)
            if not m:
                continue
            bid, am = int(m.group(1)), m.group(2) == "1"
            cnf_p = Path(td) / f"{body.stem}.cnf"
            write_cnf_for_node(ctx.q, ctx.Tc, ctx.core_rank, ctx.mode_perm, ctx.branch_specs[bid], [], False, [],
                               cnf_p, assume_minimal=am)
            fresh = b"".join(ln for ln in cnf_p.read_bytes().splitlines(keepends=True)
                             if not (ln.startswith(b"p ") or ln.startswith(b"c")))
            ok = hashlib.sha256(fresh).hexdigest() == sha256_file(body)
            results.append({"body": body.name, "branch_id": bid, "assume_minimal": am, "identical": ok})
            if not ok:
                mismatches.append(body.name)
    return {"passed": bool(results) and not mismatches, "n_bodies": len(results),
            "mismatches": mismatches, "bodies": results}


def resolve_lrat_dir(lrat_dir: Path, target_id: str) -> Path:
    return lrat_dir / target_id if (lrat_dir / target_id).is_dir() else lrat_dir


def main(argv: Optional[List[str]] = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--run-dir", type=Path, required=True)
    ap.add_argument("--target", required=True, help="target id, e.g. kg3_f2_r12")
    ap.add_argument("--lrat-dir", type=Path, required=True,
                    help="archive dir: either <dir>/<target>/*.lrat.zst or <dir>/*.lrat.zst")
    ap.add_argument("--out", type=Path, help="report path (default: <run-dir>/<target>_closure_verification.json)")
    ap.add_argument("--base-cnf-cache", type=Path, help="Rust base_cnf_cache dir to byte-compare with fresh encodings")
    ap.add_argument("--start-specs", type=Path,
                    help="checkpoint JSON for runs resumed from older checkpoints: walk from its leaves")
    ap.add_argument("--start-key", help="target key inside --start-specs 'targets' (default: --target)")
    ap.add_argument("--replays", type=int, default=10, help="random retained proofs to replay (default 10)")
    ap.add_argument("--fresh", type=int, default=4, help="small verified leaves to re-solve from scratch (default 4)")
    ap.add_argument("--seed", type=int, default=20261208)
    ap.add_argument("--require-closed", action="store_true", help="fail unless the target is fully closed")
    args = ap.parse_args(argv)

    t0 = time.time()
    tid = args.target
    run_dir = args.run_dir.resolve()
    out = args.out or (run_dir / f"{tid}_closure_verification.json")
    rng = random.Random(args.seed)
    report: Dict[str, Any] = {
        "tool": "tools/verify_target_closure.py",
        "run_dir": run_dir.name,
        "target_id": tid,
        "timestamp_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "seed": args.seed,
        "checks": {},
    }
    failures: List[str] = []

    def record(name: str, body: Dict[str, Any], line: str) -> None:
        report["checks"][name] = body
        ok = body.get("passed", True)
        if not ok:
            failures.append(name)
        print(f"[{'PASS' if ok else 'FAIL'}] {line}")

    # 1. Geometry from scratch
    ctx = rebuild_target_context(tid)
    specs_json = json.loads(json.dumps(ctx.branch_specs))
    cache_file = run_dir / "target_specs_cache" / f"{tid}.json"
    cache_cmp: Any = "absent"
    if cache_file.exists():
        cache_cmp = json.loads(cache_file.read_text(encoding="utf-8"))["branch_specs"] == specs_json
    a_sizes = ctx.aut_meta.get("a_orbit_sizes", [])
    geometry = {
        "passed": cache_cmp is not False,
        "q": ctx.q,
        "core_rank": ctx.core_rank,
        "peel_cost": ctx.peel_cost,
        "core_dims": list(ctx.Tc.dims),
        "mode_perm": list(ctx.mode_perm),
        "n_base_branches": len(ctx.branch_specs),
        "effective_group_order": ctx.aut_meta.get("effective_group_order"),
        "a_orbit_sizes": a_sizes,
        "sum_a_orbit_sizes": sum(a_sizes),
        "run_specs_cache_matches": cache_cmp,
        "implied_lower_bound_if_closed": f"R_{{F_{ctx.q}}}({ctx.orig_op}{ctx.orig_n}) >= {ctx.implied_full_lb_if_unsat}",
    }
    record("geometry", geometry,
           f"geometry: q={ctx.q} r={ctx.core_rank} dims={tuple(ctx.Tc.dims)} branches={len(ctx.branch_specs)} "
           f"|G_eff|={geometry['effective_group_order']} run cache match={cache_cmp}")

    # 2. Rust base CNF bodies (optional)
    if args.base_cnf_cache:
        bc = compare_base_cnf_cache(ctx, args.base_cnf_cache)
        record("base_cnf_bodies", bc,
               f"base CNF bodies byte-identical to fresh encodings: {bc['n_bodies'] - len(bc['mismatches'])}/{bc['n_bodies']}")

    # 3. Tree completeness
    state = json.loads((run_dir / "state.json").read_text(encoding="utf-8"))
    st = state["targets"][tid]
    ver = load_jsonl_map(run_dir / f"verified_{tid}.jsonl", "branch_tag")
    edges = load_jsonl_map(run_dir / f"recube_trees_{tid}.jsonl", "parent_tag")
    start_specs = None
    if args.start_specs:
        ck = json.loads(args.start_specs.read_text(encoding="utf-8"))["targets"][args.start_key or tid]
        start_specs = list(ck["hard_timeout_specs"]) + list(ck["pending_specs"])
    tree, node_lits = audit_tree(tid, len(ctx.branch_specs), ver, edges, st, start_specs,
                                 ctx.default_assume_minimal)
    closed = (st["status"] == "UNSAT_LRAT" and not st["pending_specs"] and not st["hard_timeout_specs"]
              and tree["pending"] == 0 and tree["hard_timeouts"] == 0)
    tree.update({
        "state_status": st["status"],
        "closed": closed,
        "solver_provenance": dict(Counter(r.get("solver", "unknown") for r in ver.values())),
        "total_conflicts": st.get("total_conflicts"),
        "total_cpu_sec": round(float(st.get("total_cpu_sec", 0.0)), 1),
        "total_cpu_hours": round(float(st.get("total_cpu_sec", 0.0)) / 3600.0, 2),
        "verified_leaf_cpu_hours": round(sum(float(r.get("cpu_sec", 0.0)) for r in ver.values()) / 3600.0, 2),
    })
    if args.require_closed and not closed:
        tree["passed"] = False
    record("tree_completeness", tree,
           f"tree: {tree['n_roots']} roots, {tree['split_edges_used']}/{tree['split_edges_in_log']} splits "
           f"(cube widths {tree['cube_width_histogram']}), {tree['verified_leaves_and_refs_reached']}/"
           f"{tree['verified_records_in_log']} verified + {tree['imported_closed_nodes']} imported, "
           f"pending={tree['pending']} hard_timeouts={tree['hard_timeouts']}, closed={closed}")

    # 4. Retained archive integrity
    zdir = resolve_lrat_dir(args.lrat_dir, tid)
    zsts = sorted(zdir.glob("*.lrat.zst"))
    orphans = [z.name for z in zsts if z.name[:-len(".lrat.zst")] not in ver]
    jobs = [(str(z), ver[z.name[:-len(".lrat.zst")]].get("lrat_zst_sha256", "")) for z in zsts
            if z.name[:-len(".lrat.zst")] in ver]
    n_ok, zfail = verify_zst_files(jobs)
    prune_log = run_dir / "pruned_lrat_archives.jsonl"
    pruned = {Path(json.loads(l)["path"]).name for l in prune_log.read_text(encoding="utf-8").splitlines()
              if l.strip()} if prune_log.exists() else set()
    on_disk = {z.name for z in zsts}
    unexplained = sorted(Path(r["lrat_zst_path"]).name for r in ver.values()
                         if r.get("lrat_zst_path") and Path(r["lrat_zst_path"]).name not in on_disk | pruned)
    zst = {
        "passed": zdir.is_dir() and not zfail and not orphans and not unexplained,
        "lrat_dir_found": zdir.is_dir(),
        "retained_zst_files": len(zsts),
        "passed_sha256_and_zstd_t": n_ok,
        "retained_zst_gb": round(sum(z.stat().st_size for z in zsts) / 1024 ** 3, 3),
        "pruned_after_verification_logged": len(pruned),
        "orphans": orphans[:20],
        "listed_but_missing_unexplained": unexplained[:20],
        "failures": zfail[:20],
    }
    record("retained_lrat_zst_integrity", zst,
           f"archive dir not found: {zdir}" if not zdir.is_dir() else
           f".lrat.zst: {n_ok}/{len(zsts)} pass SHA-256 + zstd -t, {len(pruned)} pruned (logged), "
           f"orphans={len(orphans)}, unexplained missing={len(unexplained)}")

    # 5. Random retained-proof replays (CNF regen + raw SHA-256 + lrat-check)
    candidates = [z for z in zsts if z.name[:-len(".lrat.zst")] in node_lits]
    sample = rng.sample(candidates, min(args.replays, len(candidates)))
    replays = replay_retained_lrat(ctx.q, ctx.Tc, ctx.core_rank, ctx.mode_perm, ctx.branch_specs, node_lits, ver,
                                   sample, f"verify_{tid}_zst_")
    record("independent_retained_lrat_replays", {"passed": len(replays) == len(sample), "n_replayed": len(replays),
                                                 "samples": replays},
           f"retained proof replays (CNF regen + raw SHA-256 + lrat-check): {len(replays)}/{len(sample)} VERIFIED "
           f"({sum(r['is_refutation'] for r in replays)} refutations)")

    # 6. Fresh re-solves of small leaves (one per branch first)
    small = sorted((float(r.get("cpu_sec", 1e9)), t, int(r.get("branch_id", -1))) for t, r in ver.items()
                   if not r.get("is_refutation", False) and t in node_lits and 0.5 <= float(r.get("cpu_sec", 1e9)) <= 15.0)
    chosen: List[str] = []
    seen_b: Set[int] = set()
    for _, t, b in small:
        if len(chosen) < args.fresh and b not in seen_b:
            chosen.append(t)
            seen_b.add(b)
    for _, t, _ in small:
        if len(chosen) < args.fresh and t not in chosen:
            chosen.append(t)
    if ctx.q == 2:
        fresh = replay_fresh_kissat(ctx.Tc, ctx.core_rank, ctx.mode_perm, ctx.branch_specs, node_lits, ver, chosen,
                                    f"verify_{tid}_kissat_")
        how = "kissat --unsat -> drat-trim -L -> lrat-check"
    else:
        fresh = replay_fresh_cadical(ctx.q, ctx.Tc, ctx.core_rank, ctx.mode_perm, ctx.branch_specs, node_lits, ver,
                                     chosen, f"verify_{tid}_cadical_")
        how = "cadical --lrat -> lrat-check"
    record("independent_fresh_resolves", {"passed": len(fresh) == len(chosen), "method": how,
                                          "n_replayed": len(fresh), "samples": fresh},
           f"fresh re-solves ({how}): {len(fresh)}/{len(chosen)} VERIFIED")

    report["elapsed_sec"] = round(time.time() - t0, 2)
    report["closed"] = closed
    report["all_passed"] = not failures
    report["failed_checks"] = failures
    out.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    verdict = "ALL CHECKS PASSED" if not failures else f"FAILED: {', '.join(failures)}"
    print(f"\n{verdict} for {tid} in {report['elapsed_sec']}s"
          f"{' -> ' + geometry['implied_lower_bound_if_closed'] if closed and not failures else ''}\nreport: {out}")
    return 0 if not failures else 1


if __name__ == "__main__":
    sys.exit(main())
