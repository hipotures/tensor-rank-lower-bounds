#!/usr/bin/env python3
"""
Minimal Python Bridge for `crates/frontier-orch`.

Responsibilities:
  1. Export base branch DIMACS bodies (`{tid}_b{bid:03d}_m{0|1}.body`) and
     metadata + algebraic variable layout JSON (`{tid}_b{bid:03d}_m{0|1}.meta.json`)
     using the repository's verified CNF encoders (`code/sat_tensor_rank.py`).
     Called ONLY once per `(target_id, branch_id)` on cache miss.
  2. Initialize a fresh target state (`--init-target`) when `state.json` does not
     yet contain a target (e.g. `kt4_d1_f2_r11`).
  3. Zero-trust SAT witness decoding & independent tensor verification (`--verify-sat`):
     reads a solver SAT model file, runs `decode_factors` + `verify_decomposition`
     (+ `lift_factors` when `peel_cost == 0`), and writes `witness_<tid>.json`.
  4. Optional tiny SAT test fixture exporter (`--export-tiny-sat`) for automated tests.
"""

from __future__ import annotations

import argparse
import json
import os
import sys
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

REPO_ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO_ROOT / "code"))
sys.path.insert(0, str(REPO_ROOT / "tools"))

from overnight_frontier_orchestrator import (
    atomic_write_json,
    initialize_target_state,
    load_or_build_target_context,
    save_witness,
    sort_pending_specs,
)
from sat_tensor_rank import (
    _canonical_mode_perm,
    decode_factors,
    encode_f2_rank,
    encode_f3_rank,
    parse_sat_model,
    verify_decomposition,
)
from structured_tensors import build_structured_tensor, concise_reduction


def _build_enc_for_branch(ctx: Any, bid: int, assume_minimal: bool) -> Any:
    sp = ctx.branch_specs[bid]
    lex_start = 1 if (sp.get("fixed_A0") is not None or sp.get("fixed_B0") is not None) else 0
    if ctx.q == 2:
        return encode_f2_rank(
            ctx.Tc,
            ctx.core_rank,
            assume_minimal=assume_minimal,
            fixed_A0=sp.get("fixed_A0"),
            fixed_B0=sp.get("fixed_B0"),
            forbidden_A_vecs=sp.get("forbidden_A_vecs") or [],
            forbidden_B_vecs=sp.get("forbidden_B_vecs") or [],
            lex_start_col=lex_start,
            mode_perm=ctx.mode_perm,
        )
    return encode_f3_rank(
        ctx.Tc,
        ctx.core_rank,
        assume_minimal=assume_minimal,
        fixed_A0=sp.get("fixed_A0"),
        fixed_B0=sp.get("fixed_B0"),
        forbidden_A_vecs=sp.get("forbidden_A_vecs") or [],
        forbidden_B_vecs=sp.get("forbidden_B_vecs") or [],
        lex_start_col=lex_start,
        mode_perm=ctx.mode_perm,
    )


def _extract_var_layout(enc: Any) -> Dict[str, Any]:
    """
    Compact algebraic variable layout for Rust feature extraction and fallback cubing.
    Each factor entry is `[var_id, col_idx, is_nz_int]`.
    """
    dA, dB, dC = enc.dims_abc
    r = enc.rank
    a_vars: List[List[int]] = []
    b_vars: List[List[int]] = []
    c_vars: List[List[int]] = []
    fallback_cands: List[int] = []

    if enc.q == 2:
        for a in range(dA):
            for m in range(r):
                a_vars.append([int(enc.A_vars[a][m]), m, 1])
        for b in range(dB):
            for m in range(r):
                b_vars.append([int(enc.B_vars[b][m]), m, 1])
        for c in range(dC):
            for m in range(r):
                c_vars.append([int(enc.C_vars[c][m]), m, 1])
        for m in range(1, r):
            for a in range(dA):
                fallback_cands.append(int(enc.A_vars[a][m]))
        for m in range(1, r):
            for b in range(dB):
                fallback_cands.append(int(enc.B_vars[b][m]))
        max_abc = (dA + dB + dC) * r
        p_range = [max_abc + 1, max_abc + dA * dB * r]
    else:
        for a in range(dA):
            for m in range(r):
                nz, neg = enc.A_vars[a][m]
                a_vars.append([int(nz), m, 1])
                a_vars.append([int(neg), m, 0])
        for b in range(dB):
            for m in range(r):
                nz, neg = enc.B_vars[b][m]
                b_vars.append([int(nz), m, 1])
                b_vars.append([int(neg), m, 0])
        for c in range(dC):
            for m in range(r):
                nz, neg = enc.C_vars[c][m]
                c_vars.append([int(nz), m, 1])
                c_vars.append([int(neg), m, 0])
        for m in range(1, r):
            for a in range(dA):
                fallback_cands.append(int(enc.A_vars[a][m][0]))
        for m in range(1, r):
            for b in range(dB):
                fallback_cands.append(int(enc.B_vars[b][m][0]))
        p_range = [0, 0]

    return {
        "dims_abc": [int(dA), int(dB), int(dC)],
        "a_vars": a_vars,
        "b_vars": b_vars,
        "c_vars": c_vars,
        "p_range": p_range,
        "fallback_cand_vars": fallback_cands,
    }


def export_branches(
    target_id: str,
    cache_dir: Path,
    out_dir: Path,
    branches: Optional[Sequence[int]],
    assume_minimal: bool,
) -> Dict[str, Any]:
    ctx = load_or_build_target_context(target_id, cache_dir)
    out_dir.mkdir(parents=True, exist_ok=True)
    am = 1 if assume_minimal else 0
    bids = list(branches) if branches is not None else list(range(len(ctx.branch_specs)))
    exported = []

    for bid in bids:
        stem = f"{target_id}_b{bid:03d}_m{am}"
        body_path = out_dir / f"{stem}.body"
        meta_path = out_dir / f"{stem}.meta.json"
        if body_path.exists() and meta_path.exists():
            meta = json.loads(meta_path.read_text(encoding="utf-8"))
            exported.append({"branch_id": bid, "cached": True, "n_vars": meta["n_vars"], "n_base_clauses": meta["n_base_clauses"]})
            continue

        enc = _build_enc_for_branch(ctx, bid, assume_minimal)
        n_vars = int(enc.cnf.n_vars)
        n_base_clauses = len(enc.cnf.clauses)

        tmp_body = out_dir / f"{stem}.{os.getpid()}.body.tmp"
        with open(tmp_body, "w", encoding="utf-8") as fb:
            fb.writelines(" ".join(map(str, cl)) + " 0\n" for cl in enc.cnf.clauses)
        os.replace(tmp_body, body_path)

        meta = {
            "target_id": target_id,
            "branch_id": bid,
            "assume_minimal": assume_minimal,
            "q": int(ctx.q),
            "core_rank": int(ctx.core_rank),
            "peel_cost": int(ctx.peel_cost),
            "implied_full_lb_if_unsat": int(ctx.implied_full_lb_if_unsat),
            "n_vars": n_vars,
            "n_base_clauses": n_base_clauses,
            "n_total_branches": len(ctx.branch_specs),
            "layout": _extract_var_layout(enc),
        }
        atomic_write_json(meta_path, meta)
        exported.append({"branch_id": bid, "cached": False, "n_vars": n_vars, "n_base_clauses": n_base_clauses})

    return {
        "target_id": target_id,
        "q": int(ctx.q),
        "core_rank": int(ctx.core_rank),
        "n_total_branches": len(ctx.branch_specs),
        "exported_count": len(exported),
        "branches": exported,
    }


def verify_sat_model(
    target_id: str,
    branch_id: int,
    assume_minimal: bool,
    cache_dir: Path,
    model_file: Path,
    branch_tag: str,
    witness_dir: Path,
) -> Dict[str, Any]:
    raw_txt = model_file.read_text(encoding="utf-8", errors="replace")
    if raw_txt.lstrip().startswith("{"):
        parsed = json.loads(raw_txt)
        model = {int(k): bool(v) for k, v in parsed.items()}
    else:
        model = parse_sat_model(raw_txt)

    if target_id == "tiny_sat_ss2_f2_r6":
        T = build_structured_tensor("ss", 2)
        Tc, lifts = concise_reduction(T, 2)
        mp = _canonical_mode_perm(Tc.dims)
        enc = encode_f2_rank(Tc, 6, assume_minimal=False, mode_perm=mp)
        factors_c = decode_factors(enc, model)
        if not verify_decomposition(Tc, factors_c, 2):
            raise RuntimeError("Tiny SAT witness verification FAILED!")
        witness_dir.mkdir(parents=True, exist_ok=True)
        out_path = witness_dir / f"witness_{target_id}.json"
        atomic_write_json(out_path, {
            "target_id": target_id,
            "q": 2,
            "core_rank": 6,
            "peel_cost": 0,
            "core_dims": list(Tc.dims),
            "branch_tag": branch_tag,
            "verified_on_core": True,
            "factors_c": factors_c,
        })
        return {"verified": True, "witness_file": str(out_path)}

    ctx = load_or_build_target_context(target_id, cache_dir)
    enc = _build_enc_for_branch(ctx, branch_id, assume_minimal)
    factors_c = decode_factors(enc, model)
    if not verify_decomposition(ctx.Tc, factors_c, ctx.q):
        raise RuntimeError(f"SAT witness verification FAILED on {target_id}:{branch_tag}!")
    out_path = save_witness(ctx, factors_c, branch_tag, witness_dir)
    try:
        rel = str(out_path.relative_to(REPO_ROOT))
    except ValueError:
        rel = str(out_path)
    return {"verified": True, "witness_file": rel}


def export_tiny_sat_fixture(out_dir: Path) -> Dict[str, Any]:
    """
    Export a tiny guaranteed-SAT tensor-rank instance (`ss` n=2 over F_2 at rank 6,
    since R_{F_2}(ss_2) <= 6) for automated end-to-end SAT witness & cancellation tests.
    """
    T = build_structured_tensor("ss", 2)
    Tc, _ = concise_reduction(T, 2)
    mp = _canonical_mode_perm(Tc.dims)
    enc = encode_f2_rank(Tc, 6, assume_minimal=False, mode_perm=mp)
    out_dir.mkdir(parents=True, exist_ok=True)
    stem = "tiny_sat_ss2_f2_r6_b000_m0"
    body_path = out_dir / f"{stem}.body"
    meta_path = out_dir / f"{stem}.meta.json"
    with open(body_path, "w", encoding="utf-8") as fb:
        fb.writelines(" ".join(map(str, cl)) + " 0\n" for cl in enc.cnf.clauses)
    meta = {
        "target_id": "tiny_sat_ss2_f2_r6",
        "branch_id": 0,
        "assume_minimal": False,
        "q": 2,
        "core_rank": 6,
        "peel_cost": 0,
        "implied_full_lb_if_unsat": 7,
        "n_vars": int(enc.cnf.n_vars),
        "n_base_clauses": len(enc.cnf.clauses),
        "n_total_branches": 1,
        "layout": _extract_var_layout(enc),
    }
    atomic_write_json(meta_path, meta)
    return meta


def init_target_json(target_id: str, cache_dir: Path, run_dir: Path, tmp_dir: Path) -> Dict[str, Any]:
    ctx = load_or_build_target_context(target_id, cache_dir)
    tm = initialize_target_state(target_id, ctx, run_dir, tmp_dir)
    sort_pending_specs(tm["pending_specs"])
    return tm


def parse_args(argv: Optional[Sequence[str]] = None) -> argparse.Namespace:
    p = argparse.ArgumentParser(description="Python bridge for Rust frontier-orch")
    sub = p.add_subparsers(dest="cmd", required=True)

    pe = sub.add_parser("export", help="Export base branch DIMACS body & layout metadata")
    pe.add_argument("--target-id", required=True)
    pe.add_argument("--cache-dir", required=True)
    pe.add_argument("--out-dir", required=True)
    pe.add_argument("--branches", default="", help="Comma-separated branch IDs (default: all)")
    pe.add_argument("--assume-minimal", type=int, default=1, choices=[0, 1])

    pv = sub.add_parser("verify-sat", help="Decode and independently verify a SAT model")
    pv.add_argument("--target-id", required=True)
    pv.add_argument("--branch-id", type=int, required=True)
    pv.add_argument("--assume-minimal", type=int, default=1, choices=[0, 1])
    pv.add_argument("--cache-dir", required=True)
    pv.add_argument("--model-file", required=True)
    pv.add_argument("--branch-tag", required=True)
    pv.add_argument("--witness-dir", required=True)

    pi = sub.add_parser("init-target", help="Initialize fresh target state JSON")
    pi.add_argument("--target-id", required=True)
    pi.add_argument("--cache-dir", required=True)
    pi.add_argument("--run-dir", required=True)
    pi.add_argument("--tmp-dir", required=True)
    pi.add_argument("--out-json", required=True)

    pt = sub.add_parser("export-tiny-sat", help="Export tiny SAT test fixture")
    pt.add_argument("--out-dir", required=True)

    return p.parse_args(argv)


def main() -> int:
    args = parse_args()
    if args.cmd == "export":
        branches = [int(x) for x in args.branches.split(",") if x.strip()] if args.branches else None
        res = export_branches(
            target_id=args.target_id,
            cache_dir=Path(args.cache_dir),
            out_dir=Path(args.out_dir),
            branches=branches,
            assume_minimal=bool(args.assume_minimal),
        )
        print(json.dumps(res))
        return 0

    if args.cmd == "verify-sat":
        res = verify_sat_model(
            target_id=args.target_id,
            branch_id=args.branch_id,
            assume_minimal=bool(args.assume_minimal),
            cache_dir=Path(args.cache_dir),
            model_file=Path(args.model_file),
            branch_tag=args.branch_tag,
            witness_dir=Path(args.witness_dir),
        )
        print(json.dumps(res))
        return 0

    if args.cmd == "init-target":
        tm = init_target_json(
            target_id=args.target_id,
            cache_dir=Path(args.cache_dir),
            run_dir=Path(args.run_dir),
            tmp_dir=Path(args.tmp_dir),
        )
        atomic_write_json(Path(args.out_json), tm)
        print(json.dumps({"target_id": args.target_id, "pending": len(tm["pending_specs"])}))
        return 0

    if args.cmd == "export-tiny-sat":
        res = export_tiny_sat_fixture(Path(args.out_dir))
        print(json.dumps({"target_id": res["target_id"], "n_vars": res["n_vars"], "n_base_clauses": res["n_base_clauses"]}))
        return 0

    return 1


if __name__ == "__main__":
    raise SystemExit(main())
