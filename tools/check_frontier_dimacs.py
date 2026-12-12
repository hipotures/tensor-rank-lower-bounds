#!/usr/bin/env python3
"""Compare Rust production DIMACS with independent Python replay, including restart."""
import argparse
import json
from pathlib import Path
import subprocess
import tempfile

from contraction_tight import ENCODING, AUTO_ENCODING
from experimental_kg3_tight_cnf import ENCODING as KG, TARGET
from overnight_frontier_orchestrator import load_or_build_target_context
from verify_target_closure import write_cnf_for_node, sha256_file

ROOT = Path(__file__).resolve().parents[1]
TARGETS = [TARGET, "ss3_f2_r11", "kg3_f2_r13", "kt4_d1_f2_r12", "kt4_d1_f2_r12_m1"]


def emit(binary, cases, specs, bases, out, *, reject=False):
    request = out.with_suffix(".json")
    request.write_text(json.dumps(cases))
    p = subprocess.run([binary, "emit-fixtures", "--cases", request, "--specs-cache-dir", specs,
                        "--base-cache-dir", bases, "--out", out], capture_output=True, text=True,
                       timeout=300, cwd=ROOT)
    if reject:
        if p.returncode != 1 or 'ERROR:' not in p.stderr:
            raise RuntimeError(f"Expected clean rejection, got {p.returncode}: {p.stderr[:250]}")
        return
    if p.returncode:
        raise RuntimeError(p.stderr[:500])
    return json.loads((out/"metrics.json").read_text())


def check(binary, specs, tmp):
    cases = []
    contexts = {}
    bases = tmp / "bases"
    for tid in TARGETS + ["ss2_f3_r5"]:
        ctx = contexts[tid] = load_or_build_target_context(tid, specs)
        for bid, minimal in [(0, True), (len(ctx.branch_specs)-1, False)]:
            for enc in ([None, ENCODING, AUTO_ENCODING] if ctx.q == 2 else [None]):
                spec = dict(target_id=tid, branch_id=bid, assume_minimal=minimal,
                            branch_tag=f"{tid}_b{bid:03d}", cube_lits=[-2, 3])
                cases.append(dict(spec=spec, encoding=enc))
                if tid == TARGET and enc is None and minimal:
                    cases.append(dict(spec=spec, encoding=KG))
        cases.append(dict(spec=dict(spec, is_refutation=True, refute_cubes=[[4], [-4]])))
    first = emit(binary, cases, specs, bases, tmp/"first")
    again = emit(binary, cases, specs, bases, tmp/"again")
    hashes = []
    for case, a, b in zip(cases, first, again, strict=True):
        s = case["spec"]
        tid = s["target_id"]
        ctx = contexts[tid]
        cnf = tmp/"python.cnf"
        write_cnf_for_node(ctx.q, ctx.Tc, ctx.core_rank, ctx.mode_perm, ctx.branch_specs[s['branch_id']],
                           s['cube_lits'], s.get('is_refutation', False), s.get('refute_cubes', []), cnf,
                           s['assume_minimal'], case.get('encoding'))
        if not (a['sha256'] == b['sha256'] == sha256_file(cnf)):
            raise ValueError(f"Rust/restart/replay mismatch: {case}")
        hashes.append(dict(**case, sha256=a['sha256'], n_vars=a['vars'], n_clauses=a['clauses']))
    for i, bad in enumerate([dict(cases[0], encoding="unknown-v8"), dict(cases[-1], encoding=ENCODING),
                             dict(cases[-2], encoding=AUTO_ENCODING),
                             dict(spec=dict(cases[0]['spec'], cube_lits=[first[0]['vars']+1]))]):
        emit(binary, [bad], specs, bases, tmp/f"invalid{i}", reject=True)
    for i, suffix in enumerate(['body', 'meta.json']):
        path = bases / f"{TARGET}_b000_m1.{suffix}"
        good = path.read_bytes()
        if suffix == 'body':
            # Syntactically valid corruption, invisible to structural DIMACS validation.
            path.write_bytes(good.replace(b'-', b'', 1))
        else:
            path.write_text(json.dumps(dict(json.loads(good), branch_id=3)))
        emit(binary, [cases[2]], specs, bases, tmp/f"corrupt{i}", reject=True)
        path.write_bytes(good)
    return hashes


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--binary', type=Path, default=ROOT/'crates/frontier-orch/target/release/frontier-orch')
    ap.add_argument('--specs', type=Path, required=True, help='Private test cache')
    ap.add_argument('--out', type=Path, required=True)
    args = ap.parse_args()
    with tempfile.TemporaryDirectory(dir=ROOT/'work') as td:
        hashes = check(args.binary.resolve(), args.specs.resolve(), Path(td))
    args.out.write_text(json.dumps(hashes, indent=2)+'\n')
    print(f"{len(hashes)} identical production/restart/replay CNFs, 6 expected rejections")
