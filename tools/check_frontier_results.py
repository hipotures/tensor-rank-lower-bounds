#!/usr/bin/env python3
"""Check the published KT4 witness and SS3 proof tree without a local campaign."""
from pathlib import Path
import json

from verify_target_closure import (
    REPO_ROOT, audit_tree, load_jsonl_map, rebuild_target_context, sha256_file,
)
from sat_tensor_rank import verify_decomposition
from structured_tensors import build_structured_tensor

RESULTS = REPO_ROOT / 'runs/2026-12-12-frontier-validation'


def read(path):
    return json.loads(path.read_text())


def check_witness(witness, tid):
    ctx = rebuild_target_context(tid)
    factors = witness['factors_c']
    if (ctx.core_rank != witness['core_rank'] or ctx.q != witness['q']
            or ctx.peel_cost != witness['peel_cost'] or list(ctx.Tc.dims) != witness['core_dims']
            or len(factors) != 3 or [len(m) for m in factors] != list(ctx.Tc.dims)
            or any(len(row) != ctx.core_rank or any(type(v) is not int or v not in (0, 1) for v in row)
                   for m in factors for row in m)
            or not verify_decomposition(ctx.Tc, factors, ctx.q)):
        raise ValueError(f'Invalid witness for {tid}')


def check_ss3():
    tid = 'ss3_f2_r11'
    tensors = [build_structured_tensor(op, 3).mod(2) for op in ('ss', 'sw', 'ww')]
    if any(t.dims != tensors[0].dims or t.entries != tensors[0].entries for t in tensors[1:]):
        raise ValueError('SS3, SW3 and WW3 differ over F2')
    folder = RESULTS / 'ss3'
    source = read(RESULTS / 'hosts.json')['run022']['targets'][tid]
    for path, digest in source['sha256'].items():
        if sha256_file(folder / path) != digest:
            raise ValueError(f'Journal or specification changed at {path}')
    ctx = rebuild_target_context(tid)
    specs = read(folder / 'target_specs_cache' / f'{tid}.json')
    if json.loads(json.dumps(ctx.branch_specs)) != specs['branch_specs']:
        raise ValueError('SS3 branch geometry mismatch')
    state = read(folder / 'state.json')['targets'][tid]
    verified = load_jsonl_map(folder / f'verified_{tid}.jsonl', 'branch_tag')
    edges = load_jsonl_map(folder / f'recube_trees_{tid}.jsonl', 'parent_tag')
    report, _ = audit_tree(tid, len(ctx.branch_specs), verified, edges, state,
                           default_minimal=ctx.default_assume_minimal)
    if (not report['passed'] or report['hard_timeouts'] or report['pending']
            or report['imported_closed_nodes'] or state['status'] != 'UNSAT_LRAT'
            or set(state['verified_tags']) != set(verified)
            or any(r['lrat_verified'] is not True for r in verified.values())):
        raise ValueError('SS3 proof tree is incomplete')
    return dict(roots=report['n_roots'], records=len(verified), splits=len(edges),
                ordinary=sum(not r['is_refutation'] for r in verified.values()),
                archived_per_journal=sum(bool(r.get('lrat_zst_path')) for r in verified.values()),
                equal_mod_2=["ss3", "sw3", "ww3"], full_lrat_replay=False)


if __name__ == '__main__':
    path = RESULTS / 'witnesses/witness_kt4_d1_f2_r12_m1.json'
    witness = read(path)
    targets = ['kt4_d1_f2_r12', 'kt4_d1_f2_r12_m1']
    for tid in targets:
        check_witness(witness, tid)
    print(json.dumps(dict(kt4_witness_sha256=sha256_file(path), verified_on=targets,
                          ss3_tree=check_ss3()), indent=2))
