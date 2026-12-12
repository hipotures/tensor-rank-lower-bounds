#!/usr/bin/env python3
"""Compare the stopped RUN022 and RUN023 journals without modifying either campaign."""
import argparse
from collections import Counter
import json
from pathlib import Path

from benchmark_frontier_resume import weight
from verify_target_closure import audit_tree, load_jsonl_map, sha256_file


def read(path):
    return json.loads(path.read_text())


def compare_specs(paths, name):
    specs = []
    for path, suffix in zip(paths, ('', '_m1')):
        tid = name + suffix
        spec = read(path / 'target_specs_cache' / f'{tid}.json')
        if spec.pop('target_id') != tid:
            raise ValueError(f'Unexpected specification for {tid}')
        specs.append(spec)
    return dict(equal_except_target_id=specs[0] == specs[1],
                default_assume_minimal=[s['default_assume_minimal'] for s in specs])


def inspect(path):
    status = read(path / 'status.json')
    state = read(path / 'state.json')
    if status['state'] != 'STOPPED' or any(t['in_flight'] for t in status['targets'].values()):
        raise ValueError('Use a stopped copy with no jobs in flight')
    with (path / 'status_history.jsonl').open() as stream:
        samples = [s for line in stream if (s := json.loads(line))['pid'] == status['pid']
                   and s['state'] == 'RUNNING']
    occupancy = Counter((s['active_workers'], s['disk_proofs']) for s in samples)
    result = dict(state_sha256=sha256_file(path / 'state.json'), stopped=status['timestamp_utc'],
                  cpu_limit=status['max_cpu_slots'], verify_limit=status['max_verify_concurrent'],
                  initial_free_gib={k: samples[0][k] for k in ('free_tmp_gb', 'free_disk_gb')},
                  samples=[dict(jobs=n, disk_jobs=d, count=c) for (n, d), c in occupancy.items()],
                  targets={})
    cubes = {}
    for tid, t in state['targets'].items():
        verified = load_jsonl_map(path / f'verified_{tid}.jsonl', 'branch_tag')
        if set(verified) != set(t['verified_tags']):
            raise ValueError(f'Inconsistent journal for {tid}')
        files = [path / 'target_specs_cache' / f'{tid}.json',
                 path / f'verified_{tid}.jsonl', path / f'recube_trees_{tid}.jsonl']
        row = dict(status=t['status'], verified=len(verified), cpu_sec=status['targets'][tid]['cpu_sec'],
                   sha256={str(f.relative_to(path)): sha256_file(f) for f in files if f.is_file()})
        result['targets'][tid] = row
        if t['status'] == 'SAT':
            continue  # Status only. Witness files can be outside the supplied directories.
        edges = load_jsonl_map(path / f'recube_trees_{tid}.jsonl', 'parent_tag')
        report, nodes = audit_tree(tid, t['n_base_branches'], verified, edges, t)
        if not report['passed']:
            raise ValueError(f'Tree audit failed for {tid}')
        mass, closed = weight(t, verified, edges)
        row.update(tree_audit=True, roots=t['n_base_branches'], closed_roots=closed,
                   closed_weight=mass, pending=report['pending'], hard_timeouts=report['hard_timeouts'],
                   coverage=sum(v['is_refutation'] for v in verified.values()))
        if tid.startswith('kg3_'):
            for tag, (branch, units, ref, _, minimal) in nodes.items():
                if ref:
                    continue
                key = (branch, tuple(sorted(set(units))), minimal)
                kind = 'verified' if tag in verified else 'split' if tag in edges else 'unresolved'
                if key in cubes and cubes[key] != kind:
                    raise ValueError('Conflicting duplicate KG3 cube')
                cubes[key] = kind
    return result, cubes


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--run022', required=True, type=Path)
    parser.add_argument('--run023', required=True, type=Path)
    args = parser.parse_args()
    paths = (args.run022, args.run023)
    specs = {name: compare_specs(paths, name) for name in ('kg3_f2_r13', 'kt4_d1_f2_r12')}
    if not specs['kg3_f2_r13']['equal_except_target_id']:
        raise ValueError('Cannot compare cubes across different KG3 specifications')
    (a, left), (b, right) = map(inspect, paths)
    counts = Counter((v, right.get(k, 'absent')) for k, v in left.items())
    print(json.dumps(dict(specs=specs, run022=a, run023=b, kg3_unique_ordinary_cubes=[
        dict(run022=x, run023=y, count=n) for (x, y), n in sorted(counts.items())
    ]), indent=2))


if __name__ == '__main__':
    main()
