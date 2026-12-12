#!/usr/bin/env python3
"""Build a deterministic stratified ordinary-leaf panel from read-only checkpoint copies."""
from argparse import ArgumentParser
from collections import Counter
import json
from pathlib import Path
import random

from check_frontier_dimacs import TARGETS
from verify_target_closure import audit_tree, load_jsonl_map, sha256_file


def stratify(run, tid, rng, count):
    st = json.loads((run/'state.json').read_text())['targets'][tid]
    ver = load_jsonl_map(run/f'verified_{tid}.jsonl', 'branch_tag')
    edges = load_jsonl_map(run/f'recube_trees_{tid}.jsonl', 'parent_tag')
    audit, nodes = audit_tree(tid, st['n_base_branches'], ver, edges, st)
    if not audit['passed']:
        raise ValueError(f"{tid} needs checkpoint recovery before sampling")
    weights = {}

    def walk(tag, value):
        weights[tag] = value
        if tag in edges:
            e = edges[tag]
            cubes = e['cubes']
            disjoint = all(set(c).intersection(-x for x in d)
                           for i, c in enumerate(cubes) for d in cubes[:i])
            for child in e['child_tags']:
                walk(child, value / len(cubes) if disjoint and e['ref_tag'] in ver else 0)

    for i in range(st['n_base_branches']):
        walk(f'{tid}_b{i:03d}', 1.0)
    groups = {}
    for tag, (bid, units, ref, _, minimal) in nodes.items():
        if ref or not units:
            continue
        if tag in ver:
            rec = ver[tag]
            if rec.get('cnf_encoding'):
                group = 'tight-fast' if rec['cpu_sec'] < 1 else 'tight-slow'
            else:
                group = 'easy' if rec['cpu_sec'] < 1 else 'medium' if rec['cpu_sec'] < 15 else 'hard'
        elif tag in edges:
            group = edges[tag].get('reason')
        else:
            group = 'pending'
        if group in ('easy','medium','hard','tight-fast','tight-slow','TIMEOUT','LRAT_SIZE_CAP','pending'):
            groups.setdefault(group, []).append(tag)
    seen = Counter()
    for group in sorted(groups):
        pool = groups[group]
        rng.shuffle(pool)
        for _ in range(min(count, len(pool))):
            tag = min(pool, key=lambda x: (seen[nodes[x][0]], seen[len(nodes[x][1]), group]))
            pool.remove(tag)
            bid, units, _, _, minimal = nodes[tag]
            seen[bid] += 1
            seen[len(units), group] += 1
            yield dict(stratum=group, weight=weights[tag], historic_cpu=ver.get(tag, {}).get('cpu_sec'),
                       spec=dict(target_id=tid, branch_id=bid, branch_tag=tag, cube_lits=units,
                                 assume_minimal=minimal, rec_level=tag.count('_R')))


def panel(a):
    kg, ss, kg2, kt, kt2 = TARGETS
    rng = random.Random(a.seed)
    for src, name, targets in [(a.run023, kg, [kg, kg2]), (a.run022, ss, [ss])]:
        for row in stratify(src, name, rng, a.count):
            for target in targets:
                spec = row['spec']
                yield dict(row, spec=dict(spec, target_id=target,
                                          branch_tag=spec['branch_tag'].replace(name, target)))
    # KT solved at root in RUN023. Sample ordinary root branches, including the SAT branch.
    verified = load_jsonl_map(a.run023/f'verified_{kt2}.jsonl', 'branch_tag')
    present = {x['branch_id'] for x in verified.values()}
    sat, = set(range(16)) - present
    branches = [sat] + rng.sample(sorted(present), min(15, 3*a.count))
    for bid in branches:
        for tid in (kt, kt2):
            yield dict(stratum='SAT-root' if bid == sat else 'UNSAT-root', weight=1,
                       spec=dict(target_id=tid, branch_id=bid, branch_tag=f'{tid}_b{bid:03d}',
                                 cube_lits=[], assume_minimal=True, rec_level=0))


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    for key in ('run022', 'run023', 'out'):
        p.add_argument('--'+key, type=Path, required=True)
    p.add_argument('--count', type=int, default=2)
    p.add_argument('--seed', type=int, default=221223)
    args = p.parse_args()
    rows = list(panel(args))
    hashes = {r.name: sha256_file(r/'state.json') for r in (args.run022, args.run023)}
    args.out.write_text(json.dumps(dict(seed=args.seed, checkpoints=hashes, rows=rows), indent=2)+'\n')
    print(Counter(r['spec']['target_id'] for r in rows))
