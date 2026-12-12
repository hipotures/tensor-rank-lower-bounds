#!/usr/bin/env python3
"""Compare stopped campaign copies. Only read the archive to validate recorded digests."""
from argparse import ArgumentParser
from collections import Counter
import json
from pathlib import Path
from check_frontier_resume import proof_state,read
from verify_target_closure import sha256_file


def compare(before,after,archive):
    first,_,v0,e0=proof_state(before)
    last,_,v1,e1=proof_state(after)
    tid=first['target_id']
    if last['target_id']!=tid:
        raise ValueError('Different active targets')
    for prefix in ('verified','recube_trees'):
        path=f'{prefix}_{tid}.jsonl'
        if not (after/path).read_bytes().startswith((before/path).read_bytes()):
            raise ValueError(f'History rewritten in {path}')
    new=[r for k,r in v1.items() if k not in v0]
    n=0
    size=0
    for tag,r in v1.items():
        if not r.get('lrat_zst_bytes'):
            continue
        path=archive/tid/(tag+'.lrat.zst')
        if path.stat().st_size!=r['lrat_zst_bytes'] or sha256_file(path)!=r['lrat_zst_sha256']:
            raise ValueError(f'Archive mismatch {tag}')
        n+=1
        size+=r['lrat_zst_bytes']
    changes=[e for k,e in e1.items() if k not in e0]
    pending_delta=sum(e['n_cubes'] for e in changes)-len(new)
    if len(first['pending_specs'])+pending_delta!=len(last['pending_specs']):
        raise ValueError('Pending balance mismatch')
    status=read(after/'status.json')
    return dict(target=tid,state=status['state'],before=sha256_file(before/'state.json'),
                after=sha256_file(after/'state.json'),verified=[len(v0),len(v1)],splits=[len(e0),len(e1)],
                added_child_widths=Counter(e['n_cubes'] for e in changes),
                pending=[len(t['pending_specs']) for t in (first,last)],
                added_by_encoding=Counter(r.get('cnf_encoding') or 'base' for r in new),
                new_coverage=sum(r['is_refutation'] for r in new),new_archives=sum(bool(r['lrat_zst_bytes']) for r in new),
                new_bytes=sum(r['lrat_zst_bytes'] for r in new),existing_prefixes_intact=True,
                compressed_sha256_checked=n,archive_bytes=size,hard=len(last['hard_timeout_specs']),
                cpu_added=last['total_cpu_sec']-first['total_cpu_sec'],
                closure=status['targets'][tid].get('certified_closure'))


if __name__=='__main__':
    p=ArgumentParser(description=__doc__)
    for key in ('before','after','archive','out'):
        p.add_argument('--'+key,type=Path,required=True)
    a=p.parse_args()
    result=compare(a.before,a.after,a.archive)
    a.out.write_text(json.dumps(result,indent=2)+'\n')
    print(result)
