#!/usr/bin/env python3
"""Paired, censored direct certification pilot. All artifacts stay in private scratch."""
import argparse
import threading
from concurrent.futures import ThreadPoolExecutor, as_completed
import json
import os
from pathlib import Path
import platform
import random
import re
import shutil
import signal
import subprocess
import tempfile
import time

from check_frontier_dimacs import emit, ROOT, TARGET, KG, ENCODING, AUTO_ENCODING
from export_target_base_cnf import verify_sat_model
from verify_target_closure import sha256_file, checker_success, LRAT_CHECK_BIN

STOP = threading.Event()


def monitor_shutdown():
    # Keep the supervisor alive until each private process group is reaped.
    for sig in (signal.SIGINT, signal.SIGTERM, signal.SIGHUP):
        signal.signal(sig, lambda *_: STOP.set())


BIN = ROOT/'work/bin'
KISSAT = ['--unsat', '--vivifyeffort=250', '--reduceint=500', '--seed=0']
CADICAL = ['--unsat', '--modelalllits=true', '--lrat', '--binary=false', '--seed=0']


def stage(args, log, timeout, proof=None, cap=0):
    """Single child, exact wait4 CPU, wall guard and size limit."""
    if STOP.is_set():
        raise InterruptedError("shutdown")
    start = time.monotonic()
    stop = None
    with log.open('wb') as f:
        p = subprocess.Popen(args, stdout=f, stderr=subprocess.STDOUT, start_new_session=True)
        next_check = start
        while True:
            if time.monotonic() >= next_check:
                next_check = time.monotonic() + 1
                if shutil.disk_usage(log.parent).free < 43 * (1<<30):
                    stop = 'disk_reserve'
                with open('/proc/meminfo') as mem:
                    if next(int(l.split()[1]) for l in mem if l.startswith('MemAvailable:')) < 16*(1<<20):
                        stop = 'ram_reserve'
            pid, status, ru = os.wait4(p.pid, os.WNOHANG)
            if pid:
                p.returncode = os.waitstatus_to_exitcode(status)
                break
            if time.monotonic()-start >= timeout:
                stop = 'wall'
            if cap and proof and proof.exists() and proof.stat().st_size > cap:
                stop = 'size'
            if STOP.is_set():
                stop = "interrupted"
            if stop:
                try:
                    os.killpg(p.pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
            time.sleep(.025)
    size = proof.stat().st_size if proof and proof.exists() else 0
    return dict(cpu=ru.ru_utime+ru.ru_stime, wall=time.monotonic()-start, peak_kib=ru.ru_maxrss,
                rc=p.returncode, bytes=size, stop='size' if cap and size > cap else stop)


def certify(a, spec, cnf, tmp, stages):
    drat, lrat, zst, log = [tmp/name for name in ('in.drat','out.lrat','archive.zst','run.log')]
    cap = int((1 << 30)*a.cap)
    if a.arm == 'kissat':
        cmd, proof = [BIN/'kissat', *KISSAT, f'--time={a.timeout}', cnf, drat], drat
    else:
        cmd, proof = [BIN/'cadical', *CADICAL, '-t', str(a.timeout), cnf, lrat], lrat
    s = stages['solve'] = stage(cmd, log, a.timeout, proof, cap)
    text = log.read_text(errors='replace')
    matches = re.findall(r'conflicts:\s+([0-9]+)', text)
    s['conflicts'] = int(matches[-1]) if matches else None
    if s['stop']:
        return 'solve_'+s['stop']
    if s['rc'] == 10:
        before = time.thread_time()
        verify_sat_model(spec['target_id'], spec['branch_id'], spec['assume_minimal'], a.specs, log,
                         spec['branch_tag'], tmp/'witness')
        stages['witness'] = dict(cpu=time.thread_time()-before)
        return 'sat_verified'
    if s['rc'] != 20:
        return 'timeout' if s['rc'] in (0, 124) else 'solver_error'
    if a.arm == 'kissat':
        t = stages['trim'] = stage([BIN/'drat-trim', cnf, drat, '-L', lrat, '-t','600'],
                                    log, 610, lrat, cap)
        if t['stop']:
            return 'trim_'+t['stop']
        if t['rc'] or not checker_success(log.read_text(errors='replace')):
            return 'trim_error'
    check = stages['check'] = stage([LRAT_CHECK_BIN,cnf,lrat], log, 600)
    if check['rc'] or not checker_success(log.read_text(errors='replace')):
        return 'check_error'
    z = stages['compress'] = stage(['zstd','-q','-3','-T1',lrat,'-o',zst], log,120,zst)
    if z['rc'] or not z['bytes']:
        return 'compression_error'
    start = time.thread_time()
    with zst.open('rb') as f:
        os.fsync(f.fileno())
    stages['hash'] = dict(raw_sha=sha256_file(lrat), archive_sha=sha256_file(zst),
                          cpu=time.thread_time()-start)
    return 'unsat_verified'


def evaluate(a, folder, index, case, metric):
    stages = {}
    row = dict(index=index, panel=case['panel'], target=case['spec']['target_id'],
               encoding=case['encoding'] or 'base', stratum=case['stratum'],
               generation=metric, stages=stages, children=0)
    start = time.monotonic()
    with tempfile.TemporaryDirectory(dir=folder) as td:
        try:
            row['outcome'] = certify(a,case['spec'],folder/f'{index}.cnf',Path(td),stages)
        except Exception as exc:
            row.update(outcome='error', error=str(exc)[:240])
    row['wall_sec'] = metric['wall_sec'] + time.monotonic()-start
    row['cpu_sec'] = metric['cpu_sec'] + sum(x['cpu'] for x in stages.values())
    row['weight'] = case['weight'] if row['outcome'] == 'unsat_verified' else 0.0
    return row


def variants(a, panel):
    for i, leaf in enumerate(panel['rows']):
        tid = leaf['spec']['target_id']
        if a.target and tid not in a.target or a.stratum and leaf['stratum'] not in a.stratum:
            continue
        for encoding in [None, ENCODING, AUTO_ENCODING] + ([KG] if tid == TARGET else []):
            if a.encoding and (encoding or 'base') not in a.encoding:
                continue
            yield dict(leaf, panel=i,encoding=encoding)


def metadata(a):
    def version(*cmd):
        return subprocess.check_output(cmd,text=True).strip()
    return dict(commit=version('git','rev-parse','HEAD'), platform=platform.platform(),
                cpu=next(x.split(':',1)[1].strip() for x in Path('/proc/cpuinfo').read_text().splitlines()
                         if x.startswith('model name')), slots=16, seed=0,
                tools={k:sha256_file(LRAT_CHECK_BIN if k=='lrat-check' else BIN/k) for k in ('kissat','cadical','lrat-check','drat-trim')},
                versions={k:version(BIN/k,'--version') for k in ('kissat','cadical')},
                zstd=version('zstd','--version'), binary=sha256_file(a.binary), panel=sha256_file(a.panel),
                arm=a.arm, flags=KISSAT if a.arm == 'kissat' else CADICAL,
                timeout_sec=a.timeout, cap_gib=a.cap, python=platform.python_version())


def main():
    monitor_shutdown()
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ('binary','specs','panel','out'):
        parser.add_argument('--'+key, type=Path, required=True)
    for key in ('encoding','stratum','target'):
        parser.add_argument('--'+key,action='append')
    parser.add_argument('--arm', choices=['kissat','cadical'], default='kissat')
    parser.add_argument('--timeout', type=int, default=12)
    parser.add_argument('--cap', type=float, default=1.5)
    a = parser.parse_args()
    if not (a.timeout>0 and 0<a.cap<=8):
        parser.error('positive timeout and cap up to 8 GiB required')
    a.binary, a.specs = a.binary.resolve(), a.specs.resolve()
    data = metadata(a)
    panel = json.loads(a.panel.read_text())
    cases = list(variants(a,panel))
    if not cases:
        parser.error('Empty panel selection')
    if a.out.exists():
        parser.error('Use a new output file')
    with tempfile.TemporaryDirectory(dir=ROOT/'work') as td:
        tmp = Path(td).resolve()
        target = tmp/'leaves'
        random.Random(panel['seed']).shuffle(cases)
        cases.sort(key=lambda c:(c['stratum'] not in ('TIMEOUT','pending','LRAT_SIZE_CAP','hard'),
                                 -int(c['spec']['target_id'].split('_r')[1].split('_')[0])))
        # Prime base and templates separately, including the first cold write.
        unique = {}
        for case in cases:
            s = case['spec']
            unique.setdefault((s['target_id'],s['branch_id'],s['assume_minimal'],case['encoding']),case)
        pre = list(unique.values())
        metrics = emit(a.binary,pre+cases,a.specs,tmp/'base',target)
        data['cold'] = [dict(target=c['spec']['target_id'],branch=c['spec']['branch_id'],**m)
                        for c,m in zip(pre,metrics)]
        assert all(not m['cold_template'] for m in metrics[len(pre):])
        print(f'{len(cases)} trials, {len(pre)} cold writes', flush=True)
        start = time.monotonic()
        rows = []
        # At most 16 jobs. Limit worst-case raw/converted/archive overlap.
        safe = int((shutil.disk_usage(tmp).free / 2**30 - 12) / (3.1*a.cap))
        if safe < min(16,len(cases)):
            parser.error('Insufficient worst-case disk headroom for this panel')
        with ThreadPoolExecutor(16) as pool:
            jobs = [pool.submit(evaluate,a,target,i+len(pre),c,metrics[i+len(pre)])
                    for i,c in enumerate(cases)]
            for job in as_completed(jobs):
                rows.append(job.result())
                if len(rows)%16 == 0:
                    print(len(rows),round(time.monotonic()-start,1), flush=True)
        data['pipeline_wall'] = time.monotonic()-start
        data['pipeline_cpu'] = sum(r['cpu_sec']-r['generation']['cpu_sec'] for r in rows)
        data['rows'] = sorted(rows,key=lambda x:x['index'])
        a.out.write_text(json.dumps(data,separators=(',',':'))+'\n')
        print('effective parallelism',data['pipeline_cpu']/data['pipeline_wall'])


if __name__ == '__main__':
    main()
