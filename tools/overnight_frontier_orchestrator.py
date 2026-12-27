#!/usr/bin/env python3
"""
Overnight Autonomous Frontier SAT/LRAT Campaign Orchestrator (Run 016).

Pure Python 3 stdlib orchestration over the repository's verified SAT/LRAT
tensor-rank engine (`code/sat_tensor_rank.py`, `code/peeling.py`,
`code/structured_tensors.py`).

Features:
- 4-target priority queue (+ wt3_f3_r7 overflow) with zero-recomputation
  resumption from Run 010 checkpoints and atomic `state.json` persistence.
- 16-worker parallel pool with LPT ordering and idle-core backfill across
  priority tiers so CPU utilization stays near 100%.
- Adaptive straggler re-cubing: when a leaf exceeds its soft timeout (or raw
  LRAT safety size cap), CaDiCaL is cleanly terminated, `march_cu` splits the
  leaf into sub-cubes, the cube-exhaustiveness refutation is immediately solved
  and `lrat-check`-verified inline, and child leaves are enqueued.
- Zero-trust inline verification & disk hygiene:
  * CaDiCaL 3.1.0 is ALWAYS invoked with `--modelalllits=true` (prevents
    arminbiere/cadical#229) plus full-model completeness guard.
  * SAT witnesses are immediately decoded, verified against the tensor
    independently, saved to `results/witnesses/`, and sibling workers on that
    target are signalled to stop immediately.
  * UNSAT proofs are checked with `lrat-trim` (if installed) -> `lrat-check`
    -> compressed with `zstd -9` -> raw `.lrat` and `.cnf` deleted immediately.
  * Ephemeral `.cnf`/raw `.lrat` files run on tmpfs (`/tmp/run016_cadical_scratch`)
    with strict cleanup and per-worker raw LRAT size cap so neither `/tmp` nor
    `/home/user` can ever fill.
  * Disk-space guardrail pauses cleanly with `DISK_LOW` if free disk < 20 GB.
"""

from __future__ import annotations

import argparse
import contextlib
import datetime
import fcntl
import hashlib
import json
import os
import random
import re
import shutil
import signal
import subprocess
import sys
import time
import uuid
from concurrent.futures import FIRST_COMPLETED, Future, ProcessPoolExecutor, wait
from pathlib import Path
from typing import Any, Dict, Iterator, List, Optional, Set, Tuple

REPO_ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO_ROOT / "code"))

from peeling import (
    apply_peel_step,
    apply_verified_lossy_chain,
    build_rect_matmul_tensor,
    find_corner_peels,
    recursive_lossless_peel,
    verify_peel_step,
)
from sat_tensor_rank import (
    CADICAL_BIN,
    KISSAT_BIN,
    LRAT_CHECK_BIN,
    MARCH_CU_BIN,
    _canonical_mode_perm,
    build_orbit_branch_specs,
    build_orbit_branch_specs_from_gens,
    build_verified_aut_generators,
    compute_modeA_orbits,
    decode_factors,
    discover_small_tensor_auts,
    encode_f2_rank,
    encode_f3_rank,
    generate_march_cubes,
    generate_tautology_cubes,
    lift_factors,
    parse_cadical_stats,
    parse_sat_model,
    verify_decomposition,
)
from structured_tensors import (
    IntTensor,
    MUL_OPS,
    T_OPS,
    build_structured_tensor,
    concise_reduction,
    permute_tensor,
)

ZSTD_BIN = shutil.which("zstd") or "/usr/bin/zstd"
DRAT_TRIM_BIN = (
    str(REPO_ROOT / "work/bin/drat-trim")
    if (REPO_ROOT / "work/bin/drat-trim").exists()
    else (shutil.which("drat-trim") or "")
)
LRAT_TRIM_BIN = shutil.which("lrat-trim") or (
    str(REPO_ROOT / "work/bin/lrat-trim")
    if (REPO_ROOT / "work/bin/lrat-trim").exists()
    else None
)

RUN010_CKPT = (
    REPO_ROOT
    / "runs/2026-12-06-final-surgical-closers/results/run010_checkpoint.json"
)
RUN009_P2C = (
    REPO_ROOT
    / "runs/2026-12-06-checkpoint-closers-f2-f3/results/phase2c_surgical_results.json"
)

DEFAULT_TARGET_ORDER = [
    "ss3_f2_r10",
    "kg3_f2_r12",
    "st3_f3_r7",
    "kt4_d1_f2_r11",
    "wt3_f3_r7",
]

TARGET_PRIORITY = {
    "ss3_f2_r10": 1000,
    "kg3_f2_r12": 800,
    "st3_f3_r7": 600,
    "kt4_d1_f2_r11": 400,
    "wt3_f3_r7": 200,
}

_STRUCTURED_TARGET_RE = re.compile(
    r"^(?P<op>[a-z]{2})(?P<n>[1-9]\d*)(?:_(?P<peel>ll|pp|d[1-9]\d*))?"
    r"_f(?P<q>[23])_r(?P<rank>[1-9]\d*)(?:_m(?P<am>[01]))?$"
)
_RECT_TARGET_RE = re.compile(
    r"^(?:mm|rect_?)?(?P<n1>[1-9]\d*)x(?P<n2>[1-9]\d*)x(?P<n3>[1-9]\d*)"
    r"(?:_(?P<peel>ll|pp|d[1-9]\d*))?_f(?P<q>[23])_r(?P<rank>[1-9]\d*)(?:_m(?P<am>[01]))?$"
)


def _parse_generic_target_id(target_id: str) -> Optional[Dict[str, Any]]:
    """
    Parse any target_id of the form:
      - `<op><n>[_<peel>]_f<q>_r<rank>[_m<0|1>]` for any op in MUL_OPS | T_OPS
      - `[mm|rect_]<n1>x<n2>x<n3>[_<peel>]_f<q>_r<rank>[_m<0|1>]` for rectangular MM
    where `<peel>` is optional (`ll`, `pp`, or `d<k>`), `q` in {2, 3}, `rank >= 1`,
    and optional `_m0`/`_m1` explicitly overrides `assume_minimal`.
    """
    m = _STRUCTURED_TARGET_RE.match(target_id)
    if m:
        op = m.group("op")
        n = int(m.group("n"))
        if (op not in MUL_OPS and op not in T_OPS) or n < 2:
            return None
        return {
            "kind": "structured",
            "op": op,
            "n": n,
            "peel": m.group("peel"),
            "q": int(m.group("q")),
            "rank": int(m.group("rank")),
            "am": None if m.group("am") is None else bool(int(m.group("am"))),
        }
    m = _RECT_TARGET_RE.match(target_id)
    if m:
        return {
            "kind": "rect",
            "dims_mm": (int(m.group("n1")), int(m.group("n2")), int(m.group("n3"))),
            "peel": m.group("peel"),
            "q": int(m.group("q")),
            "rank": int(m.group("rank")),
            "am": None if m.group("am") is None else bool(int(m.group("am"))),
        }
    return None


def _is_prev_rank_certified_unsat(parsed: Dict[str, Any]) -> bool:
    """Return True iff the exact same tensor core at rank (r - 1) has a certified UNSAT_LRAT state."""
    prev_r = int(parsed["rank"]) - 1
    if prev_r < 1:
        return True
    q = int(parsed["q"])
    peel = parsed["peel"]
    if parsed["kind"] == "structured":
        stem = f"{parsed['op']}{parsed['n']}"
        stems = [f"{stem}_{peel}" if peel else stem]
        if peel == "pp" and parsed["op"] in ("st", "wt") and parsed["n"] == 3 and q == 3:
            stems.append(stem)  # Run 016/020 alias: st3_f3_r7 / wt3_f3_r7
    else:
        n1, n2, n3 = parsed["dims_mm"]
        base = f"{n1}x{n2}x{n3}"
        stems = [f"{p}{base}_{peel}" if peel else f"{p}{base}" for p in ("", "mm", "rect", "rect_")]

    candidates: Set[str] = set()
    for st in stems:
        candidates.add(f"{st}_f{q}_r{prev_r}")
        candidates.add(f"{st}_f{q}_r{prev_r}_m0")
        candidates.add(f"{st}_f{q}_r{prev_r}_m1")

    runs_dir = REPO_ROOT / "runs"
    if runs_dir.exists():
        for state_path in runs_dir.glob("*/state.json"):
            try:
                data = json.loads(state_path.read_text(encoding="utf-8"))
            except Exception:
                continue
            targets = data.get("targets") or {}
            for cid in candidates:
                tm = targets.get(cid)
                if isinstance(tm, dict) and tm.get("status") in ("UNSAT_LRAT", "UNSAT_LRAT_CERTIFIED"):
                    return True
    return False


def _apply_generic_peel(T: IntTensor, q: int, peel: Optional[str], op: Optional[str], n: Optional[int]) -> Tuple[IntTensor, Optional[Any], int]:
    """Return (Tc, lifts_or_None, peel_cost) for unpeeled, lossless (`ll`), `pp`, or `d<k>`."""
    if peel is None:
        Tc, lifts = concise_reduction(T, q)
        return Tc, lifts, 0
    if peel == "ll":
        ch = apply_verified_lossy_chain(T, q, [], initial_lossless=True)
        return ch["Tc_core"], None, int(ch["total_cost"])
    if peel == "pp" and op in ("st", "wt") and n == 3 and q == 3:
        ch = apply_verified_lossy_chain(T, q, [(1, 5), (0, 0)], initial_lossless=True)
        return ch["Tc_core"], None, int(ch["total_cost"])
    if peel == "d1" and op == "kt" and n == 4 and q == 2:
        ch = apply_verified_lossy_chain(T, q, [(0, 0)], initial_lossless=True)
        return ch["Tc_core"], None, int(ch["total_cost"])

    n_steps = 2 if peel == "pp" else int(peel[1:])
    cur = T.mod(q)
    cur, total_cost, _certs, _ = recursive_lossless_peel(cur, q)
    for _ in range(n_steps):
        cands = find_corner_peels(cur, q, lossless_only=False)
        if not cands:
            raise ValueError(f"No valid corner peel available for {T.name} mod {q} (peel={peel})")
        best = max(cands, key=lambda p: (p.rank_r0, int(p.is_lossless), -p.mode_x, -p.idx_x))
        assert verify_peel_step(cur, best), f"Peel verification failed on {T.name} mod {q}"
        total_cost += int(best.rank_r0)
        cur = apply_peel_step(cur, best)
        cur, ll_c, _ll_certs, _ = recursive_lossless_peel(cur, q)
        total_cost += int(ll_c)
    Tc, _ = concise_reduction(cur, q)
    return Tc, None, int(total_cost)


def _build_generic_branch_specs(
    parsed: Dict[str, Any],
    Tc: IntTensor,
    lifts: Optional[Any],
    mp: Tuple[int, int, int],
) -> Tuple[List[Dict[str, Any]], Dict[str, Any]]:
    """Build sound orbit branch specs for an arbitrary tensor, falling back cleanly for huge dA."""
    q = int(parsed["q"])
    Tp = permute_tensor(Tc, mp)
    dA, dB, dC = Tp.dims
    n_proj_A = (q ** dA - 1) // (q - 1)
    n_proj_B = (q ** dB - 1) // (q - 1)

    if n_proj_A > 1024:
        return (
            [{
                "a_orbit_idx": None,
                "b_orbit_idx": None,
                "fixed_A0": None,
                "fixed_B0": None,
                "forbidden_A_vecs": [],
                "forbidden_B_vecs": [],
                "a_orbit_size": None,
                "b_orbit_size": None,
            }],
            {
                "n_aut_gens": 0,
                "group_closure_size": 0,
                "effective_group_order": 1,
                "mode_swap_active": False,
                "n_a_orbits": 0,
                "a_orbit_sizes": [],
                "n_total_branches": 1,
                "orbit_branching_skipped": True,
            },
        )

    gens: List[Any] = []
    if parsed["kind"] == "structured" and parsed["peel"] is None and lifts is not None and parsed["n"] <= 5:
        gens = build_verified_aut_generators(parsed["op"], parsed["n"], q, Tc, lifts, mp)
    elif dA + dB + dC <= 24:
        gens = discover_small_tensor_auts(Tp, q)

    orbits_A = compute_modeA_orbits(dA, q, gens)
    split_B = list(range(min(len(orbits_A), 4))) if (len(orbits_A) <= 8 and n_proj_B <= 512) else []
    max_group = 30000 if dA <= 4 else 8192
    return build_orbit_branch_specs_from_gens(
        Tc, q, mp, gens,
        split_B_orbit_indices=split_B,
        max_b_orbits_per_a=128,
        max_group_elements=max_group,
        use_mode_swap=True,
    )


# ---------------------------------------------------------------------------
# Atomic JSON & Utility Helpers
# ---------------------------------------------------------------------------

def utc_now_iso() -> str:
    return datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def atomic_write_json(path: Path, data: Any, compact: bool = False) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_name(f"{path.name}.{os.getpid()}.{uuid.uuid4().hex[:8]}.tmp")
    with open(tmp, "w", encoding="utf-8") as f:
        if compact:
            json.dump(data, f, separators=(",", ":"))
        else:
            json.dump(data, f, indent=2)
        f.flush()
        os.fsync(f.fileno())
    os.replace(tmp, path)


def append_jsonl(path: Path, record: Dict[str, Any]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    with open(path, "a", encoding="utf-8") as f:
        f.write(json.dumps(record, separators=(",", ":")) + "\n")


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        while True:
            chunk = f.read(1 << 20)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def free_gb(path: Path) -> float:
    path.mkdir(parents=True, exist_ok=True)
    usage = shutil.disk_usage(path)
    return round(usage.free / (1024 ** 3), 3)


def dir_size_bytes(path: Path) -> int:
    if not path.exists():
        return 0
    total = 0
    for root, _, files in os.walk(path):
        for fn in files:
            try:
                total += os.path.getsize(os.path.join(root, fn))
            except OSError:
                pass
    return total


def enforce_lrat_archive_budget(
    lrat_dir: Path,
    max_archive_gb: float,
    run_dir: Path,
    protected_targets: Optional[Set[str]] = None,
) -> Tuple[int, float]:
    """
    Keep total `.lrat.zst` footprint under `max_archive_gb` by pruning the largest
    already-verified non-refutation `.lrat.zst` files (whose `lrat-check` PASS and
    `raw_lrat_sha256` are already persisted in `verified_<tid>.jsonl`).
    Files under `protected_targets` (e.g. already-closed `ss3_f2_r10`) are never pruned.
    Returns (n_pruned, freed_gb).
    """
    if max_archive_gb <= 0 or not lrat_dir.exists():
        return 0, 0.0
    protected = protected_targets or set()
    max_bytes = int(max_archive_gb * (1024 ** 3))
    target_bytes = int(max_bytes * 0.85)

    entries: List[Tuple[int, bool, bool, Path]] = []
    total = 0
    for root, _, files in os.walk(lrat_dir):
        rel_parts = Path(root).relative_to(lrat_dir).parts
        is_protected = bool(rel_parts and rel_parts[0] in protected)
        for fn in files:
            if not fn.endswith(".lrat.zst"):
                continue
            p = Path(root) / fn
            try:
                sz = p.stat().st_size
            except OSError:
                continue
            total += sz
            is_ref = fn.endswith("_ref.lrat.zst")
            entries.append((sz, is_ref, is_protected, p))

    if total <= max_bytes:
        return 0, 0.0

    # Prune largest non-refutation, non-protected files first (refutations & closed targets kept!)
    entries.sort(key=lambda x: (1 if (x[1] or x[2]) else 0, -x[0]))
    pruned = 0
    freed = 0
    prune_log = run_dir / "pruned_lrat_archives.jsonl"
    for sz, is_ref, is_protected, p in entries:
        if total <= target_bytes:
            break
        if is_ref or is_protected:
            continue
        try:
            p.unlink()
            total -= sz
            freed += sz
            pruned += 1
            try:
                rel = str(p.relative_to(REPO_ROOT))
            except ValueError:
                rel = str(p)
            append_jsonl(prune_log, {"path": rel, "bytes": sz, "ts": utc_now_iso()})
        except OSError:
            pass
    return pruned, round(freed / (1024 ** 3), 3)


def compact_spec(task: Dict[str, Any]) -> Dict[str, Any]:
    return {
        "target_id": task["target_id"],
        "branch_id": int(task["branch_id"]),
        "branch_tag": str(task["branch_tag"]),
        "a_orbit_idx": task.get("a_orbit_idx"),
        "b_orbit_idx": task.get("b_orbit_idx"),
        "assume_minimal": bool(task.get("assume_minimal", True)),
        "is_refutation": bool(task.get("is_refutation", False)),
        "refute_cubes": list(task.get("refute_cubes") or []) if task.get("is_refutation", False) else [],
        "rec_level": int(task.get("rec_level", 0)),
        "cube_lits": list(task.get("cube_lits") or []),
    }


def serialize_entries(entries: Dict[Tuple[int, int, int], int]) -> List[List[int]]:
    return [[int(a), int(b), int(c), int(v)] for (a, b, c), v in sorted(entries.items())]


def deserialize_entries(raw: List[List[int]]) -> Dict[Tuple[int, int, int], int]:
    return {(int(a), int(b), int(c)): int(v) for a, b, c, v in raw}


# ---------------------------------------------------------------------------
# Worker Subprocess & Verification Helpers (Executed in Worker Processes)
# ---------------------------------------------------------------------------

def _kill_proc_group(proc: subprocess.Popen) -> None:
    try:
        os.killpg(proc.pid, signal.SIGTERM)
    except OSError:
        try:
            proc.terminate()
        except OSError:
            pass
    try:
        proc.wait(timeout=3.0)
    except subprocess.TimeoutExpired:
        try:
            os.killpg(proc.pid, signal.SIGKILL)
        except OSError:
            try:
                proc.kill()
            except OSError:
                pass
        try:
            proc.wait(timeout=2.0)
        except subprocess.TimeoutExpired:
            pass


def _run_cadical_monitored(
    cnf_path: Path,
    lrat_path: Path,
    timeout_sec: float,
    deadline_epoch: float,
    cancel_flag_path: Path,
    global_stop_path: Path,
    max_raw_lrat_bytes: int,
    unsat_profile: bool = False,
) -> Dict[str, Any]:
    """
    Run CaDiCaL 3.1.0 with `--modelalllits=true --lrat --binary=false` (optionally `--unsat`).
    Wakes immediately on process exit via `proc.wait(timeout=0.25)` while monitoring
    soft timeout, global deadline, target cancel flag, and raw LRAT size safety cap.
    """
    t0 = time.time()
    rem_wall = max(1.0, deadline_epoch - t0)
    eff_timeout = min(timeout_sec, rem_wall)
    if eff_timeout <= 1.0:
        return {"status": "BUDGET_STOP", "wall_sec": 0.0}

    cmd = [str(CADICAL_BIN)]
    if unsat_profile:
        cmd.append("--unsat")
    cmd += [
        "--modelalllits=true",
        "--lrat",
        "--binary=false",
        "-t",
        str(int(max(1, round(eff_timeout)))),
        str(cnf_path),
        str(lrat_path),
    ]

    stdout_path = cnf_path.with_suffix(".out")
    stderr_path = cnf_path.with_suffix(".err")
    stop_reason: Optional[str] = None

    with open(stdout_path, "wb") as fout, open(stderr_path, "wb") as ferr:
        proc = subprocess.Popen(
            cmd,
            stdout=fout,
            stderr=ferr,
            start_new_session=True,
        )
        try:
            while True:
                try:
                    proc.wait(timeout=0.25)
                    break
                except subprocess.TimeoutExpired:
                    pass
                now = time.time()
                if cancel_flag_path.exists():
                    stop_reason = "CANCELLED_SAT"
                    _kill_proc_group(proc)
                    break
                if global_stop_path.exists() or now >= deadline_epoch:
                    stop_reason = "BUDGET_STOP"
                    _kill_proc_group(proc)
                    break
                if (now - t0) >= timeout_sec + 10.0:
                    stop_reason = "TIMEOUT"
                    _kill_proc_group(proc)
                    break
                if max_raw_lrat_bytes > 0 and lrat_path.exists():
                    try:
                        if lrat_path.stat().st_size > max_raw_lrat_bytes:
                            stop_reason = "LRAT_SIZE_CAP"
                            _kill_proc_group(proc)
                            break
                    except OSError:
                        pass
        except Exception:
            _kill_proc_group(proc)
            raise

    wall = round(time.time() - t0, 3)
    stdout_txt = ""
    try:
        stdout_txt = stdout_path.read_text(encoding="utf-8", errors="replace")
    except OSError:
        pass
    stdout_path.unlink(missing_ok=True)
    stderr_path.unlink(missing_ok=True)
    stats = parse_cadical_stats(stdout_txt)

    if stop_reason is not None:
        return {"status": stop_reason, "wall_sec": wall, **stats}

    rc = proc.returncode
    if rc == 10:
        model = parse_sat_model(stdout_txt)
        expected_vars = 0
        with open(cnf_path, "r", encoding="utf-8") as f_hdr:
            for line in f_hdr:
                if line.startswith("p cnf "):
                    parts = line.split()
                    if len(parts) >= 3:
                        expected_vars = int(parts[2])
                    break
        if expected_vars > 0 and len(model) < expected_vars:
            # Guard against CaDiCaL 3.1.0 witness bug (arminbiere/cadical#229)
            k_proc = subprocess.run(
                [str(KISSAT_BIN), "--time=60", str(cnf_path)],
                capture_output=True,
                text=True,
                timeout=75.0,
            )
            if k_proc.returncode == 10:
                k_model = parse_sat_model(k_proc.stdout)
                if len(k_model) >= expected_vars:
                    model = k_model
            if len(model) < expected_vars:
                p2 = subprocess.run(
                    [str(CADICAL_BIN), "--compact=false", "--modelalllits=true", "-t", "60", str(cnf_path)],
                    capture_output=True,
                    text=True,
                    timeout=75.0,
                )
                if p2.returncode == 10:
                    model = parse_sat_model(p2.stdout)
        return {"status": "SAT", "wall_sec": wall, "model": model, **stats}

    if rc == 20:
        return {"status": "UNSAT", "wall_sec": wall, **stats}

    if rc == 0:
        # CaDiCaL internal -t timer expired
        if time.time() >= deadline_epoch - 2.0:
            return {"status": "BUDGET_STOP", "wall_sec": wall, **stats}
        return {"status": "TIMEOUT", "wall_sec": wall, **stats}

    return {"status": f"ERROR_{rc}", "wall_sec": wall, **stats}


def _verify_and_compress_lrat(
    cnf_path: Path,
    lrat_path: Path,
    dest_zst_path: Optional[Path],
    archive_lrat: bool,
    timeout_sec: float,
) -> Dict[str, Any]:
    """
    Optional lrat-trim -> mandatory lrat-check -> zstd -9 (if archive_lrat) ->
    return verification telemetry & hashes.
    """
    active_lrat = lrat_path
    trimmed_path: Optional[Path] = None
    trim_sec = 0.0

    if LRAT_TRIM_BIN is not None:
        t_trim = time.time()
        trimmed_path = lrat_path.with_suffix(".trimmed.lrat")
        tr = subprocess.run(
            [LRAT_TRIM_BIN, str(cnf_path), str(lrat_path), str(trimmed_path)],
            capture_output=True,
            text=True,
            timeout=max(120.0, timeout_sec),
        )
        trim_sec = round(time.time() - t_trim, 3)
        if tr.returncode == 0 and trimmed_path.exists() and trimmed_path.stat().st_size > 0:
            active_lrat = trimmed_path
        else:
            trimmed_path.unlink(missing_ok=True)
            trimmed_path = None

    t_chk = time.time()
    chk = subprocess.run(
        [str(LRAT_CHECK_BIN), str(cnf_path), str(active_lrat)],
        capture_output=True,
        text=True,
        timeout=max(120.0, timeout_sec),
    )
    chk_sec = round(time.time() - t_chk, 3)
    chk_out = (chk.stdout or "") + (chk.stderr or "")
    verified = (chk.returncode == 0) and ("VERIFIED" in chk_out)
    if not verified:
        raise RuntimeError(f"lrat-check FAILED on {cnf_path.name}: {chk_out.strip()[:300]}")

    raw_bytes = active_lrat.stat().st_size
    raw_sha = sha256_file(active_lrat)

    zst_bytes = 0
    zst_sha = ""
    zst_sec = 0.0
    zst_rel = ""

    if archive_lrat and dest_zst_path is not None:
        dest_zst_path.parent.mkdir(parents=True, exist_ok=True)
        tmp_zst = dest_zst_path.with_suffix(".lrat.zst.tmp")
        t_z = time.time()
        subprocess.run(
            [ZSTD_BIN, "-3", "-f", "-q", str(active_lrat), "-o", str(tmp_zst)],
            check=True,
            timeout=max(120.0, timeout_sec),
        )
        zst_sec = round(time.time() - t_z, 3)
        os.replace(tmp_zst, dest_zst_path)
        zst_bytes = dest_zst_path.stat().st_size
        zst_sha = sha256_file(dest_zst_path)
        try:
            zst_rel = str(dest_zst_path.relative_to(REPO_ROOT))
        except ValueError:
            zst_rel = str(dest_zst_path)

    if trimmed_path is not None:
        trimmed_path.unlink(missing_ok=True)

    return {
        "lrat_verified": True,
        "lrat_trim_sec": trim_sec,
        "lrat_check_sec": chk_sec,
        "zstd_sec": zst_sec,
        "raw_lrat_bytes": raw_bytes,
        "raw_lrat_sha256": raw_sha,
        "lrat_zst_bytes": zst_bytes,
        "lrat_zst_sha256": zst_sha,
        "lrat_zst_path": zst_rel,
    }


def _parse_kissat_stats(stdout: str) -> Dict[str, Any]:
    stats: Dict[str, Any] = {}
    m = re.search(r"c\s+conflicts:\s+(\d+)", stdout)
    if m:
        stats["conflicts"] = int(m.group(1))
    m = re.search(r"c\s+decisions:\s+(\d+)", stdout)
    if m:
        stats["decisions"] = int(m.group(1))
    m = re.search(r"c\s+process-time:\s+([0-9.]+)\s+seconds", stdout)
    if m:
        stats["solver_sec"] = float(m.group(1))
    return stats


@contextlib.contextmanager
def _acquire_drat_trim_slot(
    tmp_dir: Path,
    max_concurrent: int,
    cancel_flag_path: Path,
    global_stop_path: Path,
    deadline_epoch: float,
) -> Iterator[Optional[str]]:
    """
    Cross-process concurrency cap for `drat-trim -L` using POSIX fcntl.flock slot files.
    Yields None on slot acquisition, or a stop reason ('CANCELLED_SAT' / 'BUDGET_STOP')
    if interrupted while waiting.
    """
    n_slots = max(1, int(max_concurrent))
    slot_dir = tmp_dir / "drat_trim_slots"
    slot_dir.mkdir(parents=True, exist_ok=True)
    order = list(range(n_slots))
    random.shuffle(order)

    fd: Optional[int] = None
    try:
        while fd is None:
            if cancel_flag_path.exists():
                yield "CANCELLED_SAT"
                return
            if global_stop_path.exists() or time.time() >= deadline_epoch:
                yield "BUDGET_STOP"
                return
            for idx in order:
                lock_path = slot_dir / f"slot_{idx:02d}.lock"
                cand_fd = os.open(str(lock_path), os.O_CREAT | os.O_RDWR, 0o666)
                try:
                    fcntl.flock(cand_fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
                    fd = cand_fd
                    break
                except BlockingIOError:
                    os.close(cand_fd)
                except OSError:
                    os.close(cand_fd)
            if fd is None:
                time.sleep(0.1)
        yield None
    finally:
        if fd is not None:
            try:
                fcntl.flock(fd, fcntl.LOCK_UN)
            except OSError:
                pass
            try:
                os.close(fd)
            except OSError:
                pass


def _run_kissat_monitored(
    cnf_path: Path,
    drat_path: Path,
    timeout_sec: float,
    deadline_epoch: float,
    cancel_flag_path: Path,
    global_stop_path: Path,
    max_raw_proof_bytes: int,
) -> Dict[str, Any]:
    """
    Run Kissat 4.0.4 with `--unsat` emitting binary DRAT to `drat_path`.
    Polls every 0.25s for soft timeout, global deadline, target cancel flag,
    and raw proof size safety cap.
    """
    t0 = time.time()
    rem_wall = max(1.0, deadline_epoch - t0)
    eff_timeout = min(timeout_sec, rem_wall)
    if eff_timeout <= 1.0:
        return {"status": "BUDGET_STOP", "wall_sec": 0.0}

    cmd = [
        str(KISSAT_BIN),
        "--unsat",
        f"--time={int(max(1, round(eff_timeout)))}",
        str(cnf_path),
        str(drat_path),
    ]

    stdout_path = cnf_path.with_suffix(".kout")
    stderr_path = cnf_path.with_suffix(".kerr")
    stop_reason: Optional[str] = None

    with open(stdout_path, "wb") as fout, open(stderr_path, "wb") as ferr:
        proc = subprocess.Popen(
            cmd,
            stdout=fout,
            stderr=ferr,
            start_new_session=True,
        )
        try:
            while True:
                try:
                    proc.wait(timeout=0.25)
                    break
                except subprocess.TimeoutExpired:
                    pass
                now = time.time()
                if cancel_flag_path.exists():
                    stop_reason = "CANCELLED_SAT"
                    _kill_proc_group(proc)
                    break
                if global_stop_path.exists() or now >= deadline_epoch:
                    stop_reason = "BUDGET_STOP"
                    _kill_proc_group(proc)
                    break
                if (now - t0) >= timeout_sec + 10.0:
                    stop_reason = "TIMEOUT"
                    _kill_proc_group(proc)
                    break
                if max_raw_proof_bytes > 0 and drat_path.exists():
                    try:
                        if drat_path.stat().st_size > max_raw_proof_bytes:
                            stop_reason = "LRAT_SIZE_CAP"
                            _kill_proc_group(proc)
                            break
                    except OSError:
                        pass
        except Exception:
            _kill_proc_group(proc)
            raise

    wall = round(time.time() - t0, 3)
    stdout_txt = ""
    try:
        stdout_txt = stdout_path.read_text(encoding="utf-8", errors="replace")
    except OSError:
        pass
    stdout_path.unlink(missing_ok=True)
    stderr_path.unlink(missing_ok=True)
    stats = _parse_kissat_stats(stdout_txt)

    if stop_reason is not None:
        return {"status": stop_reason, "wall_sec": wall, **stats}

    rc = proc.returncode
    if rc == 10:
        model = parse_sat_model(stdout_txt)
        expected_vars = 0
        with open(cnf_path, "r", encoding="utf-8") as f_hdr:
            for line in f_hdr:
                if line.startswith("p cnf "):
                    parts = line.split()
                    if len(parts) >= 3:
                        expected_vars = int(parts[2])
                    break
        if expected_vars > 0 and len(model) < expected_vars:
            p2 = subprocess.run(
                [str(CADICAL_BIN), "--compact=false", "--modelalllits=true", "-t", "60", str(cnf_path)],
                capture_output=True,
                text=True,
                timeout=75.0,
            )
            if p2.returncode == 10:
                model = parse_sat_model(p2.stdout)
        return {"status": "SAT", "wall_sec": wall, "model": model, **stats}

    if rc == 20:
        return {"status": "UNSAT", "wall_sec": wall, **stats}

    if rc == 0:
        if time.time() >= deadline_epoch - 2.0:
            return {"status": "BUDGET_STOP", "wall_sec": wall, **stats}
        return {"status": "TIMEOUT", "wall_sec": wall, **stats}

    return {"status": f"ERROR_{rc}", "wall_sec": wall, **stats}


def _drat_to_lrat_monitored(
    cnf_path: Path,
    drat_path: Path,
    lrat_path: Path,
    tmp_dir: Path,
    drat_trim_concurrency: int,
    drat_trim_timeout: float,
    deadline_epoch: float,
    cancel_flag_path: Path,
    global_stop_path: Path,
    max_raw_lrat_bytes: int,
) -> Dict[str, Any]:
    """
    Convert binary DRAT from Kissat into trimmed ASCII LRAT via `drat-trim -L`,
    throttled by `_acquire_drat_trim_slot` and guarded by its own dedicated timeout.
    Always deletes `drat_path` before returning.
    """
    try:
        with _acquire_drat_trim_slot(
            tmp_dir=tmp_dir,
            max_concurrent=drat_trim_concurrency,
            cancel_flag_path=cancel_flag_path,
            global_stop_path=global_stop_path,
            deadline_epoch=deadline_epoch,
        ) as slot_stop:
            if slot_stop is not None:
                return {"status": slot_stop, "drat_trim_sec": 0.0, "detail": slot_stop}

            t0 = time.time()
            rem_wall = max(1.0, deadline_epoch - t0)
            eff_timeout = min(float(drat_trim_timeout), rem_wall)
            if eff_timeout <= 2.0:
                return {"status": "BUDGET_STOP", "drat_trim_sec": 0.0, "detail": "deadline"}

            cmd = [
                str(DRAT_TRIM_BIN),
                str(cnf_path),
                str(drat_path),
                "-L",
                str(lrat_path),
                "-t",
                str(int(max(10, round(eff_timeout)))),
            ]
            out_path = cnf_path.with_suffix(".dtout")
            err_path = cnf_path.with_suffix(".dterr")
            stop_reason: Optional[str] = None

            with open(out_path, "wb") as fout, open(err_path, "wb") as ferr:
                proc = subprocess.Popen(
                    cmd,
                    stdout=fout,
                    stderr=ferr,
                    start_new_session=True,
                )
                try:
                    while True:
                        try:
                            proc.wait(timeout=0.25)
                            break
                        except subprocess.TimeoutExpired:
                            pass
                        now = time.time()
                        if cancel_flag_path.exists():
                            stop_reason = "CANCELLED_SAT"
                            _kill_proc_group(proc)
                            break
                        if global_stop_path.exists() or now >= deadline_epoch:
                            stop_reason = "BUDGET_STOP"
                            _kill_proc_group(proc)
                            break
                        if (now - t0) >= eff_timeout + 10.0:
                            stop_reason = "DRAT_TRIM_TIMEOUT"
                            _kill_proc_group(proc)
                            break
                        if max_raw_lrat_bytes > 0 and lrat_path.exists():
                            try:
                                if lrat_path.stat().st_size > max_raw_lrat_bytes:
                                    stop_reason = "DRAT_TRIM_SIZE_CAP"
                                    _kill_proc_group(proc)
                                    break
                            except OSError:
                                pass
                except Exception:
                    _kill_proc_group(proc)
                    raise

            dt_sec = round(time.time() - t0, 3)
            out_txt = ""
            try:
                out_txt = out_path.read_text(encoding="utf-8", errors="replace")
            except OSError:
                pass
            try:
                out_txt += err_path.read_text(encoding="utf-8", errors="replace")
            except OSError:
                pass
            out_path.unlink(missing_ok=True)
            err_path.unlink(missing_ok=True)

            if stop_reason is not None:
                lrat_path.unlink(missing_ok=True)
                return {"status": stop_reason, "drat_trim_sec": dt_sec, "detail": stop_reason}

            ok = (
                proc.returncode == 0
                and ("VERIFIED" in out_txt)
                and lrat_path.exists()
                and lrat_path.stat().st_size > 0
            )
            if not ok:
                lrat_path.unlink(missing_ok=True)
                return {
                    "status": "DRAT_TRIM_FAILED",
                    "drat_trim_sec": dt_sec,
                    "detail": f"rc={proc.returncode}:{out_txt.strip()[:200]}",
                }
            return {"status": "OK", "drat_trim_sec": dt_sec, "detail": ""}
    finally:
        drat_path.unlink(missing_ok=True)


def _solve_and_verify_cnf(
    *,
    solver_mode: str,
    q: int = 2,
    cnf_path: Path,
    drat_path: Path,
    lrat_path: Path,
    dest_zst_path: Optional[Path],
    archive_lrat: bool,
    timeout_sec: float,
    drat_trim_concurrency: int,
    drat_trim_timeout: float,
    deadline_epoch: float,
    cancel_flag_path: Path,
    global_stop_path: Path,
    max_raw_lrat_bytes: int,
    tmp_dir: Path,
) -> Dict[str, Any]:
    """
    Solve `cnf_path` with `auto` (kissat-unsat for F_2, cadical-unsat for F_3),
    `kissat-unsat` (+ drat-trim -L + lrat-check), `cadical-unsat`, or `cadical`.
    On any unexpected `drat-trim` or `lrat-check` failure on a Kissat proof, cleanly
    deletes temporary files and automatically falls back to CaDiCaL (`--unsat`) for
    this single leaf.
    """
    eff_mode = solver_mode
    if eff_mode == "auto":
        eff_mode = "kissat-unsat" if int(q) == 2 else "cadical-unsat"

    total_conflicts = 0
    total_cpu_sec = 0.0
    fallback_reason: Optional[str] = None

    if eff_mode == "kissat-unsat":
        kres = _run_kissat_monitored(
            cnf_path=cnf_path,
            drat_path=drat_path,
            timeout_sec=timeout_sec,
            deadline_epoch=deadline_epoch,
            cancel_flag_path=cancel_flag_path,
            global_stop_path=global_stop_path,
            max_raw_proof_bytes=max_raw_lrat_bytes,
        )
        k_status = kres["status"]
        total_conflicts += int(kres.get("conflicts", 0))
        k_cpu = float(kres.get("solver_sec", kres.get("wall_sec", 0.0)))
        total_cpu_sec += k_cpu

        if k_status == "SAT":
            drat_path.unlink(missing_ok=True)
            return {
                "status": "SAT",
                "solver": "kissat-4.0.4-unsat",
                "model": kres["model"],
                "conflicts": total_conflicts,
                "cpu_sec": round(total_cpu_sec, 3),
                "drat_trim_sec": 0.0,
            }

        if k_status == "UNSAT":
            dt = _drat_to_lrat_monitored(
                cnf_path=cnf_path,
                drat_path=drat_path,
                lrat_path=lrat_path,
                tmp_dir=tmp_dir,
                drat_trim_concurrency=drat_trim_concurrency,
                drat_trim_timeout=drat_trim_timeout,
                deadline_epoch=deadline_epoch,
                cancel_flag_path=cancel_flag_path,
                global_stop_path=global_stop_path,
                max_raw_lrat_bytes=max_raw_lrat_bytes,
            )
            dt_sec = float(dt.get("drat_trim_sec", 0.0))
            total_cpu_sec += dt_sec

            if dt["status"] in ("BUDGET_STOP", "CANCELLED_SAT"):
                lrat_path.unlink(missing_ok=True)
                return {
                    "status": dt["status"],
                    "solver": "kissat-4.0.4-unsat",
                    "conflicts": total_conflicts,
                    "cpu_sec": round(total_cpu_sec, 3),
                    "drat_trim_sec": dt_sec,
                }

            if dt["status"] == "OK":
                try:
                    ver = _verify_and_compress_lrat(
                        cnf_path=cnf_path,
                        lrat_path=lrat_path,
                        dest_zst_path=dest_zst_path,
                        archive_lrat=archive_lrat,
                        timeout_sec=max(120.0, drat_trim_timeout),
                    )
                    lrat_path.unlink(missing_ok=True)
                    total_cpu_sec += ver["lrat_trim_sec"] + ver["lrat_check_sec"] + ver["zstd_sec"]
                    return {
                        "status": "UNSAT",
                        "solver": "kissat-4.0.4-unsat",
                        "conflicts": total_conflicts,
                        "cpu_sec": round(total_cpu_sec, 3),
                        "drat_trim_sec": dt_sec,
                        **ver,
                    }
                except Exception as exc:
                    lrat_path.unlink(missing_ok=True)
                    fallback_reason = f"lrat_check_error:{str(exc)[:160]}"
            else:
                lrat_path.unlink(missing_ok=True)
                fallback_reason = f"{dt['status']}:{dt.get('detail', '')[:160]}"
        elif k_status in ("BUDGET_STOP", "CANCELLED_SAT", "TIMEOUT", "LRAT_SIZE_CAP"):
            drat_path.unlink(missing_ok=True)
            return {
                "status": k_status,
                "solver": "kissat-4.0.4-unsat",
                "conflicts": total_conflicts,
                "cpu_sec": round(total_cpu_sec, 3),
                "drat_trim_sec": 0.0,
            }
        else:
            drat_path.unlink(missing_ok=True)
            fallback_reason = f"kissat_status:{k_status}"

    # CaDiCaL primary path OR automatic single-leaf fallback from Kissat
    use_unsat = (eff_mode == "cadical-unsat") or (fallback_reason is not None)
    if fallback_reason:
        solver_label = "cadical-3.1.0-unsat-fallback"
    elif use_unsat:
        solver_label = "cadical-3.1.0-unsat"
    else:
        solver_label = "cadical-3.1.0"
    cres = _run_cadical_monitored(
        cnf_path=cnf_path,
        lrat_path=lrat_path,
        timeout_sec=timeout_sec,
        deadline_epoch=deadline_epoch,
        cancel_flag_path=cancel_flag_path,
        global_stop_path=global_stop_path,
        max_raw_lrat_bytes=max_raw_lrat_bytes,
        unsat_profile=use_unsat,
    )
    c_status = cres["status"]
    total_conflicts += int(cres.get("conflicts", 0))
    c_cpu = float(cres.get("solver_sec", cres.get("wall_sec", 0.0)))
    total_cpu_sec += c_cpu

    if c_status == "SAT":
        lrat_path.unlink(missing_ok=True)
        out = {
            "status": "SAT",
            "solver": solver_label,
            "model": cres["model"],
            "conflicts": total_conflicts,
            "cpu_sec": round(total_cpu_sec, 3),
            "drat_trim_sec": 0.0,
        }
        if fallback_reason:
            out["fallback_from_kissat"] = fallback_reason
        return out

    if c_status == "UNSAT":
        ver = _verify_and_compress_lrat(
            cnf_path=cnf_path,
            lrat_path=lrat_path,
            dest_zst_path=dest_zst_path,
            archive_lrat=archive_lrat,
            timeout_sec=timeout_sec,
        )
        lrat_path.unlink(missing_ok=True)
        total_cpu_sec += ver["lrat_trim_sec"] + ver["lrat_check_sec"] + ver["zstd_sec"]
        out = {
            "status": "UNSAT",
            "solver": solver_label,
            "conflicts": total_conflicts,
            "cpu_sec": round(total_cpu_sec, 3),
            "drat_trim_sec": 0.0,
            **ver,
        }
        if fallback_reason:
            out["fallback_from_kissat"] = fallback_reason
        return out

    lrat_path.unlink(missing_ok=True)
    out = {
        "status": c_status,
        "solver": solver_label,
        "conflicts": total_conflicts,
        "cpu_sec": round(total_cpu_sec, 3),
        "drat_trim_sec": 0.0,
    }
    if fallback_reason:
        out["fallback_from_kissat"] = fallback_reason
    return out


def _build_encoded_instance(payload: Dict[str, Any]):
    Tc = IntTensor(
        payload["Tc_name"],
        tuple(payload["Tc_dims"]),
        deserialize_entries(payload["Tc_entries_list"]),
    )
    q = int(payload["q"])
    rank = int(payload["rank"])
    mp = tuple(payload["mode_perm"])
    fixed_A0 = payload.get("fixed_A0")
    fixed_B0 = payload.get("fixed_B0")
    forb_A = payload.get("forbidden_A_vecs") or []
    forb_B = payload.get("forbidden_B_vecs") or []
    lex_start = 1 if (fixed_A0 is not None or fixed_B0 is not None) else 0
    assume_minimal = bool(payload.get("assume_minimal", True))

    if q == 2:
        enc = encode_f2_rank(
            Tc,
            rank,
            assume_minimal=assume_minimal,
            fixed_A0=fixed_A0,
            fixed_B0=fixed_B0,
            forbidden_A_vecs=forb_A,
            forbidden_B_vecs=forb_B,
            lex_start_col=lex_start,
            mode_perm=mp,
        )
    else:
        enc = encode_f3_rank(
            Tc,
            rank,
            assume_minimal=assume_minimal,
            fixed_A0=fixed_A0,
            fixed_B0=fixed_B0,
            forbidden_A_vecs=forb_A,
            forbidden_B_vecs=forb_B,
            lex_start_col=lex_start,
            mode_perm=mp,
        )
    return Tc, enc


def _write_leaf_dimacs_cached(
    payload: Dict[str, Any],
    tmp_dir: Path,
    out_cnf_path: Path,
    cube_lits: List[int],
    extra_clauses: Optional[List[List[int]]] = None,
) -> Tuple[int, int]:
    """
    Cache the base branch DIMACS body (clauses without header) once in
    `{tmp_dir}/base_cnf_cache/{target_id}_b{branch_id:03d}_m{0|1}.body`, then
    assemble any leaf/refutation CNF in <1 ms via header + copyfileobj + cube lines.
    Produces byte-for-byte identical clauses to calling `enc.cnf.write_dimacs()`.
    """
    cache_dir = tmp_dir / "base_cnf_cache"
    cache_dir.mkdir(parents=True, exist_ok=True)
    tid = payload["target_id"]
    bid = int(payload["branch_id"])
    am = 1 if bool(payload.get("assume_minimal", True)) else 0
    stem = f"{tid}_b{bid:03d}_m{am}"
    body_path = cache_dir / f"{stem}.body"
    meta_path = cache_dir / f"{stem}.meta"

    if not (body_path.exists() and meta_path.exists()):
        _, enc = _build_encoded_instance(payload)
        n_vars = int(enc.cnf.n_vars)
        n_base_clauses = len(enc.cnf.clauses)
        tmp_body = cache_dir / f"{stem}.{os.getpid()}.body.tmp"
        tmp_meta = cache_dir / f"{stem}.{os.getpid()}.meta.tmp"
        with open(tmp_body, "w", encoding="utf-8") as fb:
            for cl in enc.cnf.clauses:
                fb.write(" ".join(str(x) for x in cl) + " 0\n")
        os.replace(tmp_body, body_path)
        tmp_meta.write_text(
            json.dumps({"n_vars": n_vars, "n_base_clauses": n_base_clauses}),
            encoding="utf-8",
        )
        os.replace(tmp_meta, meta_path)
    else:
        meta = json.loads(meta_path.read_text(encoding="utf-8"))
        n_vars = int(meta["n_vars"])
        n_base_clauses = int(meta["n_base_clauses"])

    extras = extra_clauses or []
    total_clauses = n_base_clauses + len(cube_lits) + len(extras)
    with open(out_cnf_path, "wb") as fout:
        fout.write(f"p cnf {n_vars} {total_clauses}\n".encode("ascii"))
        with open(body_path, "rb") as fin:
            shutil.copyfileobj(fin, fout, length=1 << 20)
        if cube_lits or extras:
            tail_lines: List[str] = [f"{lit} 0\n" for lit in cube_lits]
            for cl in extras:
                tail_lines.append(" ".join(str(x) for x in cl) + " 0\n")
            fout.write("".join(tail_lines).encode("ascii"))
    return n_vars, total_clauses


def worker_solve_leaf(payload: Dict[str, Any]) -> Dict[str, Any]:
    """
    Execute a single leaf or refutation task in a worker process.
    Handles:
      - UNSAT: lrat-trim (if present) -> lrat-check -> zstd -9 -> delete raw files
      - SAT: decode + independently verify decomposition -> delete raw files
      - TIMEOUT / LRAT_SIZE_CAP: terminate CaDiCaL, delete raw LRAT, run march_cu
        to split leaf, immediately solve & lrat-check refutation CNF, compress
        refutation LRAT, return child leaf specs!
    """
    t0 = time.time()
    tid = payload["target_id"]
    tag = payload["branch_tag"]
    q = int(payload["q"])
    rank = int(payload["rank"])
    is_ref = bool(payload.get("is_refutation", False))
    rec_level = int(payload.get("rec_level", 0))
    max_rec_level = int(payload["max_rec_level"])
    recube_depth = int(payload["recube_depth"])
    timeout_sec = float(payload["timeout_sec"])
    deadline_epoch = float(payload["deadline_epoch"])
    max_raw_lrat_bytes = int(payload["max_raw_lrat_bytes"])
    archive_lrat = bool(payload["archive_lrat"])
    solver_mode = str(payload.get("solver_mode", "cadical"))
    drat_trim_concurrency = int(payload.get("drat_trim_concurrency", 8))
    drat_trim_timeout = float(payload.get("drat_trim_timeout", 480.0))

    tmp_dir = Path(payload["tmp_dir"])
    tmp_dir.mkdir(parents=True, exist_ok=True)
    lrat_target_dir = Path(payload["lrat_dir"]) / tid
    cancel_flag_path = Path(payload["cancel_flag_path"])
    global_stop_path = Path(payload["global_stop_path"])

    pid_tag = f"{os.getpid()}_{tag}"
    cnf_path = tmp_dir / f"{pid_tag}.cnf"
    drat_path = tmp_dir / f"{pid_tag}.drat"
    lrat_path = tmp_dir / f"{pid_tag}.lrat"
    cubes_path = tmp_dir / f"{pid_tag}.cubes"
    ref_cnf_path = tmp_dir / f"{pid_tag}_ref.cnf"
    ref_drat_path = tmp_dir / f"{pid_tag}_ref.drat"
    ref_lrat_path = tmp_dir / f"{pid_tag}_ref.lrat"

    try:
        if cancel_flag_path.exists():
            return {
                "status": "CANCELLED_SAT",
                "target_id": tid,
                "branch_tag": tag,
                "branch_id": payload["branch_id"],
                "job_wall_sec": 0.0,
                "job_cpu_sec": 0.0,
            }

        cube_lits = list(payload.get("cube_lits") or [])
        ref_extra: List[List[int]] = []
        if is_ref:
            for c in payload.get("refute_cubes") or []:
                ref_extra.append([-lit for lit in c])

        n_vars, n_clauses = _write_leaf_dimacs_cached(
            payload=payload,
            tmp_dir=tmp_dir,
            out_cnf_path=cnf_path,
            cube_lits=cube_lits,
            extra_clauses=ref_extra,
        )

        dest_zst = lrat_target_dir / f"{tag}.lrat.zst"
        res = _solve_and_verify_cnf(
            solver_mode=solver_mode,
            q=q,
            cnf_path=cnf_path,
            drat_path=drat_path,
            lrat_path=lrat_path,
            dest_zst_path=dest_zst,
            archive_lrat=archive_lrat,
            timeout_sec=timeout_sec,
            drat_trim_concurrency=drat_trim_concurrency,
            drat_trim_timeout=drat_trim_timeout,
            deadline_epoch=deadline_epoch,
            cancel_flag_path=cancel_flag_path,
            global_stop_path=global_stop_path,
            max_raw_lrat_bytes=max_raw_lrat_bytes,
            tmp_dir=tmp_dir,
        )

        status = res["status"]
        conflicts = int(res.get("conflicts", 0))
        solver_sec = float(res.get("cpu_sec", 0.0))
        solver_used = str(res.get("solver", "cadical-3.1.0"))

        if status == "SAT":
            Tc, enc = _build_encoded_instance(payload)
            factors_c = decode_factors(enc, res["model"])
            ok_dec = verify_decomposition(Tc, factors_c, q)
            if not ok_dec:
                raise RuntimeError(f"SAT witness verification FAILED on {tid}:{tag}!")
            out_sat: Dict[str, Any] = {
                "status": "SAT",
                "solver": solver_used,
                "target_id": tid,
                "branch_id": payload["branch_id"],
                "branch_tag": tag,
                "is_refutation": is_ref,
                "rec_level": rec_level,
                "n_vars": n_vars,
                "n_clauses": n_clauses,
                "conflicts": conflicts,
                "factors_c": factors_c,
                "job_wall_sec": round(time.time() - t0, 3),
                "job_cpu_sec": round(solver_sec, 3),
            }
            if res.get("fallback_from_kissat"):
                out_sat["fallback_from_kissat"] = res["fallback_from_kissat"]
            return out_sat

        if status == "UNSAT":
            out_unsat: Dict[str, Any] = {
                "status": "UNSAT",
                "solver": solver_used,
                "drat_trim_sec": float(res.get("drat_trim_sec", 0.0)),
                "target_id": tid,
                "branch_id": payload["branch_id"],
                "branch_tag": tag,
                "is_refutation": is_ref,
                "rec_level": rec_level,
                "n_vars": n_vars,
                "n_clauses": n_clauses,
                "conflicts": conflicts,
                "job_wall_sec": round(time.time() - t0, 3),
                "job_cpu_sec": round(solver_sec, 3),
                "lrat_verified": res["lrat_verified"],
                "lrat_trim_sec": res["lrat_trim_sec"],
                "lrat_check_sec": res["lrat_check_sec"],
                "zstd_sec": res["zstd_sec"],
                "raw_lrat_bytes": res["raw_lrat_bytes"],
                "raw_lrat_sha256": res["raw_lrat_sha256"],
                "lrat_zst_bytes": res["lrat_zst_bytes"],
                "lrat_zst_sha256": res["lrat_zst_sha256"],
                "lrat_zst_path": res["lrat_zst_path"],
            }
            if res.get("fallback_from_kissat"):
                out_unsat["fallback_from_kissat"] = res["fallback_from_kissat"]
            return out_unsat

        if status in ("BUDGET_STOP", "CANCELLED_SAT"):
            return {
                "status": status,
                "solver": solver_used,
                "target_id": tid,
                "branch_id": payload["branch_id"],
                "branch_tag": tag,
                "is_refutation": is_ref,
                "rec_level": rec_level,
                "conflicts": conflicts,
                "job_wall_sec": round(time.time() - t0, 3),
                "job_cpu_sec": round(solver_sec, 3),
            }

        # TIMEOUT or LRAT_SIZE_CAP: immediately delete aborted raw proofs before re-cubing!
        drat_path.unlink(missing_ok=True)
        lrat_path.unlink(missing_ok=True)

        can_recube = (
            status in ("TIMEOUT", "LRAT_SIZE_CAP")
            and not is_ref
            and rec_level < max_rec_level
            and (deadline_epoch - time.time()) > 30.0
            and not cancel_flag_path.exists()
        )
        if not can_recube:
            return {
                "status": "HARD_TIMEOUT" if status in ("TIMEOUT", "LRAT_SIZE_CAP") else status,
                "reason": status,
                "target_id": tid,
                "branch_id": payload["branch_id"],
                "branch_tag": tag,
                "is_refutation": is_ref,
                "rec_level": rec_level,
                "conflicts": conflicts,
                "job_wall_sec": round(time.time() - t0, 3),
                "job_cpu_sec": round(solver_sec, 3),
            }

        # Run march_cu on the exact same CNF to split into sub-cubes
        t_mc = time.time()
        ok_mc, cubes = generate_march_cubes(
            cnf_path, cubes_path, depth=recube_depth, timeout_sec=15.0
        )
        mc_sec = round(time.time() - t_mc, 3)
        cubes_path.unlink(missing_ok=True)

        # Ensure strictly >= 2 sub-cubes so every re-cube makes guaranteed progress
        used_fallback = False
        if (not ok_mc) or len(cubes) < 2:
            used_fallback = True
            _, enc_fb = _build_encoded_instance(payload)
            used_vars = {abs(x) for x in cube_lits}
            cand_vars: List[int] = []
            dA = enc_fb.dims_abc[0]
            for m in range(1, rank):
                for a in range(dA):
                    v = enc_fb.A_vars[a][m] if q == 2 else enc_fb.A_vars[a][m][0]
                    if v not in used_vars:
                        cand_vars.append(v)
                        if len(cand_vars) >= 3:
                            break
                if len(cand_vars) >= 3:
                    break
            if len(cand_vars) < 2:
                dB = enc_fb.dims_abc[1]
                for m in range(1, rank):
                    for b in range(dB):
                        v = enc_fb.B_vars[b][m] if q == 2 else enc_fb.B_vars[b][m][0]
                        if v not in used_vars and v not in cand_vars:
                            cand_vars.append(v)
                            if len(cand_vars) >= 3:
                                break
                    if len(cand_vars) >= 3:
                        break
            cubes = generate_tautology_cubes(cand_vars[:3])

        next_lvl = rec_level + 1
        ref_tag = f"{tag}_R{next_lvl}_ref"

        # Build and IMMEDIATELY solve + lrat-check the cube-exhaustiveness refutation!
        ref_n_vars, ref_n_clauses = _write_leaf_dimacs_cached(
            payload=payload,
            tmp_dir=tmp_dir,
            out_cnf_path=ref_cnf_path,
            cube_lits=cube_lits,
            extra_clauses=[[-lit for lit in c] for c in cubes],
        )

        ref_timeout = min(90.0, max(30.0, deadline_epoch - time.time() - 5.0))
        dest_ref_zst = lrat_target_dir / f"{ref_tag}.lrat.zst"
        ref_res = _solve_and_verify_cnf(
            solver_mode=solver_mode,
            q=q,
            cnf_path=ref_cnf_path,
            drat_path=ref_drat_path,
            lrat_path=ref_lrat_path,
            dest_zst_path=dest_ref_zst,
            archive_lrat=bool(payload.get("archive_ref_lrat", archive_lrat)),
            timeout_sec=ref_timeout,
            drat_trim_concurrency=drat_trim_concurrency,
            drat_trim_timeout=drat_trim_timeout,
            deadline_epoch=deadline_epoch,
            cancel_flag_path=cancel_flag_path,
            global_stop_path=global_stop_path,
            max_raw_lrat_bytes=max_raw_lrat_bytes,
            tmp_dir=tmp_dir,
        )
        ref_conflicts = int(ref_res.get("conflicts", 0))
        ref_cpu = float(ref_res.get("cpu_sec", 0.0))

        if ref_res["status"] == "SAT":
            # A SAT refutation is STILL a genuine SAT witness of the base formula!
            Tc, enc = _build_encoded_instance(payload)
            factors_c = decode_factors(enc, ref_res["model"])
            ok_dec = verify_decomposition(Tc, factors_c, q)
            if not ok_dec:
                raise RuntimeError(f"Refutation SAT witness FAILED on {tid}:{ref_tag}!")
            return {
                "status": "SAT",
                "solver": ref_res.get("solver", solver_used),
                "target_id": tid,
                "branch_id": payload["branch_id"],
                "branch_tag": ref_tag,
                "is_refutation": True,
                "rec_level": next_lvl,
                "n_vars": ref_n_vars,
                "n_clauses": ref_n_clauses,
                "conflicts": conflicts + ref_conflicts,
                "factors_c": factors_c,
                "job_wall_sec": round(time.time() - t0, 3),
                "job_cpu_sec": round(solver_sec + mc_sec + ref_cpu, 3),
            }

        ref_verified_record: Optional[Dict[str, Any]] = None
        children: List[Dict[str, Any]] = []

        if ref_res["status"] == "UNSAT":
            ref_verified_record = {
                "branch_tag": ref_tag,
                "branch_id": payload["branch_id"],
                "is_refutation": True,
                "rec_level": next_lvl,
                "solver": ref_res.get("solver", solver_used),
                "drat_trim_sec": float(ref_res.get("drat_trim_sec", 0.0)),
                "conflicts": ref_conflicts,
                "cpu_sec": round(ref_cpu, 3),
                "lrat_verified": ref_res["lrat_verified"],
                "lrat_trim_sec": ref_res["lrat_trim_sec"],
                "lrat_check_sec": ref_res["lrat_check_sec"],
                "zstd_sec": ref_res["zstd_sec"],
                "raw_lrat_bytes": ref_res["raw_lrat_bytes"],
                "raw_lrat_sha256": ref_res["raw_lrat_sha256"],
                "lrat_zst_bytes": ref_res["lrat_zst_bytes"],
                "lrat_zst_sha256": ref_res["lrat_zst_sha256"],
                "lrat_zst_path": ref_res["lrat_zst_path"],
            }
            if ref_res.get("fallback_from_kissat"):
                ref_verified_record["fallback_from_kissat"] = ref_res["fallback_from_kissat"]
        else:
            # Enqueue refutation as highest-priority task so it gets verified cleanly
            children.append({
                "target_id": tid,
                "branch_id": int(payload["branch_id"]),
                "branch_tag": ref_tag,
                "a_orbit_idx": payload.get("a_orbit_idx"),
                "b_orbit_idx": payload.get("b_orbit_idx"),
                "assume_minimal": bool(payload.get("assume_minimal", True)),
                "is_refutation": True,
                "refute_cubes": cubes,
                "rec_level": next_lvl,
                "cube_lits": cube_lits,
            })

        child_tags: List[str] = []
        for ci, c_lits in enumerate(cubes):
            ctag = f"{tag}_R{next_lvl}_c{ci:03d}"
            child_tags.append(ctag)
            children.append({
                "target_id": tid,
                "branch_id": int(payload["branch_id"]),
                "branch_tag": ctag,
                "a_orbit_idx": payload.get("a_orbit_idx"),
                "b_orbit_idx": payload.get("b_orbit_idx"),
                "assume_minimal": bool(payload.get("assume_minimal", True)),
                "is_refutation": False,
                "refute_cubes": [],
                "rec_level": next_lvl,
                "cube_lits": cube_lits + list(c_lits),
            })

        total_cpu = solver_sec + mc_sec + ref_cpu
        return {
            "status": "RECUBED",
            "reason": status,
            "target_id": tid,
            "branch_id": payload["branch_id"],
            "branch_tag": tag,
            "rec_level": rec_level,
            "next_level": next_lvl,
            "used_fallback_cubes": used_fallback,
            "n_cubes": len(cubes),
            "cubes": cubes,
            "ref_tag": ref_tag,
            "ref_verified": ref_verified_record,
            "child_tags": child_tags,
            "children": children,
            "conflicts": conflicts + ref_conflicts,
            "job_wall_sec": round(time.time() - t0, 3),
            "job_cpu_sec": round(total_cpu, 3),
        }

    finally:
        for p in (cnf_path, drat_path, lrat_path, cubes_path, ref_cnf_path, ref_drat_path, ref_lrat_path):
            try:
                p.unlink(missing_ok=True)
            except OSError:
                pass


# ---------------------------------------------------------------------------
# Target Construction & Spec Caching
# ---------------------------------------------------------------------------

class TargetContext:
    """In-memory base geometry and orbit branch specs for a target."""
    def __init__(
        self,
        target_id: str,
        q: int,
        core_rank: int,
        peel_cost: int,
        implied_full_lb_if_unsat: int,
        Tc: IntTensor,
        mode_perm: Tuple[int, int, int],
        branch_specs: List[Dict[str, Any]],
        aut_meta: Dict[str, Any],
        lifts: Optional[Any] = None,
        orig_op: Optional[str] = None,
        orig_n: Optional[Any] = None,
        default_assume_minimal: bool = True,
    ) -> None:
        self.target_id = target_id
        self.q = q
        self.core_rank = core_rank
        self.peel_cost = peel_cost
        self.implied_full_lb_if_unsat = implied_full_lb_if_unsat
        self.Tc = Tc
        self.Tc_entries_list = serialize_entries(Tc.entries)
        self.mode_perm = mode_perm
        self.branch_specs = branch_specs
        self.aut_meta = aut_meta
        self.lifts = lifts
        self.orig_op = orig_op
        self.orig_n = orig_n
        self.default_assume_minimal = default_assume_minimal


def _build_initial_cubes_for_branch(
    ctx: TargetContext,
    branch_id: int,
    assume_minimal: bool,
    depth: int,
    tmp_dir: Path,
    existing: Optional[Dict[str, Any]] = None,
) -> Tuple[List[Dict[str, Any]], Dict[str, Any]]:
    """Pre-cube a base branch (e.g. for kg3 which has only 5 branches < 16 cores)."""
    sp = ctx.branch_specs[branch_id]
    lex_start = 1 if (sp.get("fixed_A0") is not None or sp.get("fixed_B0") is not None) else 0
    if ctx.q == 2:
        enc = encode_f2_rank(
            ctx.Tc, ctx.core_rank, assume_minimal=assume_minimal,
            fixed_A0=sp.get("fixed_A0"), fixed_B0=sp.get("fixed_B0"),
            forbidden_A_vecs=sp.get("forbidden_A_vecs") or [],
            forbidden_B_vecs=sp.get("forbidden_B_vecs") or [],
            lex_start_col=lex_start, mode_perm=ctx.mode_perm,
        )
    else:
        enc = encode_f3_rank(
            ctx.Tc, ctx.core_rank, assume_minimal=assume_minimal,
            fixed_A0=sp.get("fixed_A0"), fixed_B0=sp.get("fixed_B0"),
            forbidden_A_vecs=sp.get("forbidden_A_vecs") or [],
            forbidden_B_vecs=sp.get("forbidden_B_vecs") or [],
            lex_start_col=lex_start, mode_perm=ctx.mode_perm,
        )

    if existing is not None:
        cubes = existing["cubes"]
    else:
        tmp_dir.mkdir(parents=True, exist_ok=True)
        cnf_p = tmp_dir / f"initcube_{ctx.target_id}_b{branch_id:03d}.cnf"
        cub_p = tmp_dir / f"initcube_{ctx.target_id}_b{branch_id:03d}.cubes"
        enc.cnf.write_dimacs(cnf_p)
        ok, cubes = generate_march_cubes(cnf_p, cub_p, depth=depth, timeout_sec=15.0)
        cnf_p.unlink(missing_ok=True)
        cub_p.unlink(missing_ok=True)

        if (not ok) or len(cubes) < 2:
            cand_vars = []
            dA = enc.dims_abc[0]
            for m in range(1, ctx.core_rank):
                for a in range(dA):
                    v = enc.A_vars[a][m] if ctx.q == 2 else enc.A_vars[a][m][0]
                    cand_vars.append(v)
                    if len(cand_vars) >= 3:
                        break
                if len(cand_vars) >= 3:
                    break
            cubes = generate_tautology_cubes(cand_vars[:3])

    if (len(cubes) < 2 or any(not c or any(type(x) is not int or
            not 1 <= abs(x) <= enc.cnf.n_vars for x in c)
            or len(set(map(abs,c))) != len(c) for c in cubes)):
        raise ValueError(f"Invalid initial split for {ctx.target_id} branch {branch_id}")
    base_tag = f"{ctx.target_id}_b{branch_id:03d}"
    ref_tag = f"{base_tag}_L0_ref"
    tasks: List[Dict[str, Any]] = []
    tasks.append({
        "target_id": ctx.target_id,
        "branch_id": branch_id,
        "branch_tag": ref_tag,
        "a_orbit_idx": sp.get("a_orbit_idx"),
        "b_orbit_idx": sp.get("b_orbit_idx"),
        "assume_minimal": assume_minimal,
        "is_refutation": True,
        "refute_cubes": cubes,
        "rec_level": 0,
        "cube_lits": [],
    })
    child_tags = []
    for ci, c_lits in enumerate(cubes):
        ctag = f"{base_tag}_L0_c{ci:03d}"
        child_tags.append(ctag)
        tasks.append({
            "target_id": ctx.target_id,
            "branch_id": branch_id,
            "branch_tag": ctag,
            "a_orbit_idx": sp.get("a_orbit_idx"),
            "b_orbit_idx": sp.get("b_orbit_idx"),
            "assume_minimal": assume_minimal,
            "is_refutation": False,
            "refute_cubes": [],
            "rec_level": 0,
            "cube_lits": list(c_lits),
        })
    edge = {
        "parent_tag": base_tag,
        "branch_id": branch_id,
        "rec_level": 0,
        "ref_tag": ref_tag,
        "child_tags": child_tags,
        "n_cubes": len(cubes),
        "cubes": cubes,
    }
    if existing is not None and any(existing.get(k) != v for k,v in edge.items()):
        raise ValueError(f"Conflicting initial split for {base_tag}")
    return tasks, edge


def load_or_build_target_context(
    target_id: str,
    cache_dir: Path,
) -> TargetContext:
    cache_dir.mkdir(parents=True, exist_ok=True)
    cache_file = cache_dir / f"{target_id}.json"

    if cache_file.exists():
        c = json.loads(cache_file.read_text(encoding="utf-8"))
        Tc = IntTensor(c["Tc_name"], tuple(c["Tc_dims"]), deserialize_entries(c["Tc_entries_list"]))
        return TargetContext(
            target_id=target_id,
            q=int(c["q"]),
            core_rank=int(c["core_rank"]),
            peel_cost=int(c["peel_cost"]),
            implied_full_lb_if_unsat=int(c["implied_full_lb_if_unsat"]),
            Tc=Tc,
            mode_perm=tuple(c["mode_perm"]),
            branch_specs=c["branch_specs"],
            aut_meta=c["aut_meta"],
            lifts=c.get("lifts"),
            orig_op=c.get("orig_op"),
            orig_n=c.get("orig_n"),
            default_assume_minimal=bool(c.get("default_assume_minimal", True)),
        )

    if target_id == "ss3_f2_r10":
        T = build_structured_tensor("ss", 3)
        Tc, lifts = concise_reduction(T, 2)
        mp = _canonical_mode_perm(Tc.dims)
        specs, meta = build_orbit_branch_specs(
            "ss", 3, 2, Tc, lifts, mp,
            split_B_orbit_indices=[0, 1, 2, 3],
            max_b_orbits_per_a=128,
            max_group_elements=8192,
            use_mode_swap=True,
        )
        ctx = TargetContext(
            target_id="ss3_f2_r10", q=2, core_rank=10, peel_cost=0,
            implied_full_lb_if_unsat=11, Tc=Tc, mode_perm=mp,
            branch_specs=specs, aut_meta=meta, lifts=lifts, orig_op="ss", orig_n=3,
        )

    elif target_id == "kg3_f2_r12":
        T = build_structured_tensor("kg", 3)
        Tc, lifts = concise_reduction(T, 2)
        mp = _canonical_mode_perm(Tc.dims)
        specs, meta = build_orbit_branch_specs(
            "kg", 3, 2, Tc, lifts, mp,
            split_B_orbit_indices=[0],
            max_b_orbits_per_a=128,
            max_group_elements=30000,
            use_mode_swap=True,
        )
        ctx = TargetContext(
            target_id="kg3_f2_r12", q=2, core_rank=12, peel_cost=0,
            implied_full_lb_if_unsat=13, Tc=Tc, mode_perm=mp,
            branch_specs=specs, aut_meta=meta, lifts=lifts, orig_op="kg", orig_n=3,
        )

    elif target_id in ("st3_f3_r7", "wt3_f3_r7"):
        op = "st" if target_id == "st3_f3_r7" else "wt"
        # Assert r''=6 UNSAT+LRAT certification from Run 009 before using assume_minimal=True
        p2c = json.loads(RUN009_P2C.read_text(encoding="utf-8"))
        r6_key = f"{op}3_pp_f3_r6"
        assert p2c["step1_r6"]["targets"][r6_key]["status"] == "UNSAT_LRAT_CERTIFIED", (
            f"Prerequisite {r6_key} not certified!"
        )
        p1_file = REPO_ROOT / "runs/2026-12-06-checkpoint-closers-f2-f3/results/phase1_screening_and_seed.json"
        p1_t = json.loads(p1_file.read_text(encoding="utf-8"))["targets"][f"{op}3_pp_f3_r7"]
        hard_a = list(p1_t["timeout_branch_ids"])

        ch = apply_verified_lossy_chain(build_structured_tensor(op, 3), 3, [(1, 5), (0, 0)], True)
        Tc = ch["Tc_core"]
        mp = _canonical_mode_perm(Tc.dims)
        gens = discover_small_tensor_auts(permute_tensor(Tc, mp), 3)
        specs, meta = build_orbit_branch_specs_from_gens(
            Tc, 3, mp, gens,
            split_B_orbit_indices=hard_a,
            max_b_orbits_per_a=64,
            max_group_elements=4096,
            use_mode_swap=True,
        )
        assert meta["a_orbit_sizes"] == p1_t["aut_meta"]["a_orbit_sizes"], f"{target_id} orbit mismatch!"
        assert len(specs) == 81, f"{target_id} branch count mismatch!"
        ctx = TargetContext(
            target_id=target_id, q=3, core_rank=7, peel_cost=int(ch["total_cost"]),
            implied_full_lb_if_unsat=int(ch["total_cost"]) + 8, Tc=Tc, mode_perm=mp,
            branch_specs=specs, aut_meta=meta, lifts=None, orig_op=op, orig_n=3,
        )

    elif target_id == "kt4_d1_f2_r11":
        # Depth-1 peeled core of kt4 (5x5x9, cost 1).
        # Soundness of assume_minimal=True at r'=11: kt4_d2 (cost 2, 1 more peel from kt4_d1)
        # has certified R_{F_2}(kt4_d2) >= 10 (Run 008 G9), hence R_{F_2}(kt4_d1) >= 11!
        T = build_structured_tensor("kt", 4)
        ch = apply_verified_lossy_chain(T, 2, [(0, 0)], initial_lossless=True)
        Tc = ch["Tc_core"]
        assert tuple(Tc.dims) == (5, 5, 9) and int(ch["total_cost"]) == 1
        mp = _canonical_mode_perm(Tc.dims)
        gens = discover_small_tensor_auts(permute_tensor(Tc, mp), 2)
        specs, meta = build_orbit_branch_specs_from_gens(
            Tc, 2, mp, gens,
            split_B_orbit_indices=[0, 1, 2, 3],
            max_b_orbits_per_a=128,
            max_group_elements=8192,
            use_mode_swap=True,
        )
        ctx = TargetContext(
            target_id="kt4_d1_f2_r11", q=2, core_rank=11, peel_cost=1,
            implied_full_lb_if_unsat=13, Tc=Tc, mode_perm=mp,
            branch_specs=specs, aut_meta=meta, lifts=None, orig_op="kt", orig_n=4,
        )
    else:
        parsed = _parse_generic_target_id(target_id)
        if parsed is None:
            raise ValueError(
                f"Unknown target_id: {target_id}. Expected <op><n>[_<ll|pp|dK>]_f<2|3>_r<R>[_m<0|1>] "
                f"(op in {sorted(set(MUL_OPS) | set(T_OPS))}) or [mm]<n1>x<n2>x<n3>[_<peel>]_f<2|3>_r<R>[_m<0|1>]."
            )
        q = int(parsed["q"])
        rank = int(parsed["rank"])
        if parsed["kind"] == "structured":
            T = build_structured_tensor(parsed["op"], parsed["n"])
            Tc, lifts, peel_cost = _apply_generic_peel(T, q, parsed["peel"], parsed["op"], parsed["n"])
            orig_op: Optional[str] = parsed["op"]
            orig_n: Optional[Any] = parsed["n"]
        else:
            n1, n2, n3 = parsed["dims_mm"]
            T = build_rect_matmul_tensor(n1, n2, n3)
            Tc, lifts, peel_cost = _apply_generic_peel(T, q, parsed["peel"], None, None)
            orig_op = "rect"
            orig_n = [n1, n2, n3]

        mp = _canonical_mode_perm(Tc.dims)
        specs, meta = _build_generic_branch_specs(parsed, Tc, lifts, mp)
        if parsed["am"] is not None:
            default_am = bool(parsed["am"])
        elif rank <= max(Tc.dims):
            default_am = True
        else:
            default_am = _is_prev_rank_certified_unsat(parsed)

        ctx = TargetContext(
            target_id=target_id, q=q, core_rank=rank, peel_cost=peel_cost,
            implied_full_lb_if_unsat=peel_cost + rank + 1, Tc=Tc, mode_perm=mp,
            branch_specs=specs, aut_meta=meta, lifts=lifts, orig_op=orig_op, orig_n=orig_n,
            default_assume_minimal=default_am,
        )

    atomic_write_json(cache_file, {
        "target_id": ctx.target_id,
        "q": ctx.q,
        "core_rank": ctx.core_rank,
        "peel_cost": ctx.peel_cost,
        "implied_full_lb_if_unsat": ctx.implied_full_lb_if_unsat,
        "Tc_name": ctx.Tc.name,
        "Tc_dims": list(ctx.Tc.dims),
        "Tc_entries_list": ctx.Tc_entries_list,
        "mode_perm": list(ctx.mode_perm),
        "branch_specs": ctx.branch_specs,
        "aut_meta": ctx.aut_meta,
        "lifts": ctx.lifts,
        "orig_op": ctx.orig_op,
        "orig_n": ctx.orig_n,
        "default_assume_minimal": ctx.default_assume_minimal,
    })
    return ctx


def initialize_target_state(
    target_id: str,
    ctx: TargetContext,
    run_dir: Path,
    tmp_dir: Path,
) -> Dict[str, Any]:
    """Initialize a target's persistent state (importing Run 010 checkpoints where available)."""
    tree_log = run_dir / f"recube_trees_{target_id}.jsonl"

    if target_id == "ss3_f2_r10":
        r10 = json.loads(RUN010_CKPT.read_text(encoding="utf-8"))["targets"]["ss3_f2_r10"]
        assert ctx.aut_meta["a_orbit_sizes"] == r10["aut_meta"]["a_orbit_sizes"], "ss3 orbit mismatch!"
        assert len(ctx.branch_specs) == int(r10["n_base_branches"]) == 37
        ver_tags = list(r10["verified_leaf_tags"])
        rem_specs = [compact_spec(x) for x in (list(r10["hard_timeout_specs"]) + list(r10["pending_specs"]))]
        assert len(ver_tags) == 1938 and len(rem_specs) == 235
        # Normalize target_id field
        for s in rem_specs:
            s["target_id"] = target_id
        return {
            "target_id": target_id,
            "status": "ACTIVE",
            "q": ctx.q,
            "core_rank": ctx.core_rank,
            "peel_cost": ctx.peel_cost,
            "implied_full_lb_if_unsat": ctx.implied_full_lb_if_unsat,
            "core_dims": list(ctx.Tc.dims),
            "mode_perm": list(ctx.mode_perm),
            "n_base_branches": len(ctx.branch_specs),
            "aut_meta": ctx.aut_meta,
            "imported_from": str(RUN010_CKPT.relative_to(REPO_ROOT)),
            "imported_verified_count": len(ver_tags),
            "new_verified_count": 0,
            "recubed_count": 0,
            "hard_timeout_count": 0,
            "total_conflicts": 0,
            "total_cpu_sec": 0.0,
            "lrat_zst_bytes": 0,
            "witness_file": None,
            "verified_tags": ver_tags,
            "pending_specs": rem_specs,
            "hard_timeout_specs": [],
        }

    if target_id in ("st3_f3_r7", "wt3_f3_r7"):
        r10_key = "st3_pp_f3_r7" if target_id == "st3_f3_r7" else "wt3_pp_f3_r7"
        r10 = json.loads(RUN010_CKPT.read_text(encoding="utf-8"))["targets"][r10_key]
        assert ctx.aut_meta["a_orbit_sizes"] == r10["aut_meta"]["a_orbit_sizes"], f"{target_id} orbit mismatch!"
        assert len(ctx.branch_specs) == int(r10["n_base_branches"]) == 81
        ver_tags = list(r10["verified_leaf_tags"])
        rem_specs = []
        for x in list(r10["hard_timeout_specs"]) + list(r10["pending_specs"]):
            s = compact_spec(x)
            s["target_id"] = target_id
            rem_specs.append(s)
        return {
            "target_id": target_id,
            "status": "ACTIVE",
            "q": ctx.q,
            "core_rank": ctx.core_rank,
            "peel_cost": ctx.peel_cost,
            "implied_full_lb_if_unsat": ctx.implied_full_lb_if_unsat,
            "core_dims": list(ctx.Tc.dims),
            "mode_perm": list(ctx.mode_perm),
            "n_base_branches": len(ctx.branch_specs),
            "aut_meta": ctx.aut_meta,
            "imported_from": f"{RUN010_CKPT.relative_to(REPO_ROOT)}[{r10_key}]",
            "imported_verified_count": len(ver_tags),
            "new_verified_count": 0,
            "recubed_count": 0,
            "hard_timeout_count": 0,
            "total_conflicts": 0,
            "total_cpu_sec": 0.0,
            "lrat_zst_bytes": 0,
            "witness_file": None,
            "verified_tags": ver_tags,
            "pending_specs": rem_specs,
            "hard_timeout_specs": [],
        }

    am = bool(ctx.default_assume_minimal)
    if len(ctx.branch_specs) < 16:
        # Few base branches (< 16 cores) -> immediately pre-cube each at depth 4 so all workers saturate
        # A crash can leave complete L0 rows before the first checkpoint.
        # Reuse those exact cubes. A second append would create duplicate
        # parents, and rerunning a cuber could change the recorded partition.
        initial = {}
        if tree_log.exists():
            text = tree_log.read_text(encoding="utf-8")
            if text and not text.endswith("\n"):
                raise ValueError(f"Incomplete initial split journal {tree_log}")
            for line in text.splitlines():
                row = json.loads(line)
                if row["parent_tag"] in initial:
                    raise ValueError(f"Duplicate parent in {tree_log}")
                initial[row["parent_tag"]] = row
        pending: List[Dict[str, Any]] = []
        for bid in range(len(ctx.branch_specs)):
            prior = initial.get(f"{target_id}_b{bid:03d}")
            tasks, edge = _build_initial_cubes_for_branch(
                ctx, bid, assume_minimal=am, depth=4, tmp_dir=tmp_dir, existing=prior
            )
            pending.extend(tasks)
            if prior is None:
                append_jsonl(tree_log, edge)
        with tree_log.open("rb") as journal:
            os.fsync(journal.fileno())
    else:
        # >= 16 base branches: launch directly; adaptive re-cubing splits any straggler!
        pending = []
        for bid, sp in enumerate(ctx.branch_specs):
            pending.append({
                "target_id": target_id,
                "branch_id": bid,
                "branch_tag": f"{target_id}_b{bid:03d}",
                "a_orbit_idx": sp.get("a_orbit_idx"),
                "b_orbit_idx": sp.get("b_orbit_idx"),
                "assume_minimal": am,
                "is_refutation": False,
                "refute_cubes": [],
                "rec_level": 0,
                "cube_lits": [],
            })

    return {
        "target_id": target_id,
        "status": "ACTIVE",
        "q": ctx.q,
        "core_rank": ctx.core_rank,
        "peel_cost": ctx.peel_cost,
        "implied_full_lb_if_unsat": ctx.implied_full_lb_if_unsat,
        "core_dims": list(ctx.Tc.dims),
        "mode_perm": list(ctx.mode_perm),
        "n_base_branches": len(ctx.branch_specs),
        "aut_meta": ctx.aut_meta,
        "imported_from": None,
        "imported_verified_count": 0,
        "new_verified_count": 0,
        "recubed_count": 0,
        "hard_timeout_count": 0,
        "total_conflicts": 0,
        "total_cpu_sec": 0.0,
        "lrat_zst_bytes": 0,
        "witness_file": None,
        "verified_tags": [],
        "pending_specs": pending,
        "hard_timeout_specs": [],
    }


# ---------------------------------------------------------------------------
# Main Orchestrator Loop
# ---------------------------------------------------------------------------

def sort_pending_specs(specs: List[Dict[str, Any]]) -> None:
    """
    Order pending tasks within a target:
      1. Refutation checks first (fast, closes tree edge immediately)
      2. Shallower rec_level first (split un-cubed stragglers early)
      3. Smaller branch_id first (LPT: heavier orbit branches have smaller IDs)
    """
    specs.sort(
        key=lambda s: (
            0 if s.get("is_refutation", False) else 1,
            int(s.get("rec_level", 0)),
            int(s.get("branch_id", 0)),
            str(s.get("branch_tag", "")),
        )
    )


def save_witness(
    ctx: TargetContext,
    factors_c: Any,
    branch_tag: str,
    witness_dir: Path,
) -> Path:
    witness_dir.mkdir(parents=True, exist_ok=True)
    # Independent verification on concise core Tc
    assert verify_decomposition(ctx.Tc, factors_c, ctx.q), (
        f"Independent Tc verification FAILED for {ctx.target_id}!"
    )

    payload: Dict[str, Any] = {
        "target_id": ctx.target_id,
        "q": ctx.q,
        "core_rank": ctx.core_rank,
        "peel_cost": ctx.peel_cost,
        "core_dims": list(ctx.Tc.dims),
        "branch_tag": branch_tag,
        "verified_on_core": True,
        "factors_c": factors_c,
        "timestamp_utc": utc_now_iso(),
    }

    # If unpeeled (peel_cost == 0) and lifts available, lift & independently verify on full T!
    if ctx.peel_cost == 0 and ctx.lifts is not None and ctx.orig_op is not None and ctx.orig_n is not None:
        if ctx.orig_op == "rect":
            T_full = build_rect_matmul_tensor(*ctx.orig_n)
        else:
            T_full = build_structured_tensor(ctx.orig_op, ctx.orig_n)
        factors_full = lift_factors(factors_c, ctx.lifts, ctx.q)
        assert verify_decomposition(T_full, factors_full, ctx.q), (
            f"Independent full-tensor verification FAILED for {ctx.target_id}!"
        )
        payload["verified_on_full_tensor"] = True
        payload["full_dims"] = list(T_full.dims)
        payload["factors_full"] = factors_full

    out_path = witness_dir / f"witness_{ctx.target_id}.json"
    atomic_write_json(out_path, payload)
    return out_path


def run_orchestrator(args: argparse.Namespace) -> int:
    run_dir = Path(args.run_dir).resolve()
    run_dir.mkdir(parents=True, exist_ok=True)
    lrat_dir = Path(args.lrat_dir).resolve()
    lrat_dir.mkdir(parents=True, exist_ok=True)
    witness_dir = Path(args.witness_dir).resolve()
    witness_dir.mkdir(parents=True, exist_ok=True)
    cache_dir = run_dir / "target_specs_cache"
    tmp_dir = Path(args.tmp_dir).resolve()
    tmp_dir.mkdir(parents=True, exist_ok=True)

    state_path = run_dir / "state.json"
    status_path = run_dir / "status.json"

    target_order = [t.strip() for t in args.targets.split(",") if t.strip()]
    for t in target_order:
        if t not in TARGET_PRIORITY and _parse_generic_target_id(t) is None:
            raise ValueError(f"Unknown target in --targets: {t}")

    # Clean stale ephemeral scratch files on startup
    for f in tmp_dir.iterdir():
        try:
            if f.is_file():
                f.unlink()
        except OSError:
            pass

    max_archive_gb = float(args.max_lrat_archive_gb)
    if max_archive_gb > 0:
        n_pr, gb_pr = enforce_lrat_archive_budget(lrat_dir, max_archive_gb, run_dir)
        if n_pr > 0:
            print(
                f"[{utc_now_iso()}] [ARCHIVE_CAP] Pruned {n_pr} largest verified .lrat.zst files "
                f"({gb_pr:.2f} GB freed; raw_lrat_sha256 & replay specs preserved) | free_disk={free_gb(lrat_dir):.2f}GB",
                flush=True,
            )

    t_start = time.time()
    deadline_epoch = t_start + float(args.wall_budget)

    stop_requested = False
    global_stop_path = tmp_dir / "global_stop.flag"

    def _handle_sig(signum: int, _frame: Any) -> None:
        nonlocal stop_requested
        stop_requested = True
        try:
            global_stop_path.write_text(f"sig={signum}\n", encoding="utf-8")
        except OSError:
            pass
        print(f"[{utc_now_iso()}] Received signal {signum}; initiating graceful shutdown...", flush=True)

    signal.signal(signal.SIGTERM, _handle_sig)
    signal.signal(signal.SIGINT, _handle_sig)

    print(
        f"[{utc_now_iso()}] Overnight Frontier Orchestrator starting | "
        f"pid={os.getpid()} workers={args.workers} solver={args.solver} "
        f"drat_trim_conc={args.drat_trim_concurrency} drat_trim_to={args.drat_trim_timeout}s "
        f"wall_budget={args.wall_budget}s "
        f"disk_min_gb={args.disk_min_gb} archive_lrat={args.archive_lrat} "
        f"max_archive_gb={args.max_lrat_archive_gb} "
        f"lrat_trim={'YES' if LRAT_TRIM_BIN else 'NO(fallback:lrat-check+zstd-9)'}",
        flush=True,
    )

    # Load or create state.json
    if state_path.exists():
        state = json.loads(state_path.read_text(encoding="utf-8"))
        print(f"[{utc_now_iso()}] Resuming from existing state.json ({state_path})", flush=True)
        # Ensure all requested targets exist in state
        state.setdefault("target_order", target_order)
        state.setdefault("targets", {})
        state.setdefault("cumulative_wall_sec", 0.0)
        state.setdefault("cumulative_cpu_sec", 0.0)
        state.setdefault("cumulative_conflicts", 0)
        state.setdefault("runs_count", 0)
        state["runs_count"] += 1
    else:
        state = {
            "version": 1,
            "created_utc": utc_now_iso(),
            "target_order": target_order,
            "cumulative_wall_sec": 0.0,
            "cumulative_cpu_sec": 0.0,
            "cumulative_conflicts": 0,
            "runs_count": 1,
            "targets": {},
        }

    # In-memory target contexts (loaded lazily when a target becomes needed)
    contexts: Dict[str, TargetContext] = {}
    verified_sets: Dict[str, Set[str]] = {}

    def ensure_target_ready(tid: str) -> TargetContext:
        if tid not in contexts:
            t_c = time.time()
            print(f"[{utc_now_iso()}] Loading/building context for {tid}...", flush=True)
            ctx = load_or_build_target_context(tid, cache_dir)
            contexts[tid] = ctx
            print(
                f"[{utc_now_iso()}] Context ready for {tid} in {time.time()-t_c:.2f}s "
                f"(dims={ctx.Tc.dims}, q={ctx.q}, r={ctx.core_rank}, branches={len(ctx.branch_specs)}, "
                f"|G_eff|={ctx.aut_meta.get('effective_group_order')})",
                flush=True,
            )
        if tid not in state["targets"]:
            tm = initialize_target_state(tid, contexts[tid], run_dir, tmp_dir)
            sort_pending_specs(tm["pending_specs"])
            state["targets"][tid] = tm
            print(
                f"[{utc_now_iso()}] Initialized target {tid}: "
                f"imported={tm['imported_verified_count']}, pending={len(tm['pending_specs'])}",
                flush=True,
            )
        if tid not in verified_sets:
            tm = state["targets"][tid]
            verified_sets[tid] = set(tm["verified_tags"])
            # Crash-recovery sync: import any verified records persisted to verified_<tid>.jsonl
            # after the last periodic state.json snapshot so ZERO verified leaves are ever lost!
            ver_log = run_dir / f"verified_{tid}.jsonl"
            if ver_log.exists():
                recovered = 0
                for line in ver_log.read_text(encoding="utf-8").splitlines():
                    if not line.strip():
                        continue
                    rec = json.loads(line)
                    bt = rec["branch_tag"]
                    if bt not in verified_sets[tid]:
                        verified_sets[tid].add(bt)
                        tm["verified_tags"].append(bt)
                        tm["new_verified_count"] += 1
                        tm["total_conflicts"] += int(rec.get("conflicts", 0))
                        tm["total_cpu_sec"] = round(tm["total_cpu_sec"] + float(rec.get("cpu_sec", 0.0)), 3)
                        tm["lrat_zst_bytes"] += int(rec.get("lrat_zst_bytes", 0))
                        recovered += 1
                if recovered > 0:
                    print(
                        f"[{utc_now_iso()}] [RECOVERY] Synced {recovered} verified records from {ver_log.name} into {tid}",
                        flush=True,
                    )
            # De-duplicate pending against verified just in case of crash recovery
            seen_p: Set[str] = set()
            clean_p: List[Dict[str, Any]] = []
            for s in tm["pending_specs"]:
                bt = s["branch_tag"]
                if bt not in verified_sets[tid] and bt not in seen_p:
                    seen_p.add(bt)
                    clean_p.append(s)
            tm["pending_specs"] = clean_p
            sort_pending_specs(tm["pending_specs"])
        return contexts[tid]

    # Always prepare Priority 1 target immediately so work begins right away
    for tid in target_order:
        tm_existing = state["targets"].get(tid)
        if tm_existing is None or tm_existing.get("status") not in ("UNSAT_LRAT", "SAT"):
            ensure_target_ready(tid)
            break

    in_flight: Dict[Future, Dict[str, Any]] = {}
    session_cpu = 0.0
    session_solved = 0
    session_conflicts = 0
    session_fallbacks = 0
    disk_low = False
    campaign_state = "RUNNING"
    archive_bytes_est = dir_size_bytes(lrat_dir)
    last_archive_sync_ts = time.time()
    protected_targets: Set[str] = {
        tid
        for tid, tm in state["targets"].items()
        if tm.get("status") == "UNSAT_LRAT"
    }

    def active_target_name() -> Optional[str]:
        for tid in target_order:
            tm = state["targets"].get(tid)
            if tm is None:
                return tid
            if tm.get("status") not in ("UNSAT_LRAT", "SAT"):
                return tid
        return None

    def count_in_flight(tid: str) -> int:
        return sum(1 for spec in in_flight.values() if spec["target_id"] == tid)

    def save_state(final: bool = False) -> None:
        now = time.time()
        elapsed = now - t_start
        # Include in-flight tasks in saved pending_specs so restart loses ZERO tasks!
        in_flight_by_tid: Dict[str, List[Dict[str, Any]]] = {}
        for spec in in_flight.values():
            in_flight_by_tid.setdefault(spec["target_id"], []).append(compact_spec(spec))

        snap_targets: Dict[str, Any] = {}
        for tid, tm in state["targets"].items():
            d = dict(tm)
            d["pending_specs"] = list(in_flight_by_tid.get(tid, [])) + list(tm["pending_specs"])
            snap_targets[tid] = d

        snap = {
            "version": state["version"],
            "created_utc": state["created_utc"],
            "updated_utc": utc_now_iso(),
            "target_order": target_order,
            "runs_count": state["runs_count"],
            "cumulative_wall_sec": round(state["cumulative_wall_sec"] + elapsed, 3),
            "cumulative_cpu_sec": round(state["cumulative_cpu_sec"] + session_cpu, 3),
            "cumulative_conflicts": int(state["cumulative_conflicts"] + session_conflicts),
            "final": final,
            "targets": snap_targets,
        }
        atomic_write_json(state_path, snap, compact=True)

    def write_status(state_label: str) -> None:
        now = time.time()
        elapsed = max(0.001, now - t_start)
        remaining = max(0.0, deadline_epoch - now)
        try:
            la1, la5, la15 = os.getloadavg()
        except OSError:
            la1, la5, la15 = 0.0, 0.0, 0.0
        f_disk = free_gb(lrat_dir)
        f_tmp = free_gb(tmp_dir)
        arch_gb = round(archive_bytes_est / (1024 ** 3), 3)

        t_summary: Dict[str, Any] = {}
        for tid in target_order:
            tm = state["targets"].get(tid)
            if tm is None:
                t_summary[tid] = {"status": "QUEUED"}
            else:
                t_summary[tid] = {
                    "status": tm["status"],
                    "imported_verified": tm["imported_verified_count"],
                    "new_verified": tm["new_verified_count"],
                    "total_verified": tm["imported_verified_count"] + tm["new_verified_count"],
                    "recubed": tm["recubed_count"],
                    "pending": len(tm["pending_specs"]),
                    "in_flight": count_in_flight(tid),
                    "hard_timeout": tm["hard_timeout_count"],
                    "conflicts": tm["total_conflicts"],
                    "cpu_sec": round(tm["total_cpu_sec"], 1),
                    "lrat_zst_gb": round(tm["lrat_zst_bytes"] / (1024 ** 3), 3),
                    "witness_file": tm.get("witness_file"),
                }

        payload = {
            "timestamp_utc": utc_now_iso(),
            "pid": os.getpid(),
            "state": state_label,
            "solver_mode": str(args.solver),
            "drat_trim_concurrency": int(args.drat_trim_concurrency),
            "session_fallbacks": session_fallbacks,
            "active_target": active_target_name(),
            "elapsed_sec": round(elapsed, 1),
            "remaining_sec": round(remaining, 1),
            "wall_budget_sec": float(args.wall_budget),
            "active_workers": len(in_flight),
            "max_workers": int(args.workers),
            "load_avg": [round(la1, 2), round(la5, 2), round(la15, 2)],
            "free_disk_gb": f_disk,
            "free_tmp_gb": f_tmp,
            "lrat_archive_gb": arch_gb,
            "lrat_trim_available": LRAT_TRIM_BIN is not None,
            "archive_lrat": bool(args.archive_lrat),
            "session_solved": session_solved,
            "solved_per_hour": round(session_solved * 3600.0 / elapsed, 1),
            "session_conflicts": session_conflicts,
            "session_cpu_sec": round(session_cpu, 1),
            "effective_parallelism": round(session_cpu / elapsed, 2),
            "targets": t_summary,
        }
        atomic_write_json(status_path, payload)

    def make_worker_payload(tid: str, spec: Dict[str, Any]) -> Dict[str, Any]:
        if tid not in contexts:
            ensure_target_ready(tid)
        ctx = contexts[tid]
        sp = ctx.branch_specs[int(spec["branch_id"])]
        timeout_sec = float(args.ss3_timeout) if tid == "ss3_f2_r10" else float(args.hard_timeout)
        if spec.get("is_refutation", False):
            timeout_sec = max(120.0, timeout_sec)
        return {
            "target_id": tid,
            "branch_id": int(spec["branch_id"]),
            "branch_tag": spec["branch_tag"],
            "a_orbit_idx": spec.get("a_orbit_idx", sp.get("a_orbit_idx")),
            "b_orbit_idx": spec.get("b_orbit_idx", sp.get("b_orbit_idx")),
            "assume_minimal": bool(spec.get("assume_minimal", True)),
            "is_refutation": bool(spec.get("is_refutation", False)),
            "refute_cubes": list(spec.get("refute_cubes") or []),
            "rec_level": int(spec.get("rec_level", 0)),
            "cube_lits": list(spec.get("cube_lits") or []),
            "Tc_name": ctx.Tc.name,
            "Tc_dims": list(ctx.Tc.dims),
            "Tc_entries_list": ctx.Tc_entries_list,
            "q": ctx.q,
            "rank": ctx.core_rank,
            "mode_perm": list(ctx.mode_perm),
            "fixed_A0": sp.get("fixed_A0"),
            "fixed_B0": sp.get("fixed_B0"),
            "forbidden_A_vecs": sp.get("forbidden_A_vecs") or [],
            "forbidden_B_vecs": sp.get("forbidden_B_vecs") or [],
            "timeout_sec": timeout_sec,
            "solver_mode": str(args.solver),
            "drat_trim_concurrency": int(args.drat_trim_concurrency),
            "drat_trim_timeout": float(args.drat_trim_timeout),
            "deadline_epoch": deadline_epoch,
            "max_rec_level": int(args.max_rec_level),
            "recube_depth": int(args.recube_depth),
            "max_raw_lrat_bytes": int(args.max_raw_lrat_gb * (1024 ** 3)),
            "archive_ref_lrat": bool(args.archive_lrat),
            "archive_lrat": bool(
                args.archive_lrat
                and (
                    spec.get("is_refutation", False)
                    or args.max_lrat_archive_gb <= 0
                    or (archive_bytes_est / (1024 ** 3)) < float(args.max_lrat_archive_gb) * 0.90
                )
            ),
            "tmp_dir": str(tmp_dir),
            "lrat_dir": str(lrat_dir),
            "cancel_flag_path": str(tmp_dir / f"cancel_{tid}.flag"),
            "global_stop_path": str(global_stop_path),
        }

    def check_target_completion(tid: str) -> None:
        tm = state["targets"][tid]
        if tm["status"] in ("UNSAT_LRAT", "SAT"):
            return
        if (
            len(tm["pending_specs"]) == 0
            and count_in_flight(tid) == 0
            and len(tm["hard_timeout_specs"]) == 0
        ):
            tm["status"] = "UNSAT_LRAT"
            tot = tm["imported_verified_count"] + tm["new_verified_count"]
            print(
                f"[{utc_now_iso()}] *** [CERTIFIED 100% UNSAT+LRAT] {tid}: "
                f"{tm['imported_verified_count']} imported + {tm['new_verified_count']} new = {tot} verified "
                f"| CPU={tm['total_cpu_sec']:.1f}s | conf={tm['total_conflicts']:,} "
                f"| implied R >= {tm['implied_full_lb_if_unsat']} ***",
                flush=True,
            )
            save_state(final=False)

    def next_spec_to_launch() -> Optional[Tuple[str, Dict[str, Any]]]:
        for tid in target_order:
            tm = state["targets"].get(tid)
            if tm is not None and tm["status"] in ("UNSAT_LRAT", "SAT"):
                continue
            if tm is None or tid not in contexts:
                ensure_target_ready(tid)
                tm = state["targets"][tid]
            if tm["pending_specs"]:
                spec = tm["pending_specs"].pop(0)
                return tid, spec
        return None

    write_status("RUNNING")
    save_state(final=False)
    last_status_ts = time.time()
    last_state_ts = time.time()

    with ProcessPoolExecutor(max_workers=int(args.workers)) as pool:
        def fill_pool() -> None:
            nonlocal disk_low, campaign_state
            while len(in_flight) < int(args.workers):
                if stop_requested or time.time() >= deadline_epoch - 3.0:
                    return
                f_disk = free_gb(lrat_dir)
                f_tmp = free_gb(tmp_dir)
                if f_disk < float(args.disk_min_gb) or f_tmp < 8.0:
                    if not disk_low:
                        print(
                            f"[{utc_now_iso()}] [DISK_LOW] Pausing new launches! "
                            f"free_disk={f_disk:.2f}GB (min={args.disk_min_gb}GB), free_tmp={f_tmp:.2f}GB",
                            flush=True,
                        )
                    disk_low = True
                    campaign_state = "DISK_LOW"
                    write_status("DISK_LOW")
                    return
                if disk_low and f_disk >= float(args.disk_min_gb) + 1.0 and f_tmp >= 10.0:
                    print(
                        f"[{utc_now_iso()}] Disk space recovered ({f_disk:.2f}GB free); resuming launches.",
                        flush=True,
                    )
                    disk_low = False
                    campaign_state = "RUNNING"

                nxt = next_spec_to_launch()
                if nxt is None:
                    return
                tid, spec = nxt
                payload = make_worker_payload(tid, spec)
                fut = pool.submit(worker_solve_leaf, payload)
                in_flight[fut] = spec

        fill_pool()

        while True:
            now = time.time()
            if not in_flight:
                if stop_requested:
                    campaign_state = "STOPPED"
                    break
                if now >= deadline_epoch - 3.0:
                    campaign_state = "BUDGET_EXPIRED"
                    break
                if disk_low:
                    # Wait cleanly in DISK_LOW pause until space frees up or budget expires
                    write_status("DISK_LOW")
                    save_state(final=False)
                    time.sleep(min(30.0, max(1.0, deadline_epoch - time.time())))
                    fill_pool()
                    continue
                # Check if all targets are complete or only hard timeouts remain
                all_done = True
                for tid in target_order:
                    tm = state["targets"].get(tid)
                    if tm is None:
                        ensure_target_ready(tid)
                        tm = state["targets"][tid]
                    check_target_completion(tid)
                    if tm["status"] not in ("UNSAT_LRAT", "SAT") and tm["pending_specs"]:
                        all_done = False
                if all_done:
                    campaign_state = "COMPLETED"
                    break
                fill_pool()
                if not in_flight:
                    campaign_state = "COMPLETED"
                    break

            done_futs, _ = wait(list(in_flight.keys()), timeout=10.0, return_when=FIRST_COMPLETED)

            for fut in done_futs:
                spec = in_flight.pop(fut)
                tid = spec["target_id"]
                tm = state["targets"][tid]
                ver_log = run_dir / f"verified_{tid}.jsonl"
                tree_log = run_dir / f"recube_trees_{tid}.jsonl"

                try:
                    res = fut.result()
                except Exception as exc:
                    print(
                        f"[{utc_now_iso()}] [ERROR] Worker exception on {tid}:{spec['branch_tag']}: {exc}",
                        flush=True,
                    )
                    tm["hard_timeout_count"] += 1
                    tm["hard_timeout_specs"].append(compact_spec(spec))
                    continue

                st = res["status"]
                conf = int(res.get("conflicts", 0))
                cpu = float(res.get("job_cpu_sec", 0.0))
                tm["total_conflicts"] += conf
                tm["total_cpu_sec"] = round(tm["total_cpu_sec"] + cpu, 3)
                session_conflicts += conf
                session_cpu += cpu

                if st == "SAT":
                    if tm["status"] != "SAT":
                        w_path = save_witness(contexts[tid], res["factors_c"], res["branch_tag"], witness_dir)
                        tm["status"] = "SAT"
                        try:
                            tm["witness_file"] = str(w_path.relative_to(REPO_ROOT))
                        except ValueError:
                            tm["witness_file"] = str(w_path)
                        tm["pending_specs"] = []
                        tm["hard_timeout_specs"] = []
                        # Signal sibling workers on this target to abort immediately
                        (tmp_dir / f"cancel_{tid}.flag").write_text("SAT\n", encoding="utf-8")
                        print(
                            f"[{utc_now_iso()}] *** [VERIFIED SAT WITNESS] {tid} ({res['branch_tag']}) "
                            f"in {res['job_wall_sec']}s ({conf:,} conf) -> saved to {tm['witness_file']} ***",
                            flush=True,
                        )
                        save_state(final=False)

                elif st == "UNSAT":
                    if tm["status"] == "SAT":
                        continue
                    assert res.get("lrat_verified"), f"Missing lrat_verified on {tid}:{res['branch_tag']}"
                    bt = res["branch_tag"]
                    solver_used = str(res.get("solver", "cadical-3.1.0"))
                    if res.get("fallback_from_kissat"):
                        session_fallbacks += 1
                        print(
                            f"[{utc_now_iso()}] [FALLBACK] {tid}:{bt} fell back to {solver_used} "
                            f"(reason={res['fallback_from_kissat']})",
                            flush=True,
                        )
                    if bt not in verified_sets[tid]:
                        verified_sets[tid].add(bt)
                        tm["verified_tags"].append(bt)
                        tm["new_verified_count"] += 1
                        zst_b = int(res.get("lrat_zst_bytes", 0))
                        tm["lrat_zst_bytes"] += zst_b
                        archive_bytes_est += zst_b
                        sc = tm.setdefault("solver_counts", {})
                        sc[solver_used] = int(sc.get(solver_used, 0)) + 1
                        session_solved += 1
                        ver_entry: Dict[str, Any] = {
                            "branch_tag": bt,
                            "branch_id": int(res["branch_id"]),
                            "is_refutation": bool(res.get("is_refutation", False)),
                            "rec_level": int(res.get("rec_level", 0)),
                            "solver": solver_used,
                            "drat_trim_sec": float(res.get("drat_trim_sec", 0.0)),
                            "conflicts": conf,
                            "cpu_sec": cpu,
                            "wall_sec": res.get("job_wall_sec", 0.0),
                            "raw_lrat_bytes": int(res.get("raw_lrat_bytes", 0)),
                            "raw_lrat_sha256": res.get("raw_lrat_sha256", ""),
                            "lrat_zst_bytes": int(res.get("lrat_zst_bytes", 0)),
                            "lrat_zst_sha256": res.get("lrat_zst_sha256", ""),
                            "lrat_zst_path": res.get("lrat_zst_path", ""),
                            "ts": utc_now_iso(),
                        }
                        if res.get("fallback_from_kissat"):
                            ver_entry["fallback_from_kissat"] = res["fallback_from_kissat"]
                        append_jsonl(ver_log, ver_entry)
                    check_target_completion(tid)

                elif st == "RECUBED":
                    if tm["status"] == "SAT":
                        continue
                    tm["recubed_count"] += 1
                    append_jsonl(tree_log, {
                        "parent_tag": res["branch_tag"],
                        "branch_id": int(res["branch_id"]),
                        "rec_level": int(res["rec_level"]),
                        "next_level": int(res["next_level"]),
                        "reason": res.get("reason", "TIMEOUT"),
                        "used_fallback_cubes": bool(res.get("used_fallback_cubes", False)),
                        "ref_tag": res["ref_tag"],
                        "child_tags": res["child_tags"],
                        "n_cubes": int(res["n_cubes"]),
                        "cubes": res["cubes"],
                        "ts": utc_now_iso(),
                    })
                    ref_rec = res.get("ref_verified")
                    if ref_rec is not None:
                        rtag = ref_rec["branch_tag"]
                        rsolver = str(ref_rec.get("solver", "cadical-3.1.0"))
                        if ref_rec.get("fallback_from_kissat"):
                            session_fallbacks += 1
                            print(
                                f"[{utc_now_iso()}] [FALLBACK] {tid}:{rtag} fell back to {rsolver} "
                                f"(reason={ref_rec['fallback_from_kissat']})",
                                flush=True,
                            )
                        if rtag not in verified_sets[tid]:
                            verified_sets[tid].add(rtag)
                            tm["verified_tags"].append(rtag)
                            tm["new_verified_count"] += 1
                            rz_b = int(ref_rec.get("lrat_zst_bytes", 0))
                            tm["lrat_zst_bytes"] += rz_b
                            archive_bytes_est += rz_b
                            sc = tm.setdefault("solver_counts", {})
                            sc[rsolver] = int(sc.get(rsolver, 0)) + 1
                            session_solved += 1
                            append_jsonl(ver_log, {**ref_rec, "ts": utc_now_iso()})
                    added = 0
                    for ch in res.get("children", []):
                        if ch["branch_tag"] not in verified_sets[tid]:
                            tm["pending_specs"].append(compact_spec(ch))
                            added += 1
                    sort_pending_specs(tm["pending_specs"])
                    print(
                        f"[{utc_now_iso()}] [RECUBE] {tid}:{res['branch_tag']} ({res.get('reason')}) -> "
                        f"{res['n_cubes']} sub-cubes (ref={'VERIFIED' if ref_rec else 'QUEUED'}, "
                        f"enqueued={added}, lvl={res['next_level']})",
                        flush=True,
                    )

                elif st == "BUDGET_STOP":
                    if tm["status"] not in ("UNSAT_LRAT", "SAT"):
                        tm["pending_specs"].insert(0, compact_spec(spec))

                elif st == "CANCELLED_SAT":
                    pass

                else:
                    if tm["status"] != "SAT":
                        tm["hard_timeout_count"] += 1
                        tm["hard_timeout_specs"].append(compact_spec(spec))
                        print(
                            f"[{utc_now_iso()}] [HARD_TIMEOUT] {tid}:{spec['branch_tag']} "
                            f"status={st} lvl={spec.get('rec_level')} cpu={cpu:.1f}s",
                            flush=True,
                        )

            fill_pool()

            now = time.time()
            if now - last_status_ts >= float(args.status_interval):
                if now - last_archive_sync_ts >= 600.0:
                    archive_bytes_est = dir_size_bytes(lrat_dir)
                    last_archive_sync_ts = now
                if max_archive_gb > 0 and archive_bytes_est > int(max_archive_gb * (1024 ** 3)):
                    n_pr, gb_pr = enforce_lrat_archive_budget(
                        lrat_dir, max_archive_gb, run_dir, protected_targets=protected_targets
                    )
                    archive_bytes_est = dir_size_bytes(lrat_dir)
                    last_archive_sync_ts = now
                    if n_pr > 0:
                        print(
                            f"[{utc_now_iso()}] [ARCHIVE_CAP] Pruned {n_pr} largest verified .lrat.zst "
                            f"({gb_pr:.2f} GB freed) | free_disk={free_gb(lrat_dir):.2f}GB",
                            flush=True,
                        )
                write_status("DISK_LOW" if disk_low else "RUNNING")
                el = max(0.001, now - t_start)
                ep = session_cpu / el
                parts = []
                for tid in target_order:
                    tm = state["targets"].get(tid)
                    if tm is None:
                        continue
                    tot_v = tm["imported_verified_count"] + tm["new_verified_count"]
                    parts.append(
                        f"{tid}:{tm['status']}(v={tot_v},p={len(tm['pending_specs'])},f={count_in_flight(tid)},r={tm['recubed_count']})"
                    )
                print(
                    f"[{utc_now_iso()}] [t={el:6.0f}s/{args.wall_budget}s eff={ep:5.2f}/{args.workers} "
                    f"disk={free_gb(lrat_dir):.1f}GB solved={session_solved} ({session_solved*3600.0/el:.0f}/hr)] "
                    + " | ".join(parts),
                    flush=True,
                )
                last_status_ts = now

            if now - last_state_ts >= float(args.state_interval):
                save_state(final=False)
                last_state_ts = now

    # Final cleanup of ephemeral scratch dir
    for f in tmp_dir.iterdir():
        try:
            if f.is_file():
                f.unlink()
            elif f.is_dir():
                shutil.rmtree(f, ignore_errors=True)
        except OSError:
            pass

    save_state(final=True)
    write_status(campaign_state)

    el = max(0.001, time.time() - t_start)
    print(
        f"[{utc_now_iso()}] Orchestrator exited cleanly | state={campaign_state} | "
        f"wall={el:.1f}s | cpu={session_cpu:.1f}s | eff_par={session_cpu/el:.2f}/{args.workers} | "
        f"solved={session_solved} | conflicts={session_conflicts:,} | free_disk={free_gb(lrat_dir):.2f}GB",
        flush=True,
    )
    return 0


def parse_args(argv: Optional[List[str]] = None) -> argparse.Namespace:
    p = argparse.ArgumentParser(description="Overnight Frontier SAT/LRAT Campaign Orchestrator")
    p.add_argument("--wall-budget", type=float, default=28800.0, help="Wall-clock budget in seconds (default: 28800)")
    p.add_argument("--workers", type=int, default=16, help="Number of parallel worker processes (default: 16)")
    p.add_argument(
        "--run-dir",
        type=str,
        default=str(REPO_ROOT / "runs/2026-12-07-overnight-frontier-campaign"),
        help="Directory for state.json, status.json, logs, and reports",
    )
    p.add_argument(
        "--lrat-dir",
        type=str,
        default=str(REPO_ROOT / "work/overnight_frontier_lrat"),
        help="Directory for verified .lrat.zst proof archives",
    )
    p.add_argument(
        "--witness-dir",
        type=str,
        default=str(REPO_ROOT / "results/witnesses"),
        help="Directory for independently verified SAT witnesses",
    )
    p.add_argument(
        "--tmp-dir",
        type=str,
        default="/tmp/run016_cadical_scratch",
        help="Ephemeral tmpfs scratch directory for transient .cnf and raw .lrat files",
    )
    p.add_argument("--disk-min-gb", type=float, default=20.0, help="Minimum free disk space in GB before DISK_LOW pause")
    p.add_argument("--ss3-timeout", type=float, default=420.0, help="Per-leaf soft timeout (s) for ss3_f2_r10")
    p.add_argument("--hard-timeout", type=float, default=600.0, help="Per-leaf soft timeout (s) for harder targets")
    p.add_argument("--max-raw-lrat-gb", type=float, default=2.5, help="Per-worker raw LRAT size cap (GB) before re-cubing")
    p.add_argument("--max-rec-level", type=int, default=12, help="Maximum adaptive re-cube recursion depth")
    p.add_argument("--recube-depth", type=int, default=4, help="march_cu lookahead depth for adaptive re-cubing")
    p.add_argument("--status-interval", type=float, default=60.0, help="Seconds between status.json updates")
    p.add_argument("--state-interval", type=float, default=120.0, help="Seconds between state.json checkpoints")
    p.add_argument("--targets", type=str, default=",".join(DEFAULT_TARGET_ORDER), help="Comma-separated target priority queue")
    p.add_argument("--archive-lrat", dest="archive_lrat", action="store_true", default=True, help="Keep zstd-9 verified LRAT archives")
    p.add_argument("--no-archive-lrat", dest="archive_lrat", action="store_false", help="Verify LRAT with lrat-check then discard")
    p.add_argument("--max-lrat-archive-gb", type=float, default=12.0, help="Rolling cap on retained .lrat.zst archive size in GB (0 = unlimited; refutations & small leaves kept, all leaves still lrat-check verified + SHA256 logged)")
    p.add_argument(
        "--solver",
        type=str,
        choices=["auto", "cadical", "cadical-unsat", "kissat-unsat"],
        default="auto",
        help="SAT solver backend: 'auto' (kissat-unsat for F_2, cadical-unsat for F_3), 'cadical', 'cadical-unsat', or 'kissat-unsat'",
    )
    p.add_argument(
        "--drat-trim-concurrency",
        type=int,
        default=12,
        help="Maximum concurrent drat-trim -L processes under kissat-unsat (default: 12)",
    )
    p.add_argument(
        "--drat-trim-timeout",
        type=float,
        default=480.0,
        help="Dedicated timeout (seconds) for drat-trim -L proof conversion under --solver kissat-unsat (default: 480)",
    )
    return p.parse_args(argv)


if __name__ == "__main__":
    sys.exit(run_orchestrator(parse_args()))
