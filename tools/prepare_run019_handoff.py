#!/usr/bin/env python3
"""Prepare the Python Run 018 -> Rust Run 019 handoff for `kt4_d1_f2_r11` (read-only on sources).

Creates a fresh `frontier-orch` run directory holding ONLY the `kt4_d1_f2_r11` checkpoint:

  * `state.json`: a new single-target CampaignState. The Run 018 target record is copied verbatim
    except that every `hard_timeout_specs` leaf is re-queued into `pending_specs` (zero dropped
    leaves), `hard_timeout_count` is reset, and the 2,643 Run 018 leaves are accounted as
    `imported_verified_count` (so `new_verified_count` measures Run 019 progress only).
  * `verified_<tid>.jsonl`, `recube_trees_<tid>.jsonl`, `target_specs_cache/<tid>.json`: byte copies.
  * `<lrat-out>/<tid>/*.lrat.zst`: byte copies of every retained Run 018 archive, laid out the way
    `frontier-orch` archives (`<lrat-dir>/<tid>/<tag>.lrat.zst`), so the closure verifier and the
    rolling archive budget see one consistent tree.
  * `handoff_manifest.json`: provenance with SHA-256 of every copied source file.

Sources (`runs/2026-12-07-overnight-frontier-campaign/`, `work/overnight_frontier_lrat/`) are
never written. Refuses to overwrite an existing destination unless `--force`.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import shutil
import sys
import time
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
TID = "kt4_d1_f2_r11"


def sha256_file(p: Path) -> str:
    h = hashlib.sha256()
    with p.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--src-run", type=Path, default=REPO_ROOT / "runs/2026-12-07-overnight-frontier-campaign")
    ap.add_argument("--src-lrat", type=Path, default=REPO_ROOT / "work/overnight_frontier_lrat")
    ap.add_argument("--out-run", type=Path, default=REPO_ROOT / "runs/2026-12-08-run019-rust-ml")
    ap.add_argument("--out-lrat", type=Path, default=REPO_ROOT / "work/run019_lrat")
    ap.add_argument("--force", action="store_true", help="overwrite an existing destination")
    args = ap.parse_args()

    for d in (args.out_run, args.out_lrat / TID):
        if d.exists() and any(d.iterdir()):
            if not args.force:
                print(f"refusing to overwrite non-empty {d} (use --force)", file=sys.stderr)
                return 1
            shutil.rmtree(d)

    src_state = json.loads((args.src_run / "state.json").read_text(encoding="utf-8"))
    tm = dict(src_state["targets"][TID])
    n_ver, n_pend, n_ht = len(tm["verified_tags"]), len(tm["pending_specs"]), len(tm["hard_timeout_specs"])

    ver_lines = (args.src_run / f"verified_{TID}.jsonl").read_text(encoding="utf-8").splitlines()
    ver_tags = [json.loads(l)["branch_tag"] for l in ver_lines if l.strip()]
    assert len(ver_tags) == len(set(ver_tags)) == n_ver, "verified log / state.verified_tags mismatch"
    assert set(ver_tags) == set(tm["verified_tags"]), "verified log tags differ from state.verified_tags"

    ht_tags = [s["branch_tag"] for s in tm["hard_timeout_specs"]]
    pending = list(tm["pending_specs"]) + list(tm["hard_timeout_specs"])
    tags = [s["branch_tag"] for s in pending]
    assert len(tags) == len(set(tags)), "duplicate pending tags"
    assert not set(tags) & set(ver_tags), "pending leaf already verified"

    tm.update(
        status="ACTIVE",
        imported_from=f"{args.src_run.relative_to(REPO_ROOT)} (Run 018, Python orchestrator)",
        imported_verified_count=n_ver,
        new_verified_count=0,
        hard_timeout_count=0,
        pending_specs=pending,
        hard_timeout_specs=[],
    )
    now = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())
    state = {
        "version": 1,
        "created_utc": now,
        "updated_utc": now,
        "target_order": [TID],
        "runs_count": 0,
        "cumulative_wall_sec": 0.0,
        "cumulative_cpu_sec": 0.0,
        "cumulative_conflicts": 0,
        "final": False,
        "targets": {TID: tm},
    }

    args.out_run.mkdir(parents=True, exist_ok=True)
    (args.out_run / "target_specs_cache").mkdir(exist_ok=True)
    copies = {
        f"verified_{TID}.jsonl": args.src_run / f"verified_{TID}.jsonl",
        f"recube_trees_{TID}.jsonl": args.src_run / f"recube_trees_{TID}.jsonl",
        f"target_specs_cache/{TID}.json": args.src_run / f"target_specs_cache/{TID}.json",
    }
    manifest_files = {}
    for rel, src in copies.items():
        shutil.copy2(src, args.out_run / rel)
        assert sha256_file(src) == sha256_file(args.out_run / rel)
        manifest_files[rel] = {"source": str(src.relative_to(REPO_ROOT)), "sha256": sha256_file(src)}

    zdst = args.out_lrat / TID
    zdst.mkdir(parents=True, exist_ok=True)
    zsrcs = sorted((args.src_lrat / TID).glob("*.lrat.zst"))
    zbytes = 0
    for z in zsrcs:
        shutil.copy2(z, zdst / z.name)
        zbytes += z.stat().st_size
    n_zst_refs = sum(1 for l in ver_lines if l.strip() and json.loads(l).get("lrat_zst_path"))
    assert len(zsrcs) == n_zst_refs, f"{len(zsrcs)} archives vs {n_zst_refs} records with lrat_zst_path"

    tmp = args.out_run / "state.json.tmp"
    tmp.write_text(json.dumps(state, indent=1) + "\n", encoding="utf-8")
    tmp.replace(args.out_run / "state.json")

    manifest = {
        "handoff": "Run 018 (Python) -> Run 019 (Rust frontier-orch)",
        "target": TID,
        "created_utc": now,
        "source_state": str((args.src_run / "state.json").relative_to(REPO_ROOT)),
        "source_state_sha256": sha256_file(args.src_run / "state.json"),
        "run018": {"verified": n_ver, "recube_trees": len([l for l in (args.src_run / f"recube_trees_{TID}.jsonl").read_text().splitlines() if l.strip()]),
                   "pending_specs": n_pend, "hard_timeout_specs": n_ht},
        "run019_initial": {"verified": n_ver, "pending_specs": len(pending), "hard_timeout_specs": 0,
                           "requeued_hard_timeout_tags": ht_tags},
        "lrat_archives": {"source_dir": str((args.src_lrat / TID).relative_to(REPO_ROOT)),
                          "dest_dir": str(zdst.relative_to(REPO_ROOT)), "files": len(zsrcs), "bytes": zbytes},
        "files": manifest_files,
    }
    (args.out_run / "handoff_manifest.json").write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
    print(f"[HANDOFF] {TID}: verified={n_ver} pending={n_pend}+{n_ht} requeued -> {len(pending)} "
          f"hard_timeout=0 | {len(zsrcs)} .lrat.zst ({zbytes / 1e6:.1f} MB) -> {zdst}")
    print(f"[HANDOFF] wrote {args.out_run}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
