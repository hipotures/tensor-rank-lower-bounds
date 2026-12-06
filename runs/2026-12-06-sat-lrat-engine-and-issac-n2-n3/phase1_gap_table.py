"""
Phase 1: Verify all 19 ISSAC '26 structured MM tensors (n=2,3,4), extract published UBs
from work/ref/flip-cpd/data/schemes_paper, compute exact F_2 / F_3 concise dimensions and
Koszul lower bounds, and emit the ranked Gap Table.
"""

from __future__ import annotations

import json
import os
import re
import sys
import time
from pathlib import Path
from typing import Dict, List, Tuple

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / "code"))

from structured_tensors import (
    ISSAC_FAMILIES,
    build_structured_tensor,
    compute_algebraic_lbs,
    concise_reduction,
    permute_tensor,
    verify_bilinear_oracle,
    verify_concise_lift,
)


def parse_flip_cpd_catalog(schemes_dir: Path) -> Dict[Tuple[str, int], Dict[str, int]]:
    """
    Parse filenames like `sw-444-rank31-rec-0-0-0-q.txt` (excluding recursive suffixes a/b/c)
    to extract best published UBs over Z and Q.
    """
    pat = re.compile(r"^([a-z]{2})-(\d)(\d)(\d)-rank(\d+)-rec-\d+-\d+-\d+-([qz])\.txt$")
    catalog: Dict[Tuple[str, int], Dict[str, int]] = {}
    for p in sorted(schemes_dir.glob("*.txt")):
        m = pat.match(p.name)
        if not m:
            continue
        op, n1, n2, n3, rank_s, ring = m.groups()
        if not (n1 == n2 == n3):
            continue
        n = int(n1)
        rank = int(rank_s)
        key = (op, n)
        rec = catalog.setdefault(key, {})
        k_ring = f"ub_{ring}"
        if k_ring not in rec or rank < rec[k_ring]:
            rec[k_ring] = rank
    return catalog


def main() -> None:
    t0 = time.time()
    out_dir = REPO_ROOT / "runs/2026-12-06-sat-lrat-engine-and-issac-n2-n3/results"
    out_dir.mkdir(parents=True, exist_ok=True)

    # 1. Zero-trust bilinear oracle verification for all 19 families + gg across n=2,3,4
    print("=== 1. Zero-Trust Bilinear Oracle Verification (20 random int trials each) ===")
    for n in (2, 3, 4):
        for op in (*ISSAC_FAMILIES, "gg"):
            ok = verify_bilinear_oracle(op, n, n_trials=20)
            if not ok:
                raise RuntimeError(f"ORACLE FAILURE on ({op}, n={n})!")
    print("PASS: All 20 families x {n=2,3,4} (60 tensors) match exact dense matrix multiplication.")

    # 2. Exact integer isomorphisms (uu == ut, ug == gt) and mod-2 equivalences
    print("\n=== 2. Exact Isomorphisms & Mod-2 Equivalence Classes ===")
    iso_checks = []
    for n in (2, 3, 4):
        for a, b in (("uu", "ut"), ("ug", "gt")):
            Ta = build_structured_tensor(a, n)
            Tb = build_structured_tensor(b, n)
            Tb_swapped = permute_tensor(Tb, (2, 1, 0))
            assert Ta.dims == Tb_swapped.dims and Ta.entries == Tb_swapped.entries, (
                f"Expected exact mode-(2,1,0) iso between {a}{n} and {b}{n}"
            )
            iso_checks.append(f"{a}{n} == perm(2,1,0)({b}{n})")
    print("PASS exact Z isomorphisms:", ", ".join(iso_checks))

    # Mod-2 equivalences (identical entries mod 2, or mode-(2,1,0) identical)
    f2_canonical: Dict[Tuple[str, int], str] = {}
    for n in (2, 3, 4):
        sigs: Dict[Tuple, str] = {}
        equiv_groups: Dict[str, List[str]] = {}
        for op in ISSAC_FAMILIES:
            Tm = build_structured_tensor(op, n).mod(2)
            # Canonical signature invariant under mode-(2,1,0) swap
            sig_a = (Tm.dims, tuple(sorted(Tm.entries.items())))
            Tm_s = permute_tensor(Tm, (2, 1, 0))
            sig_b = (Tm_s.dims, tuple(sorted(Tm_s.entries.items())))
            # Also check mode-(1,0,2) swap (e.g. A*B vs B*A)
            Tm_t = permute_tensor(Tm, (1, 0, 2))
            sig_c = (Tm_t.dims, tuple(sorted(Tm_t.entries.items())))
            sig = min(sig_a, sig_b, sig_c)
            if sig in sigs:
                rep = sigs[sig]
            else:
                rep = op
                sigs[sig] = rep
            f2_canonical[(op, n)] = rep
            equiv_groups.setdefault(rep, []).append(op)
        if n == 3:
            print(f"F_2 equivalence classes (n={n}, {len(equiv_groups)} distinct out of 19):")
            for rep, members in equiv_groups.items():
                if len(members) > 1:
                    print(f"  rep={rep}: {members}")

    # F_3 equivalences (uu==ut, ug==gt)
    f3_canonical: Dict[Tuple[str, int], str] = {}
    for n in (2, 3, 4):
        for op in ISSAC_FAMILIES:
            if op == "ut":
                f3_canonical[(op, n)] = "uu"
            elif op == "gt":
                f3_canonical[(op, n)] = "ug"
            else:
                f3_canonical[(op, n)] = op

    # 3. Parse published ISSAC '26 catalog
    schemes_dir = REPO_ROOT / "work/ref/flip-cpd/data/schemes_paper"
    catalog = parse_flip_cpd_catalog(schemes_dir)
    # Propagate exact Z-isomorphism UBs between uu<->ut and ug<->gt
    for n in (2, 3, 4):
        for a, b in (("uu", "ut"), ("ug", "gt")):
            ra = catalog.get((a, n), {})
            rb = catalog.get((b, n), {})
            merged = {}
            for k in ("ub_z", "ub_q"):
                vals = [d[k] for d in (ra, rb) if k in d]
                if vals:
                    merged[k] = min(vals)
            if merged:
                catalog[(a, n)] = dict(merged)
                catalog[(b, n)] = dict(merged)

    # Known external/prior records noted in prompt (cross-check)
    # ug4 = 34 Z_T (already in flip-cpd as 34 Z/Q), sw4 = 33 Z_T / 31 Q (31 Q in flip-cpd, 35 Z in flip-cpd)
    prior_notes = {
        ("ug", 4): "34 Z_T (matches flip-cpd Z=34, Q=34)",
        ("sw", 4): "33 Z_T / 31 Q (flip-cpd has Z=35, Q=31)",
    }

    # 4. Build full Gap Table across n=2, 3, 4
    rows = []
    for n in (2, 3, 4):
        for op in ISSAC_FAMILIES:
            T = build_structured_tensor(op, n)
            naive = T.naive_rank()
            cat = catalog.get((op, n), {})
            ub_z = cat.get("ub_z", naive)
            ub_q = cat.get("ub_q", ub_z)
            ub_best = min(naive, ub_z, ub_q)

            # Concise & Algebraic LB over F_2 and F_3
            Tc2, lifts2 = concise_reduction(T, 2)
            assert verify_concise_lift(T, Tc2, lifts2, 2), f"Concise lift F_2 failed on {op}{n}"
            lb2 = compute_algebraic_lbs(Tc2, 2, n_rand_proj=25, seed=100 + n)

            Tc3, lifts3 = concise_reduction(T, 3)
            assert verify_concise_lift(T, Tc3, lifts3, 3), f"Concise lift F_3 failed on {op}{n}"
            lb3 = compute_algebraic_lbs(Tc3, 3, n_rand_proj=25, seed=200 + n)

            # Note: For F_2, a scheme over Z/Z[1/2] with odd denominators reduces mod 2,
            # while a Q scheme with 1/2 does NOT necessarily reduce mod 2!
            # So UB_F2 <= UB_Z (always), while UB_F3 <= UB_Z and UB_F3 <= UB_Q if denominators coprime to 3.
            rows.append({
                "op": op,
                "n": n,
                "raw_dims": list(T.dims),
                "nnz_Z": len(T.entries),
                "naive": naive,
                "ub_z": ub_z,
                "ub_q": ub_q,
                "ub_best": ub_best,
                "f2_rep": f2_canonical[(op, n)],
                "f3_rep": f3_canonical[(op, n)],
                "f2": lb2,
                "f3": lb3,
                "gap_f2_vs_ubz": ub_z - lb2["best_lb"],
                "gap_f3_vs_ubbest": ub_best - lb3["best_lb"],
                "note": prior_notes.get((op, n), ""),
            })

    out_path = out_dir / "issac_gap_table.json"
    with open(out_path, "w") as f:
        json.dump(
            {
                "elapsed_sec": round(time.time() - t0, 2),
                "n_families": len(ISSAC_FAMILIES),
                "rows": rows,
            },
            f,
            indent=2,
        )

    # Print concise Gap Table by n
    for n in (2, 3, 4):
        print(f"\n=== ISSAC '26 GAP TABLE (n = {n}) ===")
        print(
            f"{'op':<4} {'raw_dims':<12} {'naive':>5} {'UB_Z':>5} {'UB_Q':>5} | "
            f"{'F2_rep':<6} {'F2_dim':<11} {'LB2':>3} {'gap2':>4} | "
            f"{'F3_dim':<11} {'LB3':>3} {'gap3':>4} | {'best_alg_detail'}"
        )
        print("-" * 105)
        sub = [r for r in rows if r["n"] == n]
        sub.sort(key=lambda r: (r["ub_best"] - 1, r["gap_f3_vs_ubbest"], sum(r["raw_dims"])))
        for r in sub:
            rd = "x".join(map(str, r["raw_dims"]))
            d2 = "x".join(map(str, r["f2"]["concise_dims"]))
            d3 = "x".join(map(str, r["f3"]["concise_dims"]))
            det = r["f3"]["best_detail"] if r["f3"]["best_lb"] >= r["f2"]["best_lb"] else r["f2"]["best_detail"]
            print(
                f"{r['op']:<4} {rd:<12} {r['naive']:>5} {r['ub_z']:>5} {r['ub_q']:>5} | "
                f"{r['f2_rep']:<6} {d2:<11} {r['f2']['best_lb']:>3} {r['gap_f2_vs_ubz']:>4} | "
                f"{d3:<11} {r['f3']['best_lb']:>3} {r['gap_f3_vs_ubbest']:>4} | {det}"
            )

    print(f"\nSaved Gap Table to {out_path} in {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()
