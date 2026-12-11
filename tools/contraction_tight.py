#!/usr/bin/env python3
"""Versioned symbolic rank-tight contraction constraints over F2.

For each selected nonzero direction u, M = T(u,.,.) has rank rho.
Every decomposition must activate at least rho terms. If exactly rho
terms are active, their B and C factors lie in the column and row
spaces of M. This applies also to non-minimal encodings.

Keep clause order and variable allocation stable for ENCODING. Changes
to either require a new encoding identifier and a retained replay path.
"""
from __future__ import annotations

import argparse
from itertools import combinations
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "code"))
from sat_tensor_rank import CNFBuilder
from structured_tensors import permute_tensor

ENCODING = "f2-contraction-tight-v1"
MAX_DIRECTIONS = 63


def directions(dimension):
    """Exhaust small spaces; otherwise use a bounded, deterministic subset."""
    if dimension <= 6:
        yield from range(1, 1 << dimension)
        return
    count = 0
    for weight in (1, 2):
        for indices in combinations(range(dimension), weight):
            if count == MAX_DIRECTIONS:
                return
            yield sum(1 << i for i in indices)
            count += 1


def rref(rows, width):
    """Bit-packed F2 reduced row echelon form and pivot coordinates."""
    rows = list(rows)
    pivots = []
    for j in range(width):
        k = len(pivots)
        pivot = next((i for i in range(k, len(rows)) if rows[i] & (1 << j)), None)
        if pivot is None:
            continue
        rows[k], rows[pivot] = rows[pivot], rows[k]
        for i in range(len(rows)):
            if i != k and rows[i] & (1 << j):
                rows[i] ^= rows[k]
        pivots.append(j)
    return rows[:len(pivots)], pivots


def nullspace(rows, width):
    """Return a deterministic basis of vectors orthogonal to every row."""
    reduced, pivots = rref(rows, width)
    pivot_set = set(pivots)
    basis = []
    for j in range(width):
        if j in pivot_set:
            continue
        mask = 1 << j
        for row, p in zip(reduced, pivots):
            if row & (1 << j):
                mask |= 1 << p
        basis.append(mask)
    return basis


def parity(cnf, literals, false_lit):
    """Return a literal equivalent to the XOR of all supplied literals."""
    if not literals:
        return false_lit
    x = literals[0]
    for y in literals[1:]:
        z = cnf.new_var()
        cnf.add(-x, -y, -z)
        cnf.add(x, y, -z)
        cnf.add(x, -y, z)
        cnf.add(-x, y, z)
        x = z
    return x


def thresholds(cnf, literals, limit, true_lit):
    """Exact prefix DP: result[k] iff at least k inputs are true.

    Encode y <-> a OR (x AND b), where a is the previous prefix's
    threshold k and b its threshold k-1. Both directions matter:
    the higher-threshold guard must not be spuriously satisfiable.
    """
    prev = [true_lit] + [-true_lit] * limit
    for i, x in enumerate(literals, 1):
        curr = [true_lit] + [-true_lit] * limit
        for k in range(1, min(i, limit) + 1):
            a, b = prev[k], prev[k - 1]
            y = cnf.new_var()
            cnf.add(-a, y)
            cnf.add(-x, -b, y)
            cnf.add(-y, a, x)
            cnf.add(-y, a, b)
            curr[k] = y
        prev = curr
    return prev


def extra_clauses(enc, tensor):
    """Build only the new clauses, retaining the original variable IDs."""
    if enc.q != 2:
        raise ValueError("Symbolic contraction encoding requires F2")
    tp = permute_tensor(tensor, enc.perm)
    da, db, dc = tp.dims
    rank = enc.rank
    if tuple(enc.dims_abc) != (da, db, dc):
        raise ValueError("Tensor geometry and factor layout differ")
    cnf = CNFBuilder()
    cnf.n_vars = enc.cnf.n_vars
    true_lit = cnf.new_var()
    cnf.add(true_lit)
    for u in directions(da):
        rows = [0] * db
        cols = [0] * dc
        for (a, b, c), value in tp.entries.items():
            if (u >> a) & 1 and value % 2:
                rows[b] ^= 1 << c
                cols[c] ^= 1 << b
        _, pivots = rref(rows, dc)
        rho = len(pivots)
        if rho == 0:
            continue
        if rho > rank:
            cnf.add(-true_lit)
            break
        active = [
            parity(cnf, [enc.A_vars[a][i] for a in range(da) if (u >> a) & 1], -true_lit)
            for i in range(rank)
        ]
        counts = thresholds(cnf, active, rho + 1, true_lit)
        cnf.add(counts[rho])
        higher = counts[rho + 1]
        for factors, checks in ((enc.B_vars, nullspace(cols, db)),
                                (enc.C_vars, nullspace(rows, dc))):
            for i, z in enumerate(active):
                for mask in checks:
                    p = parity(cnf, [factors[j][i] for j in range(len(factors))
                                     if (mask >> j) & 1], -true_lit)
                    cnf.add(higher, -z, -p)
    return cnf


def append_symbolic_clauses(enc, tensor):
    """Replay the same versioned encoding after adding the cube units."""
    extra = extra_clauses(enc, tensor)
    enc.cnf.n_vars = extra.n_vars
    enc.cnf.clauses.extend(extra.clauses)


def export_branch(target_id, branch, assume_minimal, cache_dir, base_cache):
    """Fail closed if the cached production base differs from reconstruction."""
    from export_target_base_cnf import _build_enc_for_branch, _extract_var_layout
    from overnight_frontier_orchestrator import load_or_build_target_context

    ctx = load_or_build_target_context(target_id, cache_dir)
    if ctx.q != 2:
        raise ValueError("Expected an F2 target")
    enc = _build_enc_for_branch(ctx, branch, assume_minimal)
    stem = f"{target_id}_b{branch:03d}_m{int(assume_minimal)}"
    meta = json.loads((base_cache / (stem + ".meta.json")).read_text())
    expected = "".join(" ".join(map(str, cl)) + " 0\n" for cl in enc.cnf.clauses)
    if (meta["target_id"] != target_id or meta["branch_id"] != branch
            or meta["assume_minimal"] != assume_minimal or meta["q"] != 2
            or meta["layout"] != _extract_var_layout(enc)
            or meta["n_vars"] != enc.cnf.n_vars
            or meta["n_base_clauses"] != len(enc.cnf.clauses)
            or (base_cache / (stem + ".body")).read_bytes() != expected.encode()):
        raise ValueError(f"Base CNF mismatch for {stem}")
    extra = extra_clauses(enc, ctx.Tc)
    return {"n_vars": extra.n_vars, "clauses": extra.clauses}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--target-id", required=True)
    parser.add_argument("--branch", type=int, required=True)
    parser.add_argument("--assume-minimal", type=int, choices=(0, 1), required=True)
    parser.add_argument("--cache-dir", type=Path, required=True)
    parser.add_argument("--base-cnf-cache", type=Path, required=True)
    args = parser.parse_args()
    result = export_branch(args.target_id, args.branch, bool(args.assume_minimal),
                           args.cache_dir, args.base_cnf_cache)
    json.dump(result, sys.stdout, separators=(",", ":"))


if __name__ == "__main__":
    main()
