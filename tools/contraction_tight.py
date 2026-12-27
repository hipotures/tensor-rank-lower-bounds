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
from itertools import combinations, combinations_with_replacement
from math import comb
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "code"))
from sat_tensor_rank import CNFBuilder
from structured_tensors import permute_tensor

ENCODING = "f2-contraction-tight-v1"
ENCODING_V2 = "f2-contraction-tight-v2"
AUTO_ENCODING = "f2-contraction-auto-v1"
MAX_ENUM_PROFILES = 20000
MAX_ENUM_CLAUSES = 100000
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


def min_weight_nullspace(rows, width):
    """Return a deterministic minimum-weight basis orthogonal to every row."""
    if width > 12:
        return nullspace(rows, width)
    _, pivots = rref(rows, width)
    target_dim = width - len(pivots)
    if target_dim == 0:
        return []
    basis = []
    span = {0}
    for mask in sorted(range(1, 1 << width), key=lambda m: (m.bit_count(), m)):
        if mask not in span and all((mask & row).bit_count() % 2 == 0 for row in rows):
            basis.append(mask)
            if len(basis) == target_dim:
                break
            span.update([mask ^ v for v in span])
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


def auto_extra_clauses(enc, tensor, branch, assume_minimal):
    """Deterministic geometry-based choice, with a strict enumeration budget.

    The base F2 encoder lex-orders the concatenated A/B columns, hence
    the A profiles are nondecreasing from lex_start onward. Column zero
    is separate if either factor is fixed. Include zero A vectors in
    nonminimal encodings. Unhandled or expensive cases use symbolic v1.
    This version's selection, limits and clause order are replay ABI.
    """
    if enc.q != 2:
        raise ValueError("Automatic contraction encoding requires F2")
    tp = permute_tensor(tensor, enc.perm)
    da, db, dc = tp.dims
    rank = enc.rank
    if tuple(enc.dims_abc) != (da, db, dc):
        raise ValueError("Tensor geometry and factor layout differ")
    if not (1 <= da <= 4 and 1 <= rank <= 32):
        return extra_clauses(enc, tensor)
    # Integer order is row 0 as most-significant bit, matching base lex order.
    alphabet = range(int(assume_minimal), 1 << da)
    fixed_a = branch.get("fixed_A0")
    separate = fixed_a is not None or branch.get("fixed_B0") is not None
    expected = (assume_minimal, int(separate), None if fixed_a is None else tuple(fixed_a))
    if type(assume_minimal) is not bool or getattr(enc, "f2_order", None) != expected:
        # Valid production v1 calls always agree. For custom encoders or
        # mismatched branch metadata, never infer an ordering from dimensions.
        return extra_clauses(enc, tensor)
    if fixed_a is not None:
        if len(fixed_a) != da:
            raise ValueError("Unexpected fixed A column width")
        first = [sum((int(v) & 1) << (da - 1 - i) for i, v in enumerate(fixed_a))]
    else:
        first = alphabet if separate else [None]
    tail = rank - int(separate)
    candidate_count = len(first) * comb(len(alphabet) + tail - 1, tail)
    if candidate_count > MAX_ENUM_PROFILES:
        return extra_clauses(enc, tensor)

    def coordinates(value):
        return sum(((value >> (da - 1 - i)) & 1) << i for i in range(da))

    spaces = []
    for u in directions(da):
        rows = [0] * db
        cols = [0] * dc
        for (a, b, c), v in tp.entries.items():
            if ((u >> a) & 1) and v % 2:
                rows[b] ^= 1 << c
                cols[c] ^= 1 << b
        rho = len(rref(rows, dc)[1])
        if rho:
            spaces.append((u, rho, nullspace(cols, db), nullspace(rows, dc)))

    cnf = CNFBuilder()
    cnf.n_vars = enc.cnf.n_vars
    one = cnf.new_var()
    cnf.add(one)
    selectors = []
    parity_cache = {}
    for leading in first:
        for rest in combinations_with_replacement(alphabet, tail):
            ordered = ((leading,) + rest) if separate else rest
            profile = tuple(coordinates(v) for v in ordered)
            active = [[i for i, v in enumerate(profile) if (u & v).bit_count() % 2]
                      for u, _, _, _ in spaces]
            if any(len(terms) < space[1] for terms, space in zip(active, spaces)):
                continue
            sel = cnf.new_var()
            selectors.append(sel)
            for a in range(da):
                for i, v in enumerate(profile):
                    lit = enc.A_vars[a][i]
                    cnf.add(-sel, lit if (v >> a) & 1 else -lit)
            for terms, (_, rho, bc, cc) in zip(active, spaces):
                if len(terms) != rho:
                    continue
                for axis, factors, checks in ((1, enc.B_vars, bc), (2, enc.C_vars, cc)):
                    for i in terms:
                        for mask in checks:
                            key = (axis, i, mask)
                            if key not in parity_cache:
                                parity_cache[key] = parity(cnf, [
                                    factors[j][i] for j in range(len(factors))
                                    if (mask >> j) & 1], -one)
                            cnf.add(-sel, -parity_cache[key])
            if len(cnf.clauses) + 1 > MAX_ENUM_CLAUSES:
                return extra_clauses(enc, tensor)
    # Every model must select an allowed profile. A contradictory unit
    # pair avoids the zero-step LRAT issue with an input empty clause.
    if selectors:
        cnf.add(*selectors)
    else:
        cnf.add(-one)
    return cnf


def append_auto_clauses(enc, tensor, branch, assume_minimal):
    extra = auto_extra_clauses(enc, tensor, branch, assume_minimal)
    enc.cnf.n_vars = extra.n_vars
    enc.cnf.clauses.extend(extra.clauses)


def append_symbolic_clauses(enc, tensor):
    """Replay the same versioned encoding after adding the cube units."""
    extra = extra_clauses(enc, tensor)
    enc.cnf.n_vars = extra.n_vars
    enc.cnf.clauses.extend(extra.clauses)


def extra_clauses_v2(enc, tensor):
    """Build v2 contraction clauses with Sylvester rank-(rho+1) dichotomy over F2.

    For each direction u with contraction rank rho:
      - At least rho terms must be active.
      - If count == rho, all active B lie in col(M_u) and all active C lie in row(M_u).
      - If count == rho + 1 (when rho + 1 <= rank and both nullspaces are non-empty),
        by Sylvester's rank inequality at least one of B in col(M_u) or C in row(M_u)
        must hold for all active terms, encoded with a single boolean dichotomy variable.
    Identical parity checks share Tseitin XOR variables via parity_cache.
    """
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
    parity_cache = {}

    def get_parity(axis, factors, col, mask):
        key = (axis, col, mask)
        lit = parity_cache.get(key)
        if lit is None:
            lit = parity(
                cnf,
                [factors[j][col] for j in range(len(factors)) if (mask >> j) & 1],
                -true_lit,
            )
            parity_cache[key] = lit
        return lit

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
        active = [get_parity(0, enc.A_vars, i, u) for i in range(rank)]
        limit = min(rank + 1, rho + 2)
        counts = thresholds(cnf, active, limit, true_lit)
        cnf.add(counts[rho])
        higher1 = counts[rho + 1] if rho + 1 <= limit else -true_lit
        higher2 = counts[rho + 2] if rho + 2 <= limit else -true_lit
        b_checks = min_weight_nullspace(cols, db)
        c_checks = min_weight_nullspace(rows, dc)
        b_terms = [
            (z, get_parity(1, enc.B_vars, i, mask))
            for i, z in enumerate(active)
            for mask in b_checks
        ]
        c_terms = [
            (z, get_parity(2, enc.C_vars, i, mask))
            for i, z in enumerate(active)
            for mask in c_checks
        ]
        for z, p in b_terms:
            cnf.add(higher1, -z, -p)
        for z, p in c_terms:
            cnf.add(higher1, -z, -p)
        if rho + 1 <= rank and b_checks and c_checks:
            dich = cnf.new_var()
            for z, p in b_terms:
                cnf.add(higher2, dich, -z, -p)
            for z, p in c_terms:
                cnf.add(higher2, -dich, -z, -p)
    return cnf


def append_symbolic_v2_clauses(enc, tensor):
    """Replay the versioned v2 encoding after adding the cube units."""
    extra = extra_clauses_v2(enc, tensor)
    enc.cnf.n_vars = extra.n_vars
    enc.cnf.clauses.extend(extra.clauses)


def export_branch(target_id, branch, assume_minimal, cache_dir, base_cache, encoding=ENCODING):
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
    if encoding == AUTO_ENCODING:
        extra = auto_extra_clauses(enc, ctx.Tc, ctx.branch_specs[branch], assume_minimal)
    elif encoding == ENCODING:
        extra = extra_clauses(enc, ctx.Tc)
    elif encoding == ENCODING_V2:
        extra = extra_clauses_v2(enc, ctx.Tc)
    else:
        raise ValueError(f"Unknown encoding {encoding}")
    return {"n_vars": extra.n_vars, "clauses": extra.clauses}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--encoding", choices=(ENCODING, ENCODING_V2, AUTO_ENCODING), default=ENCODING)
    parser.add_argument("--target-id", required=True)
    parser.add_argument("--branch", type=int, required=True)
    parser.add_argument("--assume-minimal", type=int, choices=(0, 1), required=True)
    parser.add_argument("--cache-dir", type=Path, required=True)
    parser.add_argument("--base-cnf-cache", type=Path, required=True)
    args = parser.parse_args()
    result = export_branch(args.target_id, args.branch, bool(args.assume_minimal),
                           args.cache_dir, args.base_cnf_cache, args.encoding)
    json.dump(result, sys.stdout, separators=(",", ":"))


if __name__ == "__main__":
    main()
