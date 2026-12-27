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
from sat_tensor_rank import CNFBuilder, F3_GATES, _decode_f3, _quine_mccluskey_clauses
from structured_tensors import permute_tensor

ENCODING = "f2-contraction-tight-v1"
ENCODING_V2 = "f2-contraction-tight-v2"
ENCODING_V3 = "f2-contraction-tight-v3"
ENCODING_F3_V1 = "f3-contraction-tight-v1"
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


def _add_rank_le1(cnf, active, checks_lits, le1_lit):
    """Encode: le1_lit -> rank(P_active) <= 1 over F2 (NO cancel XOR).

    P_active has rows (checks_lits[m][j])_{j=0..q-1} for active terms m
    (where active[m] is True). A matrix over F2 has rank <= 1 iff there
    exist a vector v in F2^q and outlier flags f_m in F2 such that for
    every active m and every j, checks_lits[m][j] == (f_m AND v_j).
    """
    q = len(checks_lits[0])
    v = [cnf.new_var() for _ in range(q)]
    f = [cnf.new_var() for _ in range(len(active))]
    for m, z_m in enumerate(active):
        row = checks_lits[m]
        f_m = f[m]
        for j in range(q):
            p = row[j]
            v_j = v[j]
            cnf.add(-le1_lit, -z_m, -p, f_m)
            cnf.add(-le1_lit, -z_m, -p, v_j)
            cnf.add(-le1_lit, -z_m, -f_m, -v_j, p)


def extra_clauses_v3(enc, tensor):
    """Build v3 contraction clauses over F2 with Sylvester k=rho+2 trichotomy
    and upgraded k=rho+1 rank-<=1 encoding (L2, no cancel XOR).

    For each direction u with contraction rank rho:
      - Let eB = rank(P_B), eC = rank(P_C) on active terms.
      - Sylvester's rank inequality gives eB + eC <= k - rho.
      - k < rho: UNSAT.
      - k == rho: eB == 0 and eC == 0.
      - k == rho + 1: (eB == 0 OR eC == 0), and eB <= 1, and eC <= 1.
      - k == rho + 2: (eB >= 1 AND eC >= 1) -> (eB <= 1 AND eC <= 1).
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
        limit = min(rank + 1, rho + 3)
        counts = thresholds(cnf, active, limit, true_lit)
        cnf.add(counts[rho])
        higher1 = counts[rho + 1] if rho + 1 <= limit else -true_lit
        higher2 = counts[rho + 2] if rho + 2 <= limit else -true_lit
        higher3 = counts[rho + 3] if rho + 3 <= limit else -true_lit
        b_checks = min_weight_nullspace(cols, db)
        c_checks = min_weight_nullspace(rows, dc)
        b_rows = [
            [get_parity(1, enc.B_vars, i, mask) for mask in b_checks]
            for i in range(rank)
        ] if b_checks else []
        c_rows = [
            [get_parity(2, enc.C_vars, i, mask) for mask in c_checks]
            for i in range(rank)
        ] if c_checks else []

        # Exact k = rho: all active B and C lie in col(M_u) and row(M_u).
        for i, z in enumerate(active):
            if b_rows:
                for p in b_rows[i]:
                    cnf.add(higher1, -z, -p)
            if c_rows:
                for p in c_rows[i]:
                    cnf.add(higher1, -z, -p)

        if rho + 1 <= rank:
            # 1-sided excess indicators eb_nz (eB >= 1), ec_nz (eC >= 1).
            eb_nz = None
            ec_nz = None
            if b_checks and c_checks:
                eb_nz = cnf.new_var()
                ec_nz = cnf.new_var()
                for i, z in enumerate(active):
                    for p in b_rows[i]:
                        cnf.add(-z, -p, eb_nz)
                    for p in c_rows[i]:
                        cnf.add(-z, -p, ec_nz)
                # k = rho + 1: eB == 0 OR eC == 0
                cnf.add(higher2, -eb_nz, -ec_nz)

            # Rank-<=1 indicators (L2, no cancel XOR) when q >= 2.
            eb_le1 = None
            ec_le1 = None
            if len(b_checks) >= 2:
                eb_le1 = cnf.new_var()
                _add_rank_le1(cnf, active, b_rows, eb_le1)
                cnf.add(higher2, eb_le1)
            if len(c_checks) >= 2:
                ec_le1 = cnf.new_var()
                _add_rank_le1(cnf, active, c_rows, ec_le1)
                cnf.add(higher2, ec_le1)

            # k = rho + 2: if both eB >= 1 and eC >= 1, then eB == 1 and eC == 1.
            # When the opposite nullspace is empty (q == 0), excess on this side
            # can be 2, so the higher3 guard only applies when both sides are non-empty.
            if rho + 2 <= rank and b_checks and c_checks:
                if eb_le1 is not None:
                    cnf.add(higher3, -eb_nz, -ec_nz, eb_le1)
                if ec_le1 is not None:
                    cnf.add(higher3, -eb_nz, -ec_nz, ec_le1)
    return cnf


def append_symbolic_v3_clauses(enc, tensor):
    """Replay the versioned v3 encoding after adding the cube units."""
    extra = extra_clauses_v3(enc, tensor)
    enc.cnf.n_vars = extra.n_vars
    enc.cnf.clauses.extend(extra.clauses)


# ---------------------------------------------------------------------------
# F3 contraction-tight v1 encoding
# ---------------------------------------------------------------------------

def _build_f3_extra_gates():
    tables = {}

    # sub2: (x_nz, x_neg, y_nz, y_neg, s_nz, s_neg) for s = (x - y) mod 3
    forb = []
    for m in range(64):
        vx = _decode_f3((m >> 0) & 1, (m >> 1) & 1)
        vy = _decode_f3((m >> 2) & 1, (m >> 3) & 1)
        vs = _decode_f3((m >> 4) & 1, (m >> 5) & 1)
        if vx is None or vy is None:
            continue
        if vs is None or (vx - vy) % 3 != vs:
            forb.append(m)
    tables["sub2"] = _quine_mccluskey_clauses(6, forb)

    # nz2_add: (x_nz, x_neg, y_nz, y_neg, z) for z <-> ((x + y) mod 3 != 0)
    forb = []
    for m in range(32):
        vx = _decode_f3((m >> 0) & 1, (m >> 1) & 1)
        vy = _decode_f3((m >> 2) & 1, (m >> 3) & 1)
        vz = (m >> 4) & 1
        if vx is None or vy is None:
            continue
        if vz != int((vx + vy) % 3 != 0):
            forb.append(m)
    tables["nz2_add"] = _quine_mccluskey_clauses(5, forb)

    # nz2_sub: (x_nz, x_neg, y_nz, y_neg, z) for z <-> ((x - y) mod 3 != 0)
    forb = []
    for m in range(32):
        vx = _decode_f3((m >> 0) & 1, (m >> 1) & 1)
        vy = _decode_f3((m >> 2) & 1, (m >> 3) & 1)
        vz = (m >> 4) & 1
        if vx is None or vy is None:
            continue
        if vz != int((vx - vy) % 3 != 0):
            forb.append(m)
    tables["nz2_sub"] = _quine_mccluskey_clauses(5, forb)

    return tables


F3_EXTRA_GATES = _build_f3_extra_gates()


def _f3_proj_normalize(vec):
    """Normalize a nonzero F3 vector so its first nonzero entry is 1."""
    for v in vec:
        if v % 3 != 0:
            if v % 3 == 1:
                return tuple(x % 3 for x in vec)
            return tuple((2 * x) % 3 for x in vec)
    raise ValueError("Cannot projectively normalize the zero vector")


def f3_directions(dimension):
    """Projective nonzero vectors in P(F3^d) with first nonzero entry = 1.

    Exhausts dimension <= 4 (40 directions for d = 4). For larger d, yields
    up to MAX_DIRECTIONS deterministic vectors of weight 1 then weight 2.
    """
    if dimension <= 4:
        for vec in _f3_all_projective(dimension):
            yield vec
        return
    count = 0
    for i in range(dimension):
        if count == MAX_DIRECTIONS:
            return
        v = [0] * dimension
        v[i] = 1
        yield tuple(v)
        count += 1
    for i, j in combinations(range(dimension), 2):
        for s in (1, 2):
            if count == MAX_DIRECTIONS:
                return
            v = [0] * dimension
            v[i] = 1
            v[j] = s
            yield tuple(v)
            count += 1


def _f3_all_projective(dimension):
    for first in range(dimension):
        prefix = (0,) * first + (1,)
        tail_len = dimension - first - 1
        if tail_len == 0:
            yield prefix
        else:
            for tail in _f3_product(tail_len):
                yield prefix + tail


def _f3_product(length):
    if length == 0:
        yield ()
        return
    for head in (0, 1, 2):
        for rest in _f3_product(length - 1):
            yield (head,) + rest


def f3_rref(rows, width):
    """Exact F3 reduced row echelon form and pivot coordinates."""
    mat = [[x % 3 for x in row] for row in rows]
    pivots = []
    for j in range(width):
        k = len(pivots)
        pivot = next((i for i in range(k, len(mat)) if mat[i][j] != 0), None)
        if pivot is None:
            continue
        mat[k], mat[pivot] = mat[pivot], mat[k]
        # In F3, every nonzero element is its own multiplicative inverse (1*1=1, 2*2=1).
        if mat[k][j] == 2:
            mat[k] = [(2 * x) % 3 for x in mat[k]]
        for i in range(len(mat)):
            if i != k and mat[i][j] != 0:
                factor = mat[i][j]
                mat[i] = [(mat[i][c] - factor * mat[k][c]) % 3 for c in range(width)]
        pivots.append(j)
    return mat[:len(pivots)], pivots


def f3_nullspace(rows, width):
    """Return a deterministic projective-normalized F3 nullspace basis."""
    reduced, pivots = f3_rref(rows, width)
    pivot_set = set(pivots)
    basis = []
    for j in range(width):
        if j in pivot_set:
            continue
        vec = [0] * width
        vec[j] = 1
        for row, p in zip(reduced, pivots):
            if row[j] != 0:
                vec[p] = (-row[j]) % 3
        basis.append(_f3_proj_normalize(vec))
    return basis


class F3LinearCache:
    """Shared balanced Tseitin cache for F3 linear combinations and nonzero checks.

    Keyed by (axis, col, proj_vec) where proj_vec is a nonzero tuple in F3^d
    with first nonzero entry equal to 1.
    """

    def __init__(self, cnf):
        self.cnf = cnf
        self.val_cache = {}
        self.nz_cache = {}

    def _split(self, proj_vec):
        terms = [(j, c) for j, c in enumerate(proj_vec) if c != 0]
        if not terms:
            raise ValueError("Zero vector passed to F3LinearCache")
        if len(terms) == 1:
            return terms, None
        mid = len(terms) // 2
        d = len(proj_vec)
        left = [0] * d
        for j, c in terms[:mid]:
            left[j] = c
        sign = terms[mid][1]
        right = [0] * d
        for j, c in terms[mid:]:
            right[j] = c if sign == 1 else (2 * c) % 3
        return tuple(left), (tuple(right), sign)

    def get_value(self, axis, factors, col, proj_vec):
        key = (axis, col, proj_vec)
        cached = self.val_cache.get(key)
        if cached is not None:
            return cached
        left, right_info = self._split(proj_vec)
        if right_info is None:
            res = factors[left[0][0]][col]
        else:
            right, sign = right_info
            x = self.get_value(axis, factors, col, left)
            y = self.get_value(axis, factors, col, right)
            s_nz = self.cnf.new_var()
            s_neg = self.cnf.new_var()
            gate = F3_GATES["add2"] if sign == 1 else F3_EXTRA_GATES["sub2"]
            self.cnf.add_table((x[0], x[1], y[0], y[1], s_nz, s_neg), gate)
            res = (s_nz, s_neg)
        self.val_cache[key] = res
        return res

    def get_nz(self, axis, factors, col, proj_vec):
        key = (axis, col, proj_vec)
        cached = self.nz_cache.get(key)
        if cached is not None:
            return cached
        left, right_info = self._split(proj_vec)
        if right_info is None:
            res = factors[left[0][0]][col][0]
        else:
            right, sign = right_info
            x = self.get_value(axis, factors, col, left)
            y = self.get_value(axis, factors, col, right)
            z = self.cnf.new_var()
            gate = F3_EXTRA_GATES["nz2_add"] if sign == 1 else F3_EXTRA_GATES["nz2_sub"]
            self.cnf.add_table((x[0], x[1], y[0], y[1], z), gate)
            res = z
        self.nz_cache[key] = res
        return res


def extra_clauses_f3_v1(enc, tensor):
    """Build v1 contraction-tight clauses over F3.

    For each projective direction u in P(F3^dA), computes M_u = sum_a u_a T_a (mod 3),
    its exact F3 rank rho, and projective-normalized left/right nullspaces nsB, nsC:
      - At least rho active terms (<u, A[:,m]> != 0 mod 3).
      - Exact k = rho: all active B lie in col(M_u) and all active C lie in row(M_u).
      - k = rho + 1 Sylvester dichotomy: when q_B > 0 and q_C > 0, eB == 0 OR eC == 0.
      - Codim-1 projective-line upgrade at k = rho + 1:
        when q_B == 0 and q_C == 2 (or symmetrically q_C == 0 and q_B == 2),
        all active residual projections lie on one of the 4 projective lines of F3^2.
    """
    if enc.q != 3:
        raise ValueError("F3 contraction encoding requires F3")
    tp = permute_tensor(tensor, enc.perm)
    da, db, dc = tp.dims
    rank = enc.rank
    if tuple(enc.dims_abc) != (da, db, dc):
        raise ValueError("Tensor geometry and factor layout differ")
    cnf = CNFBuilder()
    cnf.n_vars = enc.cnf.n_vars
    true_lit = cnf.new_var()
    cnf.add(true_lit)
    cache = F3LinearCache(cnf)

    for u in f3_directions(da):
        rows = [[0] * dc for _ in range(db)]
        cols = [[0] * db for _ in range(dc)]
        for (a, b, c), value in tp.entries.items():
            ua = u[a]
            if ua != 0:
                contrib = (ua * value) % 3
                if contrib != 0:
                    rows[b][c] = (rows[b][c] + contrib) % 3
                    cols[c][b] = (cols[c][b] + contrib) % 3
        _, pivots = f3_rref(rows, dc)
        rho = len(pivots)
        if rho == 0:
            continue
        if rho > rank:
            cnf.add(-true_lit)
            break
        active = [cache.get_nz(0, enc.A_vars, i, u) for i in range(rank)]
        limit = min(rank + 1, rho + 2)
        counts = thresholds(cnf, active, limit, true_lit)
        cnf.add(counts[rho])
        higher1 = counts[rho + 1] if rho + 1 <= limit else -true_lit
        higher2 = counts[rho + 2] if rho + 2 <= limit else -true_lit
        ns_b = f3_nullspace(cols, db)
        ns_c = f3_nullspace(rows, dc)
        q_b = len(ns_b)
        q_c = len(ns_c)

        b_terms = [
            (z, cache.get_nz(1, enc.B_vars, i, vec))
            for i, z in enumerate(active)
            for vec in ns_b
        ]
        c_terms = [
            (z, cache.get_nz(2, enc.C_vars, i, vec))
            for i, z in enumerate(active)
            for vec in ns_c
        ]
        for z, p in b_terms:
            cnf.add(higher1, -z, -p)
        for z, p in c_terms:
            cnf.add(higher1, -z, -p)

        if rho + 1 <= rank:
            if q_b > 0 and q_c > 0:
                eb_nz = cnf.new_var()
                ec_nz = cnf.new_var()
                for z, p in b_terms:
                    cnf.add(-z, -p, eb_nz)
                for z, p in c_terms:
                    cnf.add(-z, -p, ec_nz)
                cnf.add(higher2, -eb_nz, -ec_nz)
            elif q_b == 0 and q_c == 2:
                w0, w1 = ns_c
                lines = [
                    w0,
                    w1,
                    _f3_proj_normalize([(x + y) % 3 for x, y in zip(w0, w1)]),
                    _f3_proj_normalize([(x - y) % 3 for x, y in zip(w0, w1)]),
                ]
                line_ok = [cnf.new_var() for _ in range(4)]
                for j, vec in enumerate(lines):
                    ok = line_ok[j]
                    for i, z in enumerate(active):
                        p = cache.get_nz(2, enc.C_vars, i, vec)
                        cnf.add(-ok, -z, -p)
                cnf.add(higher2, *line_ok)
            elif q_c == 0 and q_b == 2:
                w0, w1 = ns_b
                lines = [
                    w0,
                    w1,
                    _f3_proj_normalize([(x + y) % 3 for x, y in zip(w0, w1)]),
                    _f3_proj_normalize([(x - y) % 3 for x, y in zip(w0, w1)]),
                ]
                line_ok = [cnf.new_var() for _ in range(4)]
                for j, vec in enumerate(lines):
                    ok = line_ok[j]
                    for i, z in enumerate(active):
                        p = cache.get_nz(1, enc.B_vars, i, vec)
                        cnf.add(-ok, -z, -p)
                cnf.add(higher2, *line_ok)
    return cnf


def append_f3_v1_clauses(enc, tensor):
    """Replay the versioned F3 v1 encoding after adding the cube units."""
    extra = extra_clauses_f3_v1(enc, tensor)
    enc.cnf.n_vars = extra.n_vars
    enc.cnf.clauses.extend(extra.clauses)


def export_branch(target_id, branch, assume_minimal, cache_dir, base_cache, encoding=ENCODING):
    """Fail closed if the cached production base differs from reconstruction."""
    from export_target_base_cnf import _build_enc_for_branch, _extract_var_layout
    from overnight_frontier_orchestrator import load_or_build_target_context

    expected_q = 3 if encoding == ENCODING_F3_V1 else 2
    ctx = load_or_build_target_context(target_id, cache_dir)
    if ctx.q != expected_q:
        raise ValueError(f"Expected an F{expected_q} target for {encoding}")
    enc = _build_enc_for_branch(ctx, branch, assume_minimal)
    stem = f"{target_id}_b{branch:03d}_m{int(assume_minimal)}"
    meta = json.loads((base_cache / (stem + ".meta.json")).read_text())
    expected = "".join(" ".join(map(str, cl)) + " 0\n" for cl in enc.cnf.clauses)
    if (meta["target_id"] != target_id or meta["branch_id"] != branch
            or meta["assume_minimal"] != assume_minimal or meta["q"] != expected_q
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
    elif encoding == ENCODING_V3:
        extra = extra_clauses_v3(enc, ctx.Tc)
    elif encoding == ENCODING_F3_V1:
        extra = extra_clauses_f3_v1(enc, ctx.Tc)
    else:
        raise ValueError(f"Unknown encoding {encoding}")
    return {"n_vars": extra.n_vars, "clauses": extra.clauses}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--encoding",
        choices=(ENCODING, ENCODING_V2, ENCODING_V3, ENCODING_F3_V1, AUTO_ENCODING),
        default=ENCODING,
    )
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
