"""
Sound SAT / LRAT Tensor-Rank Lower-Bound Engine over F_2 and F_3.

Features:
- Exact F_2 CNF encoding with optimal mode ordering, balanced 3/4-ary XOR trees,
  and sound Sinz/Knuth lex-leader symmetry breaking.
- Exact F_3 CNF encoding using 2-bit (nz, neg) representation, exact minimal-CNF
  ternary addition trees (truth-table verified at startup), projective normalization
  killing 4^r scaling symmetry, and lex-leader symmetry breaking.
- Verified finite automorphism subgroup G <= Aut(T) for sound orbit-splitting
  Cube-and-Conquer across CPU cores.
- Zero-trust SAT witness decoding & exact reconstruction verification on the
  original tensor, plus mandatory independent lrat-check on every UNSAT proof.
"""

from __future__ import annotations

import gzip
import hashlib
import itertools
import os
import re
import subprocess
import time
from concurrent.futures import ProcessPoolExecutor, as_completed
from dataclasses import dataclass
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Tuple

from structured_tensors import (
    MUL_OPS,
    T_OPS,
    IntTensor,
    concise_reduction,
    gf_rref_basis,
    permute_tensor,
    struct_dim,
    _entry_policy,
)

REPO_ROOT = Path(__file__).resolve().parents[1]
CADICAL_BIN = REPO_ROOT / "work/bin/cadical"
LRAT_CHECK_BIN = REPO_ROOT / "work/bin/lrat-check"
KISSAT_BIN = REPO_ROOT / "work/bin/kissat"
MARCH_CU_BIN = REPO_ROOT / "work/bin/march_cu"


# ---------------------------------------------------------------------------
# Truth-table minimal CNF generator (for exact F_3 arithmetic gates)
# ---------------------------------------------------------------------------

def _quine_mccluskey_clauses(n_vars: int, forbidden_assignments: List[int]) -> List[Tuple[int, ...]]:
    """
    Given n_vars <= 6 and bitmasks of forbidden assignments (bit i = value of var i),
    compute a short exact CNF (prime-implicate cover) forbidding exactly those assignments.
    Returns list of clauses as tuples of signed 1-based local variable indices in {+-1..+-n_vars}.
    """
    # Represent implicants as (val_mask, dont_care_mask)
    current = set((m, 0) for m in forbidden_assignments)
    primes = set()
    while current:
        used = set()
        nxt = set()
        by_dc: Dict[int, List[int]] = {}
        for v, dc in current:
            by_dc.setdefault(dc, []).append(v)
        for dc, vals in by_dc.items():
            val_set = set(vals)
            for v in vals:
                for bit in range(n_vars):
                    if dc & (1 << bit):
                        continue
                    v2 = v ^ (1 << bit)
                    if v2 in val_set:
                        used.add((v, dc))
                        used.add((v2, dc))
                        nxt.add((v & ~(1 << bit), dc | (1 << bit)))
        for item in current:
            if item not in used:
                primes.add(item)
        current = nxt

    # Greedy set cover of forbidden_assignments by prime implicants
    uncovered = set(forbidden_assignments)
    prime_list = []
    for v, dc in sorted(primes, key=lambda x: (-bin(x[1]).count("1"), x[0], x[1])):
        cov = set()
        for m in uncovered:
            if (m & ~dc) == (v & ~dc):
                cov.add(m)
        if cov:
            prime_list.append((v, dc, cov))

    chosen = []
    while uncovered:
        best = max(prime_list, key=lambda x: len(x[2] & uncovered))
        chosen.append((best[0], best[1]))
        uncovered -= best[2]

    # Convert each implicant (v, dc) forbidding assignment v on ~dc bits into a clause
    clauses: List[Tuple[int, ...]] = []
    for v, dc in chosen:
        cl = []
        for i in range(n_vars):
            if dc & (1 << i):
                continue
            # If bit i must be 1 in forbidden assignment, clause gets -(i+1); else +(i+1)
            cl.append(-(i + 1) if (v & (1 << i)) else (i + 1))
        clauses.append(tuple(cl))

    # Zero-trust verification across all 2^n_vars assignments
    forb_set = set(forbidden_assignments)
    for m in range(1 << n_vars):
        sat = True
        for cl in clauses:
            cl_sat = False
            for lit in cl:
                idx = abs(lit) - 1
                bit = (m >> idx) & 1
                if (lit > 0 and bit == 1) or (lit < 0 and bit == 0):
                    cl_sat = True
                    break
            if not cl_sat:
                sat = False
                break
        assert sat == (m not in forb_set), f"QM verification failed at mask {m}"
    return clauses


def _decode_f3(nz: int, neg: int) -> Optional[int]:
    if nz == 0 and neg == 0:
        return 0
    if nz == 1 and neg == 0:
        return 1
    if nz == 1 and neg == 1:
        return 2  # -1 mod 3
    return None  # forbidden (0, 1)


def _build_f3_gate_tables() -> Dict[str, List[Tuple[int, ...]]]:
    tables: Dict[str, List[Tuple[int, ...]]] = {}

    # 1. Binary add: s = (x + y) mod 3 on 6 bits: (x_nz, x_neg, y_nz, y_neg, s_nz, s_neg)
    # Note: we assume inputs x, y already satisfy (nz v -neg), and we ALSO forbid s=(0,1)
    # so s is guaranteed valid whenever x, y are valid.
    forb = []
    for m in range(64):
        vx = _decode_f3((m >> 0) & 1, (m >> 1) & 1)
        vy = _decode_f3((m >> 2) & 1, (m >> 3) & 1)
        vs = _decode_f3((m >> 4) & 1, (m >> 5) & 1)
        if vx is None or vy is None:
            continue  # input forbidden states handled by variable invariants
        if vs is None or (vx + vy) % 3 != vs:
            forb.append(m)
    tables["add2"] = _quine_mccluskey_clauses(6, forb)

    # 2. Final equality x + y == target (mod 3) on 4 bits
    for target in (0, 1, 2):
        forb = []
        for m in range(16):
            vx = _decode_f3((m >> 0) & 1, (m >> 1) & 1)
            vy = _decode_f3((m >> 2) & 1, (m >> 3) & 1)
            if vx is None or vy is None:
                continue
            if (vx + vy) % 3 != target:
                forb.append(m)
        tables[f"eq2_{target}"] = _quine_mccluskey_clauses(4, forb)

    # 3. Final equality x + y + z == target (mod 3) on 6 bits
    for target in (0, 1, 2):
        forb = []
        for m in range(64):
            vx = _decode_f3((m >> 0) & 1, (m >> 1) & 1)
            vy = _decode_f3((m >> 2) & 1, (m >> 3) & 1)
            vz = _decode_f3((m >> 4) & 1, (m >> 5) & 1)
            if vx is None or vy is None or vz is None:
                continue
            if (vx + vy + vz) % 3 != target:
                forb.append(m)
        tables[f"eq3_{target}"] = _quine_mccluskey_clauses(6, forb)

    return tables


F3_GATES = _build_f3_gate_tables()


# ---------------------------------------------------------------------------
# CNF Builder Helper
# ---------------------------------------------------------------------------

class CNFBuilder:
    def __init__(self) -> None:
        self.n_vars: int = 0
        self.clauses: List[Tuple[int, ...]] = []

    def new_var(self) -> int:
        self.n_vars += 1
        return self.n_vars

    def add(self, *lits: int) -> None:
        self.clauses.append(tuple(lits))

    def add_and(self, y: int, x1: int, x2: int) -> None:
        self.clauses.append((-y, x1))
        self.clauses.append((-y, x2))
        self.clauses.append((y, -x1, -x2))

    def add_xor_const(self, lits: Sequence[int], target: int) -> None:
        """Encode XOR(lits) == target (0 or 1) using compact 3/4-ary balanced XOR tree."""
        cur = list(lits)
        target &= 1
        while len(cur) > 4:
            nxt = []
            i = 0
            while i + 3 <= len(cur):
                a, b, c = cur[i], cur[i + 1], cur[i + 2]
                y = self.new_var()
                # y == a ^ b ^ c  <=>  a ^ b ^ c ^ y == 0
                self._add_small_xor((a, b, c, y), 0)
                nxt.append(y)
                i += 3
            while i < len(cur):
                nxt.append(cur[i])
                i += 1
            cur = nxt
        self._add_small_xor(cur, target)

    def _add_small_xor(self, lits: Sequence[int], target: int) -> None:
        k = len(lits)
        if k == 0:
            if target == 1:
                self.clauses.append(())
            return
        for mask in range(1 << k):
            if (bin(mask).count("1") & 1) != target:
                cl = tuple((-lits[i] if (mask & (1 << i)) else lits[i]) for i in range(k))
                self.clauses.append(cl)

    def add_lex(self, xs: Sequence[int], ys: Sequence[int], strict: bool) -> None:
        """
        Encode xs < ys (if strict) or xs <= ys (if not strict), MSB = index 0.
        Uses compact Sinz/Knuth equality-chain encoding.
        """
        k = len(xs)
        assert len(ys) == k and k >= 1
        if k == 1:
            if strict:
                self.add(-xs[0])
                self.add(ys[0])
            else:
                self.add(-xs[0], ys[0])
            return

        # i = 0 (eq_0 = True)
        self.add(-xs[0], ys[0])
        prev_eq = self.new_var()
        self.add(-xs[0], -ys[0], prev_eq)
        self.add(xs[0], ys[0], prev_eq)

        for i in range(1, k - 1):
            self.add(-prev_eq, -xs[i], ys[i])
            nxt_eq = self.new_var()
            self.add(-prev_eq, -xs[i], -ys[i], nxt_eq)
            self.add(-prev_eq, xs[i], ys[i], nxt_eq)
            prev_eq = nxt_eq

        # Last bit i = k - 1
        if strict:
            self.add(-prev_eq, -xs[k - 1])
            self.add(-prev_eq, ys[k - 1])
        else:
            self.add(-prev_eq, -xs[k - 1], ys[k - 1])

    def add_table(self, vars_list: Sequence[int], table: List[Tuple[int, ...]]) -> None:
        for cl in table:
            self.clauses.append(
                tuple((vars_list[lit - 1] if lit > 0 else -vars_list[-lit - 1]) for lit in cl)
            )

    def write_dimacs(self, path: Path) -> None:
        with open(path, "w") as f:
            f.write(f"p cnf {self.n_vars} {len(self.clauses)}\n")
            lines = [" ".join(map(str, cl)) + " 0\n" for cl in self.clauses]
            f.writelines(lines)


# ---------------------------------------------------------------------------
# F_2 and F_3 Tensor-Rank CNF Encoders
# ---------------------------------------------------------------------------

@dataclass
class EncodedInstance:
    q: int
    rank: int
    perm: Tuple[int, int, int]  # mode permutation from Tc to (A, B, C)
    dims_abc: Tuple[int, int, int]
    cnf: CNFBuilder
    # Variable maps for decoding SAT model
    # F_2: A_vars[a][m], B_vars[b][m], C_vars[c][m] -> var id
    # F_3: A_vars[a][m] = (nz_var, neg_var), etc.
    A_vars: List[List[object]]
    B_vars: List[List[object]]
    C_vars: List[List[object]]
    # Provenance for optional profile enumeration. Unknown layouts cannot
    # safely assume a lex order or exclude a zero A column.
    f2_order: Optional[Tuple[bool, int, Optional[Tuple[int, ...]]]] = None


def _canonical_mode_perm(dims: Tuple[int, int, int]) -> Tuple[int, int, int]:
    """Sort modes ascending by dimension so dA <= dB <= dC (minimizes auxiliary product vars)."""
    order = sorted(range(3), key=lambda i: (dims[i], i))
    return (order[0], order[1], order[2])


def encode_f2_rank(
    Tc: IntTensor,
    rank: int,
    assume_minimal: bool = True,
    fixed_A0: Optional[Sequence[int]] = None,
    fixed_B0: Optional[Sequence[int]] = None,
    forbidden_A_vecs: Optional[Sequence[Sequence[int]]] = None,
    forbidden_B_vecs: Optional[Sequence[Sequence[int]]] = None,
    lex_start_col: int = 0,
    mode_perm: Optional[Tuple[int, int, int]] = None,
) -> EncodedInstance:
    """
    Build exact F_2 rank-r SAT CNF for concise tensor Tc.

    Soundness rules:
    - If fixed_A0 is given, A[:, 0] is fixed to fixed_A0, forbidden_A_vecs are forbidden
      in A[:, 1..rank-1], and lex ordering is applied ONLY to columns lex_start_col..rank-1
      (must be >= 1 whenever fixed_A0 is set!).
    - If assume_minimal=True (sound whenever R_{F_2}(Tc) >= rank), every factor column is
      nonzero and strict lex ordering is enforced on (A[:, m], B[:, m]).
    - If assume_minimal=False, zero terms are permitted and non-strict lex ordering is used
      (100% sound for ANY rank r).
    """
    perm = mode_perm if mode_perm is not None else _canonical_mode_perm(Tc.dims)
    Tp = permute_tensor(Tc, perm)
    dA, dB, dC = Tp.dims
    cnf = CNFBuilder()

    A = [[cnf.new_var() for _ in range(rank)] for _ in range(dA)]
    B = [[cnf.new_var() for _ in range(rank)] for _ in range(dB)]
    C = [[cnf.new_var() for _ in range(rank)] for _ in range(dC)]

    # Auxiliary products P[a][b][m] = A[a][m] & B[b][m]
    P = [[[cnf.new_var() for _ in range(rank)] for _ in range(dB)] for _ in range(dA)]
    for a in range(dA):
        for b in range(dB):
            for m in range(rank):
                cnf.add_and(P[a][b][m], A[a][m], B[b][m])

    # Z[a][b][c][m] = P[a][b][m] & C[c][m] and parity constraints
    for a in range(dA):
        for b in range(dB):
            for c in range(dC):
                target = Tp.entries.get((a, b, c), 0) & 1
                zs = []
                for m in range(rank):
                    z = cnf.new_var()
                    cnf.add_and(z, P[a][b][m], C[c][m])
                    zs.append(z)
                cnf.add_xor_const(zs, target)

    # Non-zero columns (sound when R >= rank)
    if assume_minimal:
        for m in range(rank):
            cnf.add(*[A[a][m] for a in range(dA)])
            cnf.add(*[B[b][m] for b in range(dB)])
            cnf.add(*[C[c][m] for c in range(dC)])

    # Orbit-branch constraints
    if fixed_A0 is not None:
        assert len(fixed_A0) == dA
        assert lex_start_col >= 1, "When fixing A[:,0], lex ordering must start at col >= 1 for soundness!"
        for a, val in enumerate(fixed_A0):
            cnf.add(A[a][0] if (val & 1) else -A[a][0])
    if fixed_B0 is not None:
        assert len(fixed_B0) == dB
        assert lex_start_col >= 1
        for b, val in enumerate(fixed_B0):
            cnf.add(B[b][0] if (val & 1) else -B[b][0])
    if forbidden_A_vecs:
        for vec in forbidden_A_vecs:
            assert len(vec) == dA
            for m in range(1, rank):
                # Forbid A[:, m] == vec
                cnf.add(*[(-A[a][m] if (vec[a] & 1) else A[a][m]) for a in range(dA)])
    if forbidden_B_vecs:
        for vec in forbidden_B_vecs:
            assert len(vec) == dB
            for m in range(rank):
                # Forbid B[:, m] == vec across ALL columns (sound under verified A<->B swap)
                cnf.add(*[(-B[b][m] if (vec[b] & 1) else B[b][m]) for b in range(dB)])

    # Sound lexicographical ordering on columns lex_start_col .. rank-1
    for m in range(lex_start_col, rank - 1):
        xs = [A[a][m] for a in range(dA)] + [B[b][m] for b in range(dB)]
        ys = [A[a][m + 1] for a in range(dA)] + [B[b][m + 1] for b in range(dB)]
        cnf.add_lex(xs, ys, strict=assume_minimal)

    return EncodedInstance(
        q=2, rank=rank, perm=perm, dims_abc=(dA, dB, dC), cnf=cnf, A_vars=A, B_vars=B, C_vars=C,
        f2_order=(assume_minimal, lex_start_col, None if fixed_A0 is None else tuple(fixed_A0)),
    )


def encode_f3_rank(
    Tc: IntTensor,
    rank: int,
    assume_minimal: bool = True,
    fixed_A0: Optional[Sequence[int]] = None,
    fixed_B0: Optional[Sequence[int]] = None,
    forbidden_A_vecs: Optional[Sequence[Sequence[int]]] = None,
    forbidden_B_vecs: Optional[Sequence[Sequence[int]]] = None,
    lex_start_col: int = 0,
    mode_perm: Optional[Tuple[int, int, int]] = None,
) -> EncodedInstance:
    """
    Build exact F_3 rank-r SAT CNF for concise tensor Tc.
    Each ternary entry x in {0, 1, 2 (= -1 mod 3)} is encoded as (nz, neg) with (nz v -neg).
    Projective normalization enforces first nonzero entry of A[:,m] and B[:,m] is +1 (kills 4^r).
    """
    perm = mode_perm if mode_perm is not None else _canonical_mode_perm(Tc.dims)
    Tp = permute_tensor(Tc, perm)
    dA, dB, dC = Tp.dims
    cnf = CNFBuilder()

    def new_f3_var() -> Tuple[int, int]:
        nz = cnf.new_var()
        neg = cnf.new_var()
        cnf.add(nz, -neg)  # forbid (0, 1)
        return (nz, neg)

    def add_f3_mul(x: Tuple[int, int], y: Tuple[int, int]) -> Tuple[int, int]:
        x_nz, x_neg = x
        y_nz, y_neg = y
        p_nz = cnf.new_var()
        p_neg = cnf.new_var()
        cnf.add_and(p_nz, x_nz, y_nz)
        cnf.add(-p_neg, p_nz)
        cnf.add(-p_nz, -x_neg, -y_neg, -p_neg)
        cnf.add(-p_nz, x_neg, y_neg, -p_neg)
        cnf.add(-p_nz, -x_neg, y_neg, p_neg)
        cnf.add(-p_nz, x_neg, -y_neg, p_neg)
        return (p_nz, p_neg)

    def add_f3_sum_const(terms: List[Tuple[int, int]], target: int) -> None:
        target %= 3
        cur = list(terms)
        while len(cur) > 3:
            nxt = []
            i = 0
            while i + 2 <= len(cur):
                x = cur[i]
                y = cur[i + 1]
                s_nz = cnf.new_var()
                s_neg = cnf.new_var()
                # add2 table forbids s=(0,1) too
                cnf.add_table((x[0], x[1], y[0], y[1], s_nz, s_neg), F3_GATES["add2"])
                nxt.append((s_nz, s_neg))
                i += 2
            if i < len(cur):
                nxt.append(cur[i])
            cur = nxt
        if len(cur) == 1:
            nz, neg = cur[0]
            if target == 0:
                cnf.add(-nz)
                cnf.add(-neg)
            elif target == 1:
                cnf.add(nz)
                cnf.add(-neg)
            else:
                cnf.add(nz)
                cnf.add(neg)
        elif len(cur) == 2:
            x, y = cur
            cnf.add_table((x[0], x[1], y[0], y[1]), F3_GATES[f"eq2_{target}"])
        elif len(cur) == 3:
            x, y, z = cur
            cnf.add_table((x[0], x[1], y[0], y[1], z[0], z[1]), F3_GATES[f"eq3_{target}"])

    def add_proj_norm(vec: List[Tuple[int, int]]) -> None:
        """Enforce first nonzero entry of vec is +1 (neg=0). 100% sound even if vec==0."""
        d = len(vec)
        if d == 0:
            return
        # i = 0: first entry cannot be -1
        cnf.add(-vec[0][1])
        if d == 1:
            return
        # z_1 = (vec[0] == 0) = -vec[0][0]
        prev_z = -vec[0][0]
        for i in range(1, d):
            cnf.add(-prev_z, -vec[i][1])
            if i < d - 1:
                nxt_z = cnf.new_var()
                # prev_z /\ -vec[i][0] -> nxt_z
                cnf.add(-prev_z, vec[i][0], nxt_z)
                prev_z = nxt_z

    A = [[new_f3_var() for _ in range(rank)] for _ in range(dA)]
    B = [[new_f3_var() for _ in range(rank)] for _ in range(dB)]
    C = [[new_f3_var() for _ in range(rank)] for _ in range(dC)]

    # Projective normalization on A and B (kills 4^r scaling symmetry)
    for m in range(rank):
        add_proj_norm([A[a][m] for a in range(dA)])
        add_proj_norm([B[b][m] for b in range(dB)])

    # Auxiliary products P[a][b][m] = A[a][m] * B[b][m]
    P = [[[add_f3_mul(A[a][m], B[b][m]) for m in range(rank)] for b in range(dB)] for a in range(dA)]

    # Z[a][b][c][m] = P[a][b][m] * C[c][m] and mod-3 sum constraints
    for a in range(dA):
        for b in range(dB):
            for c in range(dC):
                target = Tp.entries.get((a, b, c), 0) % 3
                zs = [add_f3_mul(P[a][b][m], C[c][m]) for m in range(rank)]
                add_f3_sum_const(zs, target)

    if assume_minimal:
        for m in range(rank):
            cnf.add(*[A[a][m][0] for a in range(dA)])
            cnf.add(*[B[b][m][0] for b in range(dB)])
            cnf.add(*[C[c][m][0] for c in range(dC)])

    def fix_f3_vec(col_vars: List[Tuple[int, int]], vec: Sequence[int]) -> None:
        for (nz, neg), val in zip(col_vars, vec):
            vm = val % 3
            if vm == 0:
                cnf.add(-nz)
                cnf.add(-neg)
            elif vm == 1:
                cnf.add(nz)
                cnf.add(-neg)
            else:
                cnf.add(nz)
                cnf.add(neg)

    def forbid_f3_vec(col_vars: List[Tuple[int, int]], vec: Sequence[int]) -> None:
        cl = []
        for (nz, neg), val in zip(col_vars, vec):
            vm = val % 3
            if vm == 0:
                cl.append(nz)  # if nz=1 then != 0
            elif vm == 1:
                cl.append(-nz)
                cl.append(neg)
            else:
                cl.append(-nz)
                cl.append(-neg)
        cnf.add(*cl)

    if fixed_A0 is not None:
        assert len(fixed_A0) == dA
        assert lex_start_col >= 1
        fix_f3_vec([A[a][0] for a in range(dA)], fixed_A0)
    if fixed_B0 is not None:
        assert len(fixed_B0) == dB
        assert lex_start_col >= 1
        fix_f3_vec([B[b][0] for b in range(dB)], fixed_B0)
    if forbidden_A_vecs:
        for vec in forbidden_A_vecs:
            assert len(vec) == dA
            for m in range(1, rank):
                forbid_f3_vec([A[a][m] for a in range(dA)], vec)
    if forbidden_B_vecs:
        for vec in forbidden_B_vecs:
            assert len(vec) == dB
            for m in range(rank):
                forbid_f3_vec([B[b][m] for b in range(dB)], vec)

    # Lex ordering on (A[:, m], B[:, m]) bit-encodings for m in lex_start_col .. rank-1
    for m in range(lex_start_col, rank - 1):
        xs = []
        ys = []
        for a in range(dA):
            xs.extend(A[a][m])
            ys.extend(A[a][m + 1])
        for b in range(dB):
            xs.extend(B[b][m])
            ys.extend(B[b][m + 1])
        cnf.add_lex(xs, ys, strict=assume_minimal)

    return EncodedInstance(
        q=3, rank=rank, perm=perm, dims_abc=(dA, dB, dC), cnf=cnf, A_vars=A, B_vars=B, C_vars=C
    )


# ---------------------------------------------------------------------------
# SAT Witness Decoding & Zero-Trust Reconstruction Verification
# ---------------------------------------------------------------------------

def decode_factors(
    enc: EncodedInstance,
    model: Dict[int, bool],
) -> Tuple[List[List[int]], List[List[int]], List[List[int]]]:
    """Decode (U, V, W) in the mode order of Tc (un-permuting enc.perm)."""
    dA, dB, dC = enc.dims_abc
    r = enc.rank

    def read_mat(vmat, d):
        M = [[0] * r for _ in range(d)]
        for i in range(d):
            for m in range(r):
                if enc.q == 2:
                    M[i][m] = 1 if model.get(vmat[i][m], False) else 0
                else:
                    nz_v, neg_v = vmat[i][m]
                    nz = 1 if model.get(nz_v, False) else 0
                    neg = 1 if model.get(neg_v, False) else 0
                    val = _decode_f3(nz, neg)
                    assert val is not None, f"Invalid F_3 state (0,1) in SAT model!"
                    M[i][m] = val
        return M

    MA = read_mat(enc.A_vars, dA)
    MB = read_mat(enc.B_vars, dB)
    MC = read_mat(enc.C_vars, dC)

    # Invert perm: mode enc.perm[k] received matrix k
    mats = [None, None, None]
    for k, orig_mode in enumerate(enc.perm):
        mats[orig_mode] = (MA, MB, MC)[k]
    return mats[0], mats[1], mats[2]


def lift_factors(
    factors_c: Tuple[List[List[int]], List[List[int]], List[List[int]]],
    lifts: Tuple[List[List[int]], List[List[int]], List[List[int]]],
    q: int,
) -> Tuple[List[List[int]], List[List[int]], List[List[int]]]:
    """Lift concise factors (Uc, Vc, Wc) via (L0, L1, L2) to original tensor factors (U, V, W)."""
    out = []
    for M, L in zip(factors_c, lifts):
        d_orig = len(L)
        r_c = len(M)
        rank = len(M[0]) if r_c > 0 else 0
        res = [[0] * rank for _ in range(d_orig)]
        for i in range(d_orig):
            for m in range(rank):
                s = 0
                for j in range(r_c):
                    s += L[i][j] * M[j][m]
                res[i][m] = s % q
        out.append(res)
    return out[0], out[1], out[2]


def verify_decomposition(
    T: IntTensor,
    factors: Tuple[List[List[int]], List[List[int]], List[List[int]]],
    q: int,
) -> bool:
    """Zero-trust check: reconstruct sum_m U[a,m]*V[b,m]*W[c,m] mod q == T[a,b,c] mod q everywhere."""
    U, V, W = factors
    d0, d1, d2 = T.dims
    rank = len(U[0]) if d0 > 0 else 0
    assert len(U) == d0 and len(V) == d1 and len(W) == d2
    Tm = T.mod(q)
    for a in range(d0):
        for b in range(d1):
            for c in range(d2):
                s = 0
                for m in range(rank):
                    s += U[a][m] * V[b][m] * W[c][m]
                if (s % q) != Tm.entries.get((a, b, c), 0):
                    return False
    return True


# ---------------------------------------------------------------------------
# CaDiCaL + lrat-check Runner
# ---------------------------------------------------------------------------

def parse_cadical_stats(stdout: str) -> Dict[str, object]:
    stats: Dict[str, object] = {}
    m = re.search(r"c\s+conflicts:\s+(\d+)", stdout)
    if m:
        stats["conflicts"] = int(m.group(1))
    m = re.search(r"c\s+decisions:\s+(\d+)", stdout)
    if m:
        stats["decisions"] = int(m.group(1))
    m = re.search(r"c\s+total process time since initialization:\s+([0-9.]+)", stdout)
    if m:
        stats["solver_sec"] = float(m.group(1))
    return stats


def parse_sat_model(stdout: str) -> Dict[int, bool]:
    model: Dict[int, bool] = {}
    for line in stdout.splitlines():
        if line.startswith("v ") or line.startswith("v\t"):
            for tok in line.split()[1:]:
                lit = int(tok)
                if lit == 0:
                    continue
                model[abs(lit)] = (lit > 0)
    return model


def solve_cnf_cadical(
    cnf_path: Path,
    lrat_path: Optional[Path] = None,
    timeout_sec: float = 120.0,
    verify_lrat: bool = True,
) -> Dict[str, object]:
    """
    Run CaDiCaL on cnf_path. If UNSAT and lrat_path is set, emit ASCII LRAT and
    independently verify with work/bin/lrat-check.
    """
    # Work around upstream CaDiCaL 3.1.0 bug (arminbiere/cadical#229) where --compact=true
    # omits active input variables from printed `v` lines; --modelalllits=true preserves full
    # compacting performance on UNSAT while emitting complete SAT models.
    cmd = [str(CADICAL_BIN), "--modelalllits=true", "-t", str(int(max(1, round(timeout_sec))))]
    if lrat_path is not None:
        cmd.extend(["--lrat", "--binary=false", str(cnf_path), str(lrat_path)])
    else:
        cmd.append(str(cnf_path))

    t0 = time.time()
    try:
        proc = subprocess.run(
            cmd,
            capture_output=True,
            text=True,
            timeout=timeout_sec + 15.0,
        )
    except subprocess.TimeoutExpired:
        return {"status": "TIMEOUT", "wall_sec": round(time.time() - t0, 3)}

    wall = round(time.time() - t0, 3)
    stats = parse_cadical_stats(proc.stdout)

    if proc.returncode == 10:
        model = parse_sat_model(proc.stdout)
        # Guard against CaDiCaL 3.1.0 witness-reconstruction bug under --compact=true
        # (where compacted/eliminated variables are omitted from `v` lines):
        expected_vars = 0
        with open(cnf_path, "r") as f_hdr:
            for line in f_hdr:
                if line.startswith("p cnf "):
                    parts = line.split()
                    if len(parts) >= 3:
                        expected_vars = int(parts[2])
                    break
        if expected_vars > 0 and len(model) < expected_vars:
            # Re-solve with Kissat (fast) or CaDiCaL --compact=false for a complete witness
            k_res = solve_cnf_kissat(cnf_path, timeout_sec=max(30.0, timeout_sec))
            if k_res["status"] == "SAT" and len(k_res["model"]) >= expected_vars:
                model = k_res["model"]
            else:
                proc2 = subprocess.run(
                    [str(CADICAL_BIN), "--compact=false", "-t", str(int(max(30, round(timeout_sec)))), str(cnf_path)],
                    capture_output=True,
                    text=True,
                    timeout=max(45.0, timeout_sec + 15.0),
                )
                if proc2.returncode == 10:
                    model = parse_sat_model(proc2.stdout)
        return {
            "status": "SAT",
            "wall_sec": wall,
            "model": model,
            **stats,
        }
    if proc.returncode == 20:
        res: Dict[str, object] = {
            "status": "UNSAT",
            "wall_sec": wall,
            **stats,
        }
        if lrat_path is not None and verify_lrat:
            t_chk = time.time()
            chk = subprocess.run(
                [str(LRAT_CHECK_BIN), str(cnf_path), str(lrat_path)],
                capture_output=True,
                text=True,
                timeout=max(60.0, timeout_sec),
            )
            chk_out = chk.stdout + chk.stderr
            verified = (chk.returncode == 0) and ("VERIFIED" in chk_out)
            res["lrat_verified"] = verified
            res["lrat_check_sec"] = round(time.time() - t_chk, 3)
            res["lrat_bytes"] = lrat_path.stat().st_size if lrat_path.exists() else 0
            if not verified:
                res["lrat_error"] = chk_out.strip()[:300]
                raise RuntimeError(f"LRAT verification FAILED on {cnf_path}: {res['lrat_error']}")
        return res

    return {
        "status": "TIMEOUT" if proc.returncode == 0 else f"ERROR_{proc.returncode}",
        "wall_sec": wall,
        **stats,
    }


def solve_cnf_kissat(
    cnf_path: Path,
    timeout_sec: float = 60.0,
) -> Dict[str, object]:
    """
    Fast Kissat runner for rapid SAT screening ONLY (never used for UNSAT certification;
    any UNSAT result must be certified with CaDiCaL + lrat-check).
    """
    cmd = [str(KISSAT_BIN), f"--time={int(max(1, round(timeout_sec)))}", str(cnf_path)]
    t0 = time.time()
    try:
        proc = subprocess.run(
            cmd,
            capture_output=True,
            text=True,
            timeout=timeout_sec + 15.0,
        )
    except subprocess.TimeoutExpired:
        return {"status": "TIMEOUT", "wall_sec": round(time.time() - t0, 3)}

    wall = round(time.time() - t0, 3)
    m_conf = re.search(r"c\s+conflicts:\s+(\d+)", proc.stdout)
    conflicts = int(m_conf.group(1)) if m_conf else 0
    if proc.returncode == 10:
        return {
            "status": "SAT",
            "wall_sec": wall,
            "conflicts": conflicts,
            "model": parse_sat_model(proc.stdout),
        }
    if proc.returncode == 20:
        return {"status": "UNSAT_UNVERIFIED", "wall_sec": wall, "conflicts": conflicts}
    return {"status": "TIMEOUT", "wall_sec": wall, "conflicts": conflicts}


# ---------------------------------------------------------------------------
# Verified Automorphism Subgroup G <= Aut(T) for Structured Tensors
# ---------------------------------------------------------------------------

def _mat_mul_mod(A: List[List[int]], B: List[List[int]], q: int) -> List[List[int]]:
    n = len(A)
    m = len(B[0])
    k = len(B)
    out = [[0] * m for _ in range(n)]
    for i in range(n):
        for j in range(m):
            s = 0
            for t in range(k):
                s += A[i][t] * B[t][j]
            out[i][j] = s % q
    return out


def _mat_inv_mod(M: List[List[int]], q: int) -> Optional[List[List[int]]]:
    n = len(M)
    A = [[M[i][j] % q for j in range(n)] + [1 if i == j else 0 for j in range(n)] for i in range(n)]
    r = 0
    for col in range(n):
        piv = -1
        for i in range(r, n):
            if A[i][col] != 0:
                piv = i
                break
        if piv == -1:
            return None
        A[r], A[piv] = A[piv], A[r]
        inv = pow(A[r][col], q - 2, q)
        A[r] = [(x * inv) % q for x in A[r]]
        for i in range(n):
            if i != r and A[i][col] != 0:
                f = A[i][col]
                for j in range(col, 2 * n):
                    A[i][j] = (A[i][j] - f * A[r][j]) % q
        r += 1
    return [row[n:] for row in A]


def _induced_struct_action(
    struct: str, n: int, P: List[List[int]], Q: List[List[int]], q: int
) -> Optional[List[List[int]]]:
    """
    Compute the linear map M on parameter space of `struct` induced by X -> P X Q (mod q),
    returning None if `struct` is not preserved.
    """
    d = struct_dim(struct, n)
    # Build basis matrices E_0 .. E_{d-1}
    cols = []
    for p_idx in range(d):
        E = [[0] * n for _ in range(n)]
        for i in range(n):
            for j in range(n):
                ok, idx, sgn = _entry_policy(struct, i, j, n)
                if ok and idx == p_idx:
                    E[i][j] = sgn % q
        Y = _mat_mul_mod(_mat_mul_mod(P, E, q), Q, q)
        # Check Y lies in `struct` and extract coordinates
        coords = [0] * d
        seen = [False] * d
        for i in range(n):
            for j in range(n):
                ok, idx, sgn = _entry_policy(struct, i, j, n)
                if not ok:
                    if Y[i][j] % q != 0:
                        return None
                else:
                    val = (Y[i][j] * (sgn % q)) % q
                    if not seen[idx]:
                        coords[idx] = val
                        seen[idx] = True
                    elif coords[idx] != val:
                        return None
        cols.append(coords)
    # Return d x d matrix M where column p_idx is coords
    M = [[cols[c][r] for c in range(d)] for r in range(d)]
    if _mat_inv_mod(M, q) is None:
        return None
    return M


def verify_tensor_automorphism(
    T: IntTensor,
    M0: List[List[int]],
    M1: List[List[int]],
    M2: List[List[int]],
    q: int,
) -> bool:
    """Zero-trust check: (M0 x M1 x M2)(T) == T (mod q) and all M_i invertible."""
    if _mat_inv_mod(M0, q) is None or _mat_inv_mod(M1, q) is None or _mat_inv_mod(M2, q) is None:
        return False
    d0, d1, d2 = T.dims
    Tm = T.mod(q)
    # Contract mode 2, then mode 1, then mode 0
    A: Dict[Tuple[int, int, int], int] = {}
    for (a, b, c), val in Tm.entries.items():
        for c2 in range(d2):
            v = M2[c2][c]
            if v:
                key = (a, b, c2)
                A[key] = (A.get(key, 0) + val * v) % q
    B: Dict[Tuple[int, int, int], int] = {}
    for (a, b, c2), val in A.items():
        if not val:
            continue
        for b2 in range(d1):
            v = M1[b2][b]
            if v:
                key = (a, b2, c2)
                B[key] = (B.get(key, 0) + val * v) % q
    C: Dict[Tuple[int, int, int], int] = {}
    for (a, b2, c2), val in B.items():
        if not val:
            continue
        for a2 in range(d0):
            v = M0[a2][a]
            if v:
                key = (a2, b2, c2)
                C[key] = (C.get(key, 0) + val * v) % q
    C = {k: v for k, v in C.items() if v % q != 0}
    return C == Tm.entries


def _left_inverse_mod(L: List[List[int]], q: int) -> List[List[int]]:
    """Given full-column-rank d x r matrix L over F_q, return r x d matrix P with P L = I_r."""
    d = len(L)
    r = len(L[0])
    # Augment L with I_d on the right, row-reduce
    A = [[L[i][j] % q for j in range(r)] + [1 if i == j else 0 for j in range(d)] for i in range(d)]
    row_i = 0
    for col in range(r):
        piv = -1
        for i in range(row_i, d):
            if A[i][col] != 0:
                piv = i
                break
        assert piv != -1, "Lift matrix is not full column rank!"
        A[row_i], A[piv] = A[piv], A[row_i]
        inv = pow(A[row_i][col], q - 2, q)
        A[row_i] = [(x * inv) % q for x in A[row_i]]
        for i in range(d):
            if i != row_i and A[i][col] != 0:
                f = A[i][col]
                for j in range(col, r + d):
                    A[i][j] = (A[i][j] - f * A[row_i][j]) % q
        row_i += 1
    P = [A[i][r:] for i in range(r)]
    # Verify P L == I_r
    prod = _mat_mul_mod(P, L, q)
    for i in range(r):
        for j in range(r):
            assert prod[i][j] == (1 if i == j else 0)
    return P


def build_verified_aut_generators(
    op: str,
    n: int,
    q: int,
    Tc: IntTensor,
    lifts: Tuple[List[List[int]], List[List[int]], List[List[int]]],
    mode_perm: Tuple[int, int, int],
) -> List[Tuple[List[List[int]], List[List[int]], List[List[int]]]]:
    """
    Generate and explicitly VERIFY linear automorphism generators (M_A, M_B, M_C)
    acting on the permuted concise tensor Tp = permute_tensor(Tc, mode_perm).
    Every returned triple satisfies (M_A x M_B x M_C)(Tp) == Tp (mod q).
    """
    Tp = permute_tensor(Tc, mode_perm)
    P0 = _left_inverse_mod(lifts[0], q)
    P1 = _left_inverse_mod(lifts[1], q)
    P2 = _left_inverse_mod(lifts[2], q)

    # Candidate triples (P, Q, R) of invertible n x n matrices acting on A, B, C:
    # For MUL_OPS (C = A B): (A, B, C) -> (P A Q^{-1}, Q B R, P C R) => dual action on tensor:
    # Wait! Be careful with covariance vs contravariance!
    # If C(u, v) = A(u) B(v), and A(u') = P A(u) Q^{-1}, B(v') = Q B(v) R, C(w') = P C(w) R,
    # then C(w') = A(u') B(v'), so if u' = M_U u, v' = M_V v, w' = M_W w,
    # then sum_{a,b} T[a,b,c] u_a v_b = sum_{c'} (M_W^{-1})_{c, c'} sum_{a',b'} T[a',b',c'] (M_U u)_{a'} (M_V v)_{b'}.
    # That means in tensor coordinates (a, b, c) where T = sum T[a,b,c] e_a x e_b x e_c:
    # M0 = M_U^T, M1 = M_V^T, M2 = M_W^{-1} (wait — we ALWAYS test verify_tensor_automorphism directly!).
    # Let's generate candidate (P, Q, R) from:
    # - Permutations (P = Q = R = P_pi)
    # - Diagonal matrices (P, Q, R diagonal invertible over F_q)
    # - Elementary upper-triangular shears I + E_{i,j} (i < j)
    # - Elementary lower-triangular shears I + E_{i,j} (i > j)
    # - For T_OPS (C = Up(A B^T)): (A, B, C) -> (P A Q, P B Q^{-T}, P C P^T) when Q orthogonal (Q^{-T}=Q),
    #   or (P A Q, P B Q, P C P^T) with Q^T Q = I!
    I_n = [[1 if i == j else 0 for j in range(n)] for i in range(n)]

    # Build elementary matrix pool
    perms_n = []
    for p in itertools.permutations(range(n)):
        if p == tuple(range(n)):
            continue
        M = [[1 if j == p[i] else 0 for j in range(n)] for i in range(n)]
        perms_n.append(M)

    diags_n = []
    if q == 3:
        for i in range(n):
            M = [[(2 if (r == i and c == i) else (1 if r == c else 0)) for c in range(n)] for r in range(n)]
            diags_n.append(M)

    upper_shears = []
    lower_shears = []
    for i in range(n):
        for j in range(n):
            if i < j:
                M = [[(1 if (r == c or (r == i and c == j)) else 0) for c in range(n)] for r in range(n)]
                upper_shears.append(M)
            elif i > j:
                M = [[(1 if (r == c or (r == i and c == j)) else 0) for c in range(n)] for r in range(n)]
                lower_shears.append(M)

    candidates = []
    if op in MUL_OPS:
        a_s, b_s, gamma_mode = MUL_OPS[op]
        c_s = "g" if gamma_mode == "general" else "u"
        # Same-conjugation P=Q=R AND full congruence (P A P^T, P^{-T} B P^{-1}, P C P^{-1})!
        for P in perms_n + diags_n + upper_shears + lower_shears:
            Pinv = _mat_inv_mod(P, q)
            PT = [[P[j][i] for j in range(n)] for i in range(n)]
            PinvT = [[Pinv[j][i] for j in range(n)] for i in range(n)]
            candidates.append((P, Pinv, P, Pinv, P, Pinv))
            candidates.append((P, PT, PinvT, Pinv, P, Pinv))
            candidates.append((P, PT, PinvT, I_n, P, I_n))
        # Independent left/middle/right for diagonals and shears
        for X in diags_n + upper_shears + lower_shears:
            Xinv = _mat_inv_mod(X, q)
            # (X, I, I): A->XA, B->B, C->XC
            candidates.append((X, I_n, I_n, I_n, X, I_n))
            # (I, X, I): A->A X^{-1}, B->X B, C->C
            candidates.append((I_n, Xinv, X, I_n, I_n, I_n))
            # (I, I, X): A->A, B->B X, C->C X
            candidates.append((I_n, I_n, I_n, X, I_n, X))
        # For g, permutations on left/mid/right independently
        for P in perms_n:
            Pinv = _mat_inv_mod(P, q)
            candidates.append((P, I_n, I_n, I_n, P, I_n))
            candidates.append((I_n, Pinv, P, I_n, I_n, I_n))
            candidates.append((I_n, I_n, I_n, P, I_n, P))
    else:
        s = T_OPS[op]
        a_s, b_s, c_s = s, s, "s"
        # For T_OPS: C = Up(A B^T).
        # If A' = P A Q, B' = P B Q^{-T}, C' = P C P^T:
        # Note (A' B'^T) = P A Q Q^{-1} B^T P^T = P (A B^T) P^T!
        for P in perms_n + diags_n + upper_shears + lower_shears:
            PT = [[P[j][i] for j in range(n)] for i in range(n)]
            PinT = _mat_inv_mod(PT, q)
            candidates.append((P, I_n, P, I_n, P, PT))
            candidates.append((P, PT, P, PT, P, PT))
            candidates.append((I_n, P, I_n, PinT, I_n, I_n))
            candidates.append((P, PinT, P, PinT, P, PT))

    def transpose(M):
        return [[M[j][i] for j in range(len(M))] for i in range(len(M[0]))]

    verified_gens = []
    seen_sigs = set()
    id_sig = (
        tuple(tuple(1 if i == j else 0 for j in range(Tp.dims[0])) for i in range(Tp.dims[0])),
        tuple(tuple(1 if i == j else 0 for j in range(Tp.dims[1])) for i in range(Tp.dims[1])),
        tuple(tuple(1 if i == j else 0 for j in range(Tp.dims[2])) for i in range(Tp.dims[2])),
    )
    seen_sigs.add(id_sig)

    for (P_a, Q_a, P_b, Q_b, P_c, Q_c) in candidates:
        MU = _induced_struct_action(a_s, n, P_a, Q_a, q)
        if MU is None:
            continue
        MV = _induced_struct_action(b_s, n, P_b, Q_b, q)
        if MV is None:
            continue
        MW = _induced_struct_action(c_s, n, P_c, Q_c, q)
        if MW is None:
            continue
        # Convert to tensor action: M0 = MU^T, M1 = MV^T, M2 = MW^{-1}
        # (Try both standard and inverse conventions, accept ONLY what passes verify_tensor_automorphism!)
        MW_inv = _mat_inv_mod(MW, q)
        M0_raw = transpose(MU)
        M1_raw = transpose(MV)
        M2_raw = MW_inv

        # Restrict to concise space: M_i^c = P_i @ M_i_raw @ L_i
        M0c = _mat_mul_mod(_mat_mul_mod(P0, M0_raw, q), lifts[0], q)
        M1c = _mat_mul_mod(_mat_mul_mod(P1, M1_raw, q), lifts[1], q)
        M2c = _mat_mul_mod(_mat_mul_mod(P2, M2_raw, q), lifts[2], q)

        # Permute into (A, B, C) order
        Ms = [M0c, M1c, M2c]
        MA, MB, MC = Ms[mode_perm[0]], Ms[mode_perm[1]], Ms[mode_perm[2]]
        sig = (
            tuple(tuple(row) for row in MA),
            tuple(tuple(row) for row in MB),
            tuple(tuple(row) for row in MC),
        )
        if sig in seen_sigs:
            continue
        if verify_tensor_automorphism(Tp, MA, MB, MC, q):
            seen_sigs.add(sig)
            verified_gens.append((MA, MB, MC))

    return verified_gens


def verify_mode_swap_01(Tp: IntTensor, q: int) -> bool:
    """
    Zero-trust check whether Tp admits an exact mode-0 <-> mode-1 swap symmetry
    (A, B, C) -> (B, A, M2 C) for some invertible M2 over F_q, i.e.,
      sum_{c'} M2[c, c'] Tp[b, a, c'] == Tp[a, b, c]  (mod q).
    """
    d0, d1, d2 = Tp.dims
    if d0 != d1:
        return False
    Tm = Tp.mod(q)
    rows_A = []
    rows_B = []
    for a in range(d0):
        for b in range(d1):
            rA = [Tm.entries.get((b, a, c), 0) for c in range(d2)]
            rB = [Tm.entries.get((a, b, c), 0) for c in range(d2)]
            if any(rA) or any(rB):
                rows_A.append(rA)
                rows_B.append(rB)
    m = len(rows_A)
    aug = [rows_A[r] + rows_B[r] for r in range(m)]
    row_i = 0
    pivs = 0
    for col in range(d2):
        piv = -1
        for r in range(row_i, m):
            if aug[r][col] != 0:
                piv = r
                break
        if piv == -1:
            continue
        aug[row_i], aug[piv] = aug[piv], aug[row_i]
        inv = pow(aug[row_i][col], q - 2, q)
        aug[row_i] = [(x * inv) % q for x in aug[row_i]]
        for r in range(m):
            if r != row_i and aug[r][col] != 0:
                f = aug[r][col]
                aug[r] = [(aug[r][k] - f * aug[row_i][k]) % q for k in range(2 * d2)]
        pivs += 1
        row_i += 1
    if pivs != d2:
        return False
    if not all(all(aug[r][d2 + c] == 0 for c in range(d2)) for r in range(d2, m)):
        return False
    M2T = [aug[r][d2:] for r in range(d2)]
    M2 = [[M2T[c][r] for c in range(d2)] for r in range(d2)]
    if _mat_inv_mod(M2, q) is None:
        return False
    # Direct zero-trust verification
    for a in range(d0):
        for b in range(d1):
            for c in range(d2):
                lhs = sum(M2[c][c2] * Tm.entries.get((b, a, c2), 0) for c2 in range(d2)) % q
                if lhs != Tm.entries.get((a, b, c), 0):
                    return False
    return True


def build_us3_peeled_aut_generators(
    q: int,
    Tc: IntTensor,
    lifts: Tuple[List[List[int]], List[List[int]], List[List[int]]],
    mode_perm: Tuple[int, int, int],
    is_depth2: bool = False,
) -> List[Tuple[List[List[int]], List[List[int]], List[List[int]]]]:
    """
    Build verified parabolic automorphism generators for peeled cores of `us3`:
    - `us3'` (`5x6x6`, lossless-peeled): B_2(F_q) x P_{1,2}(F_q)
      (|G| = 48 over F_2, |G| = 5,184 over F_3)
    - `us3''` (`4x5x6`, extra lossy peel a_{11}=0): (GL_2 x GL_2) ltimes F_q^2
      (|G| = 144 over F_2, |G| = 20,736 over F_3)
    Every returned generator is explicitly verified with `verify_tensor_automorphism`.
    """
    Tp = permute_tensor(Tc, mode_perm)
    P0, P1, P2 = [_left_inverse_mod(L, q) for L in lifts]
    I3 = [[1 if i == j else 0 for j in range(3)] for i in range(3)]

    def T_mat(M):
        return [[M[j][i] for j in range(len(M))] for i in range(len(M[0]))]

    L_cands = [[[1, 1, 0], [0, 1, 0], [0, 0, 1]]]
    if is_depth2:
        L_cands += [
            [[1, 0, 0], [1, 1, 0], [0, 0, 1]],
            [[0, 1, 0], [1, 0, 0], [0, 0, 1]],
        ]
    Q_cands = [
        [[1, 0, 0], [0, 0, 1], [0, 1, 0]],
        [[1, 0, 0], [0, 1, 1], [0, 0, 1]],
        [[1, 0, 0], [0, 1, 0], [0, 1, 1]],
        [[1, 0, 0], [1, 1, 0], [0, 0, 1]],
        [[1, 0, 0], [0, 1, 0], [1, 0, 1]],
    ]
    if q == 3:
        L_cands += [
            [[2, 0, 0], [0, 1, 0], [0, 0, 1]],
            [[1, 0, 0], [0, 2, 0], [0, 0, 1]],
        ]
        Q_cands += [
            [[2, 0, 0], [0, 1, 0], [0, 0, 1]],
            [[1, 0, 0], [0, 2, 0], [0, 0, 1]],
            [[1, 0, 0], [0, 1, 0], [0, 0, 2]],
        ]

    def mat_from_u(vec):
        M = [[0] * 3 for _ in range(3)]
        for i in range(3):
            for j in range(3):
                ok, idx, sgn = _entry_policy("u", i, j, 3)
                if ok:
                    M[i][j] = (vec[idx] * sgn) % q
        return M

    def u_from_mat(M):
        v = [0] * 6
        for i in range(3):
            for j in range(3):
                ok, idx, sgn = _entry_policy("u", i, j, 3)
                if not ok:
                    if M[i][j] % q != 0:
                        return None
                else:
                    v[idx] = (M[i][j] * sgn) % q
        return v

    verified = []
    seen = set()
    id_sig = (
        tuple(tuple(1 if i == j else 0 for j in range(Tp.dims[0])) for i in range(Tp.dims[0])),
        tuple(tuple(1 if i == j else 0 for j in range(Tp.dims[1])) for i in range(Tp.dims[1])),
        tuple(tuple(1 if i == j else 0 for j in range(Tp.dims[2])) for i in range(Tp.dims[2])),
    )
    seen.add(id_sig)

    r0 = len(lifts[0][0])
    for L, Q in [(L, I3) for L in L_cands] + [(I3, Q) for Q in Q_cands]:
        QT = T_mat(Q)
        Qinv = _mat_inv_mod(Q, q)
        if Qinv is None:
            continue
        QinvT = T_mat(Qinv)
        cols_u = []
        ok_u = True
        for c in range(r0):
            vec = [lifts[0][i][c] for i in range(6)]
            Y = _mat_mul_mod(_mat_mul_mod(L, mat_from_u(vec), q), QT, q)
            yv = u_from_mat(Y)
            if yv is None:
                ok_u = False
                break
            proj = [sum(P0[a][i] * yv[i] for i in range(6)) % q for a in range(r0)]
            cols_u.append(proj)
        if not ok_u:
            continue
        MUc = [[cols_u[c][r] for c in range(r0)] for r in range(r0)]
        MV_raw = _induced_struct_action("s", 3, QinvT, Qinv, q)
        MW_raw = _induced_struct_action("g", 3, L, Qinv, q)
        if MV_raw is None or MW_raw is None:
            continue
        M0c = T_mat(MUc)
        M1c = _mat_mul_mod(_mat_mul_mod(P1, T_mat(MV_raw), q), lifts[1], q)
        MW_inv = _mat_inv_mod(MW_raw, q)
        if MW_inv is None:
            continue
        M2c = _mat_mul_mod(_mat_mul_mod(P2, MW_inv, q), lifts[2], q)
        Ms = [M0c, M1c, M2c]
        MA, MB, MC = Ms[mode_perm[0]], Ms[mode_perm[1]], Ms[mode_perm[2]]
        sig = (tuple(map(tuple, MA)), tuple(map(tuple, MB)), tuple(map(tuple, MC)))
        if sig in seen:
            continue
        if verify_tensor_automorphism(Tp, MA, MB, MC, q):
            seen.add(sig)
            verified.append((MA, MB, MC))
    return verified


def discover_small_tensor_auts(
    Tp: IntTensor, q: int
) -> List[Tuple[List[List[int]], List[List[int]], List[List[int]]]]:
    """
    Automatic zero-trust Aut(Tp) discovery for arbitrary small peeled cores:
    1. Exact diagonal sign automorphisms (over F_3) via F_2 incidence nullspace.
    2. Exact coordinate / signed-coordinate permutations (for d0,d1 <= 6, d2 <= 10).
    3. Exact single-mode elementary shears (I + E_{i,j} on mode 0 or mode 1) with
       uniquely solved compensating mode-2 linear map.
    Every returned triple is explicitly verified via `verify_tensor_automorphism`.
    """
    d0, d1, d2 = Tp.dims
    Tm = Tp.mod(q)
    gens: List[Tuple[List[List[int]], List[List[int]], List[List[int]]]] = []
    seen = set()
    id_sig = (
        tuple(tuple(1 if i == j else 0 for j in range(d0)) for i in range(d0)),
        tuple(tuple(1 if i == j else 0 for j in range(d1)) for i in range(d1)),
        tuple(tuple(1 if i == j else 0 for j in range(d2)) for i in range(d2)),
    )
    seen.add(id_sig)

    def add_if_valid(M0, M1, M2):
        sig = (tuple(map(tuple, M0)), tuple(map(tuple, M1)), tuple(map(tuple, M2)))
        if sig in seen:
            return
        if verify_tensor_automorphism(Tm, M0, M1, M2, q):
            seen.add(sig)
            gens.append((M0, M1, M2))

    # 1. Diagonal signs over F_3
    if q == 3:
        n_tot = d0 + d1 + d2
        pivs: Dict[int, int] = {}
        for (a, b, c) in Tm.entries:
            cur = (1 << a) | (1 << (d0 + b)) | (1 << (d0 + d1 + c))
            while cur:
                bit = (cur & -cur).bit_length() - 1
                if bit in pivs:
                    cur ^= pivs[bit]
                else:
                    pivs[bit] = cur
                    break
        for bit in sorted(pivs.keys(), reverse=True):
            for b2 in list(pivs.keys()):
                if b2 != bit and (pivs[b2] & (1 << bit)):
                    pivs[b2] ^= pivs[bit]
        free = [v for v in range(n_tot) if v not in pivs]
        for fv in free:
            vec = [0] * n_tot
            vec[fv] = 1
            for bit, row in pivs.items():
                if row & (1 << fv):
                    vec[bit] = 1
            M0 = [[(2 if vec[i] else 1) if i == j else 0 for j in range(d0)] for i in range(d0)]
            M1 = [[(2 if vec[d0 + i] else 1) if i == j else 0 for j in range(d1)] for i in range(d1)]
            M2 = [[(2 if vec[d0 + d1 + i] else 1) if i == j else 0 for j in range(d2)] for i in range(d2)]
            add_if_valid(M0, M1, M2)

    # 2. Coordinate / signed permutations
    if d0 <= 6 and d1 <= 6 and d2 <= 10:
        def mode_degs(m):
            c = [0] * Tm.dims[m]
            for idx in Tm.entries:
                c[idx[m]] += 1
            return c

        d0_deg = mode_degs(0)
        d1_deg = mode_degs(1)
        a_of_b = {b: frozenset(a for (a, b2, _c) in Tm.entries if b2 == b) for b in range(d1)}
        ab_of_c = {c: frozenset((a, b) for (a, b, c2) in Tm.entries if c2 == c) for c in range(d2)}
        cands_a = [[a2 for a2 in range(d0) if d0_deg[a2] == d0_deg[a]] for a in range(d0)]
        p0 = [-1] * d0
        used0 = [False] * d0

        def bt0(a: int) -> None:
            if a == d0:
                cands_b = []
                for b in range(d1):
                    req = frozenset(p0[x] for x in a_of_b[b])
                    cb = [b2 for b2 in range(d1) if d1_deg[b2] == d1_deg[b] and a_of_b[b2] == req]
                    if not cb:
                        return
                    cands_b.append(cb)
                p1 = [-1] * d1
                used1 = [False] * d1

                def bt1(b: int) -> None:
                    if b == d1:
                        p2 = [-1] * d2
                        used2 = [False] * d2
                        for c in range(d2):
                            req = frozenset((p0[x], p1[y]) for (x, y) in ab_of_c[c])
                            found = -1
                            for c2 in range(d2):
                                if not used2[c2] and ab_of_c[c2] == req:
                                    found = c2
                                    break
                            if found == -1:
                                return
                            p2[c] = found
                            used2[found] = True
                        if q == 2:
                            M0 = [[1 if i == p0[j] else 0 for j in range(d0)] for i in range(d0)]
                            M1 = [[1 if i == p1[j] else 0 for j in range(d1)] for i in range(d1)]
                            M2 = [[1 if i == p2[j] else 0 for j in range(d2)] for i in range(d2)]
                            add_if_valid(M0, M1, M2)
                        else:
                            n_tot = d0 + d1 + d2
                            pivs_s: Dict[int, int] = {}
                            ok_s = True
                            for (x, y, z), val in Tm.entries.items():
                                rhs = 0 if Tm.entries[(p0[x], p1[y], p2[z])] == val else 1
                                cur = (1 << x) | (1 << (d0 + y)) | (1 << (d0 + d1 + z)) | (rhs << n_tot)
                                while cur & ((1 << n_tot) - 1):
                                    bit = (cur & -cur).bit_length() - 1
                                    if bit in pivs_s:
                                        cur ^= pivs_s[bit]
                                    else:
                                        pivs_s[bit] = cur
                                        break
                                else:
                                    if cur >> n_tot:
                                        ok_s = False
                                        break
                            if ok_s:
                                sol = [0] * n_tot
                                for bit in sorted(pivs_s.keys(), reverse=True):
                                    row = pivs_s[bit]
                                    rhs = (row >> n_tot) & 1
                                    for j in range(bit + 1, n_tot):
                                        if (row >> j) & 1:
                                            rhs ^= sol[j]
                                    sol[bit] = rhs
                                M0 = [[(2 if sol[j] else 1) if i == p0[j] else 0 for j in range(d0)] for i in range(d0)]
                                M1 = [[(2 if sol[d0 + j] else 1) if i == p1[j] else 0 for j in range(d1)] for i in range(d1)]
                                M2 = [[(2 if sol[d0 + d1 + j] else 1) if i == p2[j] else 0 for j in range(d2)] for i in range(d2)]
                                add_if_valid(M0, M1, M2)
                        return
                    for b2 in cands_b[b]:
                        if not used1[b2]:
                            used1[b2] = True
                            p1[b] = b2
                            bt1(b + 1)
                            used1[b2] = False

                bt1(0)
                return
            for a2 in cands_a[a]:
                if not used0[a2]:
                    used0[a2] = True
                    p0[a] = a2
                    bt0(a + 1)
                    used0[a2] = False

        bt0(0)

    # 3. Single-mode elementary shears (I + E_{i,j} on mode 0 or mode 1)
    I0 = [[1 if a == b else 0 for b in range(d0)] for a in range(d0)]
    I1 = [[1 if a == b else 0 for b in range(d1)] for a in range(d1)]

    def mk_sh(d: int, i: int, j: int) -> List[List[int]]:
        M = [[1 if a == b else 0 for b in range(d)] for a in range(d)]
        M[i][j] = 1
        return M

    def solve_M2(T1_fn) -> Optional[List[List[int]]]:
        rows_A, rows_B = [], []
        for a in range(d0):
            for b in range(d1):
                rA = [T1_fn(a, b, c) % q for c in range(d2)]
                rB = [Tm.entries.get((a, b, c), 0) for c in range(d2)]
                if any(rA) or any(rB):
                    rows_A.append(rA)
                    rows_B.append(rB)
        m = len(rows_A)
        aug = [rows_A[r] + rows_B[r] for r in range(m)]
        row_i = 0
        pivs_cnt = 0
        for col in range(d2):
            piv = -1
            for r in range(row_i, m):
                if aug[r][col] != 0:
                    piv = r
                    break
            if piv == -1:
                continue
            aug[row_i], aug[piv] = aug[piv], aug[row_i]
            inv = pow(aug[row_i][col], q - 2, q)
            aug[row_i] = [(x * inv) % q for x in aug[row_i]]
            for r in range(m):
                if r != row_i and aug[r][col] != 0:
                    f = aug[r][col]
                    aug[r] = [(aug[r][k] - f * aug[row_i][k]) % q for k in range(2 * d2)]
            pivs_cnt += 1
            row_i += 1
        if pivs_cnt == d2 and all(all(aug[r][d2 + c] == 0 for c in range(d2)) for r in range(d2, m)):
            M2T = [aug[r][d2:] for r in range(d2)]
            M2 = [[M2T[c][r] for c in range(d2)] for r in range(d2)]
            return M2 if _mat_inv_mod(M2, q) is not None else None
        return None

    for i in range(d0):
        for j in range(d0):
            if i == j:
                continue
            M2 = solve_M2(lambda a, b, c, i=i, j=j: Tm.entries.get((a, b, c), 0) + (Tm.entries.get((j, b, c), 0) if a == i else 0))
            if M2 is not None:
                add_if_valid(mk_sh(d0, i, j), I1, M2)
    for i in range(d1):
        for j in range(d1):
            if i == j:
                continue
            M2 = solve_M2(lambda a, b, c, i=i, j=j: Tm.entries.get((a, b, c), 0) + (Tm.entries.get((a, j, c), 0) if b == i else 0))
            if M2 is not None:
                add_if_valid(I0, mk_sh(d1, i, j), M2)

    return gens


def _apply_mat_vec(M: List[List[int]], v: Tuple[int, ...], q: int) -> Tuple[int, ...]:
    d = len(M)
    return tuple(sum(M[i][j] * v[j] for j in range(d)) % q for i in range(d))


def _proj_norm_vec(v: Tuple[int, ...], q: int) -> Tuple[int, ...]:
    if q == 2:
        return v
    for x in v:
        if x != 0:
            if x == 1:
                return v
            return tuple((2 * y) % 3 for y in v)
    return v


def compute_modeA_orbits(
    dA: int,
    q: int,
    gens: List[Tuple[List[List[int]], List[List[int]], List[List[int]]]],
) -> List[Tuple[Tuple[int, ...], List[Tuple[int, ...]]]]:
    """
    Partition all nonzero (projectively normalized if q=3) vectors in F_q^{dA}
    into orbits under the action of `gens` on mode A.
    Returns list of (canonical_rep, sorted_orbit_vectors) ordered by decreasing orbit size
    so early branches cover the largest orbits and later branches forbid huge sets of vectors!
    """
    # Enumerate all nonzero projectively normalized vectors
    vecs: List[Tuple[int, ...]] = []
    for v in itertools.product(range(q), repeat=dA):
        if any(v):
            vn = _proj_norm_vec(v, q)
            if vn == v:
                vecs.append(v)

    gens_A = [g[0] for g in gens]
    visited = set()
    orbits: List[List[Tuple[int, ...]]] = []
    for v in vecs:
        if v in visited:
            continue
        orb = []
        queue = [v]
        visited.add(v)
        while queue:
            cur = queue.pop()
            orb.append(cur)
            for MA in gens_A:
                nxt = _proj_norm_vec(_apply_mat_vec(MA, cur, q), q)
                if nxt not in visited:
                    visited.add(nxt)
                    queue.append(nxt)
        orb.sort()
        orbits.append(orb)

    # Order orbits by decreasing size (largest orbit first -> later branches forbid the most vectors!)
    orbits.sort(key=lambda o: (-len(o), o[0]))
    return [(orb[0], orb) for orb in orbits]


def _generate_group_closure_AB(
    gens: List[Tuple[List[List[int]], List[List[int]], List[List[int]]]],
    q: int,
    max_elements: int = 2048,
) -> List[Tuple[List[List[int]], List[List[int]]]]:
    """
    Generate verified subgroup elements (MA, MB) from `gens` via BFS up to `max_elements`.
    Every returned element is a product of verified automorphisms of Tp.
    """
    if not gens:
        return []
    dA = len(gens[0][0])
    dB = len(gens[0][1])
    I_A = [[1 if i == j else 0 for j in range(dA)] for i in range(dA)]
    I_B = [[1 if i == j else 0 for j in range(dB)] for i in range(dB)]

    def sig(MA, MB):
        return (tuple(tuple(r) for r in MA), tuple(tuple(r) for r in MB))

    gen_ab = [(g[0], g[1]) for g in gens]
    seen = {sig(I_A, I_B)}
    elems = [(I_A, I_B)]
    idx = 0
    while idx < len(elems) and len(elems) < max_elements:
        cA, cB = elems[idx]
        idx += 1
        for gA, gB in gen_ab:
            nA = _mat_mul_mod(gA, cA, q)
            nB = _mat_mul_mod(gB, cB, q)
            s = sig(nA, nB)
            if s not in seen:
                seen.add(s)
                elems.append((nA, nB))
                if len(elems) >= max_elements:
                    break
    return elems


def build_orbit_branch_specs_from_gens(
    Tc: IntTensor,
    q: int,
    mode_perm: Tuple[int, int, int],
    gens: List[Tuple[List[List[int]], List[List[int]], List[List[int]]]],
    split_B_orbit_indices: Optional[Sequence[int]] = None,
    max_b_orbits_per_a: int = 128,
    max_group_elements: int = 8192,
    use_mode_swap: bool = False,
) -> Tuple[List[Dict[str, object]], Dict[str, object]]:
    """
    Build 100% sound 1-level or selective 2-level (A[:,0], B[:,0]) stabilizer orbit branches
    from an explicit list of verified Aut(Tp) generators `gens`.
    If `use_mode_swap=True` and `verify_mode_swap_01(Tp, q)` holds AND `gens` induces
    identical orbit partitions on modes 0 and 1, earlier A-orbits are ALSO soundly forbidden
    in all columns of B (Z_2 factor).
    """
    Tp = permute_tensor(Tc, mode_perm)
    dA, dB = Tp.dims[0], Tp.dims[1]
    orbits_A = compute_modeA_orbits(dA, q, gens)
    split_set = set(split_B_orbit_indices or [])

    # Check whether sound mode-swap applies
    mode_swap_active = False
    if use_mode_swap and dA == dB and verify_mode_swap_01(Tp, q):
        # Verify orbit partitions on mode 0 and mode 1 are identical sets!
        gens_B_as_A = [(g[1], g[0], g[2]) for g in gens]
        orbits_B = compute_modeA_orbits(dB, q, gens_B_as_A)
        part_A = {frozenset(o[1]) for o in orbits_A}
        part_B = {frozenset(o[1]) for o in orbits_B}
        if part_A == part_B:
            mode_swap_active = True

    group_ab = None
    if gens and (split_set or max_group_elements > 0):
        group_ab = _generate_group_closure_AB(gens, q, max_elements=max_group_elements)

    # Pre-enumerate nonzero (projectively normalized) vectors of B if needed
    b_vecs: Optional[List[Tuple[int, ...]]] = None
    if split_set:
        n_proj_B = (q ** dB - 1) // (q - 1)
        if n_proj_B <= 512:
            b_vecs = []
            for v in itertools.product(range(q), repeat=dB):
                if any(v):
                    vn = _proj_norm_vec(v, q)
                    if vn == v:
                        b_vecs.append(vn)

    specs: List[Dict[str, object]] = []
    forbidden_so_far: List[Tuple[int, ...]] = []
    for k, (rep_A, orb_A) in enumerate(orbits_A):
        forb_B = list(forbidden_so_far) if mode_swap_active else []
        forb_B_set = set(forb_B)
        if k in split_set and b_vecs is not None:
            stab_B: List[List[List[int]]] = []
            if group_ab is not None:
                for MA, MB in group_ab:
                    if _proj_norm_vec(_apply_mat_vec(MA, rep_A, q), q) == rep_A:
                        stab_B.append(MB)
            visited_b = set()
            b_orbits: List[List[Tuple[int, ...]]] = []
            for bv in b_vecs:
                if bv in visited_b or bv in forb_B_set:
                    continue
                orb_b = []
                queue = [bv]
                visited_b.add(bv)
                while queue:
                    cur = queue.pop()
                    orb_b.append(cur)
                    for MB in stab_B:
                        nxt = _proj_norm_vec(_apply_mat_vec(MB, cur, q), q)
                        if nxt not in visited_b and nxt not in forb_B_set:
                            visited_b.add(nxt)
                            queue.append(nxt)
                orb_b.sort()
                b_orbits.append(orb_b)
            b_orbits.sort(key=lambda o: (-len(o), o[0]))

            if len(b_orbits) <= max_b_orbits_per_a:
                for j, orb_b in enumerate(b_orbits):
                    specs.append({
                        "a_orbit_idx": k,
                        "b_orbit_idx": j,
                        "fixed_A0": rep_A,
                        "fixed_B0": orb_b[0],
                        "forbidden_A_vecs": list(forbidden_so_far),
                        "forbidden_B_vecs": forb_B,
                        "a_orbit_size": len(orb_A),
                        "b_orbit_size": len(orb_b),
                    })
            else:
                specs.append({
                    "a_orbit_idx": k,
                    "b_orbit_idx": None,
                    "fixed_A0": rep_A,
                    "fixed_B0": None,
                    "forbidden_A_vecs": list(forbidden_so_far),
                    "forbidden_B_vecs": forb_B,
                    "a_orbit_size": len(orb_A),
                    "b_orbit_size": None,
                })
        else:
            specs.append({
                "a_orbit_idx": k,
                "b_orbit_idx": None,
                "fixed_A0": rep_A,
                "fixed_B0": None,
                "forbidden_A_vecs": list(forbidden_so_far),
                "forbidden_B_vecs": forb_B,
                "a_orbit_size": len(orb_A),
                "b_orbit_size": None,
            })
        forbidden_so_far.extend(orb_A)

    meta = {
        "n_aut_gens": len(gens),
        "group_closure_size": len(group_ab) if group_ab is not None else 0,
        "effective_group_order": (len(group_ab) * (2 if mode_swap_active else 1)) if group_ab else (2 if mode_swap_active else 1),
        "mode_swap_active": mode_swap_active,
        "n_a_orbits": len(orbits_A),
        "a_orbit_sizes": [len(o[1]) for o in orbits_A],
        "n_total_branches": len(specs),
    }
    return specs, meta


def build_orbit_branch_specs(
    op: str,
    n: int,
    q: int,
    Tc: IntTensor,
    lifts: Tuple[List[List[int]], List[List[int]], List[List[int]]],
    mode_perm: Tuple[int, int, int],
    split_B_orbit_indices: Optional[Sequence[int]] = None,
    max_b_orbits_per_a: int = 128,
    max_group_elements: int = 8192,
    use_mode_swap: bool = False,
) -> Tuple[List[Dict[str, object]], Dict[str, object]]:
    """
    Build 100% sound 1-level or selective 2-level (A[:,0], B[:,0]) stabilizer orbit branches
    for a catalog structured tensor `op` of size `n` over F_q.
    """
    gens = build_verified_aut_generators(op, n, q, Tc, lifts, mode_perm)
    return build_orbit_branch_specs_from_gens(
        Tc=Tc,
        q=q,
        mode_perm=mode_perm,
        gens=gens,
        split_B_orbit_indices=split_B_orbit_indices,
        max_b_orbits_per_a=max_b_orbits_per_a,
        max_group_elements=max_group_elements,
        use_mode_swap=use_mode_swap,
    )


def solve_single_branch_task(task: Dict[str, object]) -> Dict[str, object]:
    """
    Standalone top-level worker for the flat global 16-core queue.
    Measures exact CPU time (solver_sec + lrat_check_sec) for Effective Parallelism accounting.
    """
    t0 = time.time()
    Tc = IntTensor(task["Tc_name"], tuple(task["Tc_dims"]), task["Tc_entries"])
    q = task["q"]
    rank = task["rank"]
    work_dir = Path(task["work_dir"])
    work_dir.mkdir(parents=True, exist_ok=True)
    tag = task["branch_tag"]
    cnf_path = work_dir / f"{tag}.cnf"
    lrat_path = work_dir / f"{tag}.lrat"

    fixed_A0 = task.get("fixed_A0")
    fixed_B0 = task.get("fixed_B0")
    forbidden_A_vecs = task.get("forbidden_A_vecs") or []
    forbidden_B_vecs = task.get("forbidden_B_vecs") or []
    lex_start = 1 if (fixed_A0 is not None or fixed_B0 is not None) else 0
    mode_perm = tuple(task["mode_perm"])
    assume_minimal = task.get("assume_minimal", True)

    if q == 2:
        enc = encode_f2_rank(
            Tc, rank, assume_minimal=assume_minimal,
            fixed_A0=fixed_A0, fixed_B0=fixed_B0,
            forbidden_A_vecs=forbidden_A_vecs,
            forbidden_B_vecs=forbidden_B_vecs,
            lex_start_col=lex_start, mode_perm=mode_perm,
        )
    else:
        enc = encode_f3_rank(
            Tc, rank, assume_minimal=assume_minimal,
            fixed_A0=fixed_A0, fixed_B0=fixed_B0,
            forbidden_A_vecs=forbidden_A_vecs,
            forbidden_B_vecs=forbidden_B_vecs,
            lex_start_col=lex_start, mode_perm=mode_perm,
        )

    enc.cnf.write_dimacs(cnf_path)
    res = solve_cnf_cadical(
        cnf_path,
        lrat_path=lrat_path,
        timeout_sec=task["timeout_sec"],
        verify_lrat=True,
    )
    res["target_id"] = task["target_id"]
    res["branch_id"] = task["branch_id"]
    res["branch_tag"] = tag
    res["n_vars"] = enc.cnf.n_vars
    res["n_clauses"] = len(enc.cnf.clauses)
    res["n_forbidden"] = len(forbidden_A_vecs)
    res["fixed_A0"] = list(fixed_A0) if fixed_A0 is not None else None
    res["fixed_B0"] = list(fixed_B0) if fixed_B0 is not None else None
    # Total CPU time consumed by this single-threaded worker (wall_sec is exact 1-core time)
    res["job_wall_sec"] = round(time.time() - t0, 3)
    res["job_cpu_sec"] = round(
        float(res.get("solver_sec", res.get("wall_sec", 0.0))) + float(res.get("lrat_check_sec", 0.0)),
        3,
    )

    if res["status"] == "SAT":
        factors_c = decode_factors(enc, res.pop("model"))
        assert verify_decomposition(Tc, factors_c, q), f"SAT witness FAILED on {tag}!"
        res["factors_c"] = factors_c

    # Optionally archive compressed proof if requested and small, then always remove loose temp files
    proof_out = task.get("proof_gz_path")
    if res["status"] == "UNSAT" and proof_out and lrat_path.exists():
        p_out = Path(proof_out)
        p_out.parent.mkdir(parents=True, exist_ok=True)
        with open(lrat_path, "rb") as fin, gzip.open(p_out, "wb", compresslevel=6) as fout:
            while True:
                chunk = fin.read(1 << 20)
                if not chunk:
                    break
                fout.write(chunk)
        h = hashlib.sha256()
        with open(p_out, "rb") as f:
            for chunk in iter(lambda: f.read(1 << 20), b""):
                h.update(chunk)
        res["proof_sha256"] = h.hexdigest()
        res["proof_gz_bytes"] = p_out.stat().st_size

    if cnf_path.exists():
        cnf_path.unlink()
    if lrat_path.exists():
        lrat_path.unlink()
    return res


# ---------------------------------------------------------------------------
# Lookahead Cubing (march_cu) + Zero-Trust Refutation & Cube Task Solver
# ---------------------------------------------------------------------------

def generate_march_cubes(
    cnf_path: Path,
    cubes_path: Path,
    depth: int = 4,
    timeout_sec: float = 15.0,
) -> Tuple[bool, List[List[int]]]:
    """
    Run work/bin/march_cu on `cnf_path` with lookahead depth `depth`.
    Returns (ok, cubes) where each cube is a list of signed DIMACS literals.
    Note: cubes may be empty if march_cu refuted the CNF directly (still 100% sound
    because we always run CaDiCaL + lrat-check on the refutation formula!).
    """
    try:
        proc = subprocess.run(
            [str(MARCH_CU_BIN), str(cnf_path), "-d", str(depth), "-o", str(cubes_path)],
            capture_output=True,
            text=True,
            timeout=timeout_sec,
        )
    except subprocess.TimeoutExpired:
        return False, []

    if proc.returncode not in (0, 10, 20) or not cubes_path.exists():
        return False, []

    cubes: List[List[int]] = []
    for line in cubes_path.read_text().splitlines():
        if line.startswith("a "):
            lits = [int(x) for x in line.split()[1:] if int(x) != 0]
            cubes.append(lits)
    return True, cubes


def generate_tautology_cubes(top_vars: Sequence[int]) -> List[List[int]]:
    """Fallback guaranteed-exhaustive 2^d disjoint cube partition over `top_vars`."""
    cubes: List[List[int]] = []
    for bits in itertools.product((-1, 1), repeat=len(top_vars)):
        cubes.append([s * v for s, v in zip(bits, top_vars)])
    return cubes


def solve_cubed_cnf_task(task: Dict[str, object]) -> Dict[str, object]:
    """
    Worker for a single cubed CNF job or refutation job in the flat 16-core LPT queue.
    Reconstructs the exact base CNF from `task` + appends either:
      - `cube_lits`: unit clauses [lit] for each lit in cube_lits (a cube leaf), OR
      - `refute_cubes`: one clause [-lit for lit in c] per cube c (the zero-trust refutation check!).
    Runs CaDiCaL + independent lrat-check on UNSAT, or decodes & verifies SAT witness.
    """
    t0 = time.time()
    Tc = IntTensor(task["Tc_name"], tuple(task["Tc_dims"]), task["Tc_entries"])
    q = task["q"]
    rank = task["rank"]
    work_dir = Path(task["work_dir"])
    work_dir.mkdir(parents=True, exist_ok=True)
    tag = task["branch_tag"]
    cnf_path = work_dir / f"{tag}.cnf"
    lrat_path = work_dir / f"{tag}.lrat"

    fixed_A0 = task.get("fixed_A0")
    fixed_B0 = task.get("fixed_B0")
    forbidden_A_vecs = task.get("forbidden_A_vecs") or []
    forbidden_B_vecs = task.get("forbidden_B_vecs") or []
    lex_start = 1 if (fixed_A0 is not None or fixed_B0 is not None) else 0
    mode_perm = tuple(task["mode_perm"])
    assume_minimal = task.get("assume_minimal", True)

    if q == 2:
        enc = encode_f2_rank(
            Tc, rank, assume_minimal=assume_minimal,
            fixed_A0=fixed_A0, fixed_B0=fixed_B0,
            forbidden_A_vecs=forbidden_A_vecs,
            forbidden_B_vecs=forbidden_B_vecs,
            lex_start_col=lex_start, mode_perm=mode_perm,
        )
    else:
        enc = encode_f3_rank(
            Tc, rank, assume_minimal=assume_minimal,
            fixed_A0=fixed_A0, fixed_B0=fixed_B0,
            forbidden_A_vecs=forbidden_A_vecs,
            forbidden_B_vecs=forbidden_B_vecs,
            lex_start_col=lex_start, mode_perm=mode_perm,
        )

    is_refutation = bool(task.get("is_refutation", False))
    if task.get("cube_lits"):
        for lit in task["cube_lits"]:
            enc.cnf.add(lit)
    if is_refutation:
        for c in task["refute_cubes"]:
            enc.cnf.add(*[-lit for lit in c])

    enc.cnf.write_dimacs(cnf_path)
    res = solve_cnf_cadical(
        cnf_path,
        lrat_path=lrat_path,
        timeout_sec=task["timeout_sec"],
        verify_lrat=True,
    )
    res["target_id"] = task["target_id"]
    res["branch_id"] = task["branch_id"]
    res["branch_tag"] = tag
    res["is_refutation"] = is_refutation
    res["n_vars"] = enc.cnf.n_vars
    res["n_clauses"] = len(enc.cnf.clauses)
    res["job_wall_sec"] = round(time.time() - t0, 3)
    res["job_cpu_sec"] = round(
        float(res.get("solver_sec", res.get("wall_sec", 0.0))) + float(res.get("lrat_check_sec", 0.0)),
        3,
    )

    if res["status"] == "SAT":
        if is_refutation:
            # A SAT refutation means a solution exists outside all cubes -> STILL a genuine SAT witness of base CNF!
            factors_c = decode_factors(enc, res.pop("model"))
            assert verify_decomposition(Tc, factors_c, q), f"Refutation SAT witness FAILED on {tag}!"
            res["factors_c"] = factors_c
        else:
            factors_c = decode_factors(enc, res.pop("model"))
            assert verify_decomposition(Tc, factors_c, q), f"Cube SAT witness FAILED on {tag}!"
            res["factors_c"] = factors_c

    if cnf_path.exists():
        cnf_path.unlink()
    if lrat_path.exists():
        lrat_path.unlink()
    return res


def build_rect_mm_aut_generators(
    n1: int, n2: int, n3: int, q: int, Tp: IntTensor, mode_perm: Tuple[int, int, int]
) -> List[Tuple[List[List[int]], List[List[int]], List[List[int]]]]:
    """
    Build verified GL(n1,F_q) x GL(n2,F_q) x GL(n3,F_q) automorphism generators for <n1, n2, n3>.
    Every returned triple (MA, MB, MC) is explicitly verified against Tp.
    """
    def elem_gl(n: int) -> List[List[List[int]]]:
        mats = []
        # Swaps
        for i in range(n - 1):
            M = [[1 if r == c else 0 for c in range(n)] for r in range(n)]
            M[i], M[i + 1] = M[i + 1], M[i]
            mats.append(M)
        # Transvections I + E_{0,1} and I + E_{1,0}
        if n >= 2:
            for (r0, c0) in [(0, 1), (1, 0)]:
                M = [[1 if (r == c or (r == r0 and c == c0)) else 0 for c in range(n)] for r in range(n)]
                mats.append(M)
        if q == 3:
            M = [[(2 if (r == 0 and c == 0) else (1 if r == c else 0)) for c in range(n)] for r in range(n)]
            mats.append(M)
        return mats

    def I_mat(n: int) -> List[List[int]]:
        return [[1 if i == j else 0 for j in range(n)] for i in range(n)]

    def kron_action(P: List[List[int]], Q: List[List[int]], rows: int, cols: int) -> List[List[int]]:
        """Matrix M on vec(X) (row-major rows x cols) induced by X -> P X Q."""
        d = rows * cols
        M = [[0] * d for _ in range(d)]
        for i in range(rows):
            for j in range(cols):
                c_in = i * cols + j
                for i2 in range(rows):
                    pi = P[i2][i]
                    if not pi:
                        continue
                    for j2 in range(cols):
                        qj = Q[j][j2]
                        if qj:
                            M[i2 * cols + j2][c_in] = (M[i2 * cols + j2][c_in] + pi * qj) % q
        return M

    def transpose(M):
        return [[M[j][i] for j in range(len(M))] for i in range(len(M[0]))]

    I1, I2, I3 = I_mat(n1), I_mat(n2), I_mat(n3)
    cands = []
    for P in elem_gl(n1):
        cands.append((P, I2, I3))
    for Q in elem_gl(n2):
        cands.append((I1, Q, I3))
    for R in elem_gl(n3):
        cands.append((I1, I2, R))

    verified = []
    seen = set()
    for (P, Q, R) in cands:
        Qinv = _mat_inv_mod(Q, q)
        MU = kron_action(P, Qinv, n1, n2)
        MV = kron_action(Q, R, n2, n3)
        MW = kron_action(P, R, n1, n3)
        M0 = transpose(MU)
        M1 = transpose(MV)
        M2 = _mat_inv_mod(MW, q)
        Ms = [M0, M1, M2]
        MA, MB, MC = Ms[mode_perm[0]], Ms[mode_perm[1]], Ms[mode_perm[2]]
        sig = (tuple(map(tuple, MA)), tuple(map(tuple, MB)), tuple(map(tuple, MC)))
        if sig in seen:
            continue
        if verify_tensor_automorphism(Tp, MA, MB, MC, q):
            seen.add(sig)
            verified.append((MA, MB, MC))
    return verified


# ---------------------------------------------------------------------------
# Cube-and-Conquer Parallel Worker & Coordinator
# ---------------------------------------------------------------------------

def _solve_branch_worker(args: Tuple) -> Dict[str, object]:
    (
        branch_id,
        Tc_dims,
        Tc_entries,
        Tc_name,
        q,
        rank,
        assume_minimal,
        fixed_A0,
        forbidden_A_vecs,
        mode_perm,
        work_dir_str,
        timeout_sec,
        keep_lrat,
    ) = args
    Tc = IntTensor(Tc_name, Tc_dims, Tc_entries)
    work_dir = Path(work_dir_str)
    work_dir.mkdir(parents=True, exist_ok=True)
    cnf_path = work_dir / f"b{branch_id:04d}.cnf"
    lrat_path = work_dir / f"b{branch_id:04d}.lrat"

    if q == 2:
        enc = encode_f2_rank(
            Tc,
            rank,
            assume_minimal=assume_minimal,
            fixed_A0=fixed_A0,
            forbidden_A_vecs=forbidden_A_vecs,
            lex_start_col=1,
            mode_perm=mode_perm,
        )
    else:
        enc = encode_f3_rank(
            Tc,
            rank,
            assume_minimal=assume_minimal,
            fixed_A0=fixed_A0,
            forbidden_A_vecs=forbidden_A_vecs,
            lex_start_col=1,
            mode_perm=mode_perm,
        )

    enc.cnf.write_dimacs(cnf_path)
    res = solve_cnf_cadical(cnf_path, lrat_path=lrat_path, timeout_sec=timeout_sec, verify_lrat=True)
    res["branch_id"] = branch_id
    res["fixed_A0"] = list(fixed_A0)
    res["n_forbidden"] = len(forbidden_A_vecs)
    res["n_vars"] = enc.cnf.n_vars
    res["n_clauses"] = len(enc.cnf.clauses)

    if res["status"] == "SAT":
        factors_c = decode_factors(enc, res.pop("model"))
        assert verify_decomposition(Tc, factors_c, q), "SAT witness FAILED verification on Tc!"
        res["factors_c"] = factors_c
    if not keep_lrat:
        if cnf_path.exists():
            cnf_path.unlink()
        if lrat_path.exists():
            lrat_path.unlink()
    return res


def solve_tensor_rank_certified(
    T: IntTensor,
    op: str,
    n: int,
    q: int,
    rank: int,
    work_dir: Path,
    proof_archive_path: Optional[Path] = None,
    assume_minimal: bool = True,
    single_timeout_sec: float = 30.0,
    branch_timeout_sec: float = 120.0,
    max_workers: int = 16,
    use_orbits: bool = True,
    force_orbits: bool = False,
) -> Dict[str, object]:
    """
    Certified SAT/LRAT solver for exact rank `rank` of tensor `T` over `F_q`.
    1. Concise-reduces `T` -> `Tc` with exact lifts.
    2. Unless force_orbits=True, first tries a single-shot CaDiCaL run (fast when < single_timeout_sec).
    3. If single-shot times out (or force_orbits=True) and use_orbits=True, computes verified
       Aut(T) orbits on mode A and runs parallel Cube-and-Conquer across up to `max_workers` cores,
       independently running `lrat-check` on EVERY UNSAT branch.
    4. Every SAT witness is lifted and zero-trust verified on the ORIGINAL tensor `T`.
    5. Compresses verified LRAT proof(s) into `proof_archive_path` (.lrat.gz or .tar.gz).
    """
    t0 = time.time()
    Tc, lifts = concise_reduction(T, q)
    mode_perm = _canonical_mode_perm(Tc.dims)
    dA = Tc.dims[mode_perm[0]]
    work_dir.mkdir(parents=True, exist_ok=True)

    # Single-shot attempt first (unless forced to orbit split)
    if not force_orbits:
        cnf_path = work_dir / "single.cnf"
        lrat_path = work_dir / "single.lrat"
        if q == 2:
            enc = encode_f2_rank(Tc, rank, assume_minimal=assume_minimal, mode_perm=mode_perm)
        else:
            enc = encode_f3_rank(Tc, rank, assume_minimal=assume_minimal, mode_perm=mode_perm)
        enc.cnf.write_dimacs(cnf_path)
        n_vars = enc.cnf.n_vars
        n_clauses = len(enc.cnf.clauses)
        res = solve_cnf_cadical(cnf_path, lrat_path=lrat_path, timeout_sec=single_timeout_sec, verify_lrat=True)

        if res["status"] == "SAT":
            factors_c = decode_factors(enc, res.pop("model"))
            factors_orig = lift_factors(factors_c, lifts, q)
            assert verify_decomposition(T, factors_orig, q), "SAT witness FAILED verification on original T!"
            if cnf_path.exists():
                cnf_path.unlink()
            if lrat_path.exists():
                lrat_path.unlink()
            return {
                "status": "SAT",
                "mode": "single",
                "q": q,
                "rank": rank,
                "concise_dims": list(Tc.dims),
                "n_vars": n_vars,
                "n_clauses": n_clauses,
                "wall_sec": round(time.time() - t0, 3),
                "conflicts": res.get("conflicts", 0),
                "verified_witness": True,
                "factors_orig": factors_orig,
            }

        if res["status"] == "UNSAT":
            proof_sha256 = None
            proof_gz_bytes = 0
            if proof_archive_path is not None and lrat_path.exists():
                proof_archive_path.parent.mkdir(parents=True, exist_ok=True)
                with open(lrat_path, "rb") as fin, gzip.open(proof_archive_path, "wb", compresslevel=6) as fout:
                    while True:
                        chunk = fin.read(1 << 20)
                        if not chunk:
                            break
                        fout.write(chunk)
                h = hashlib.sha256()
                with open(proof_archive_path, "rb") as f:
                    for chunk in iter(lambda: f.read(1 << 20), b""):
                        h.update(chunk)
                proof_sha256 = h.hexdigest()
                proof_gz_bytes = proof_archive_path.stat().st_size
            if cnf_path.exists():
                cnf_path.unlink()
            if lrat_path.exists():
                lrat_path.unlink()
            return {
                "status": "UNSAT",
                "mode": "single",
                "q": q,
                "rank": rank,
                "concise_dims": list(Tc.dims),
                "n_vars": n_vars,
                "n_clauses": n_clauses,
                "wall_sec": round(time.time() - t0, 3),
                "conflicts": res.get("conflicts", 0),
                "lrat_verified": True,
                "lrat_bytes": res.get("lrat_bytes", 0),
                "proof_gz_bytes": proof_gz_bytes,
                "proof_sha256": proof_sha256,
            }

        # Single-shot timed out: clean temp files before cube-and-conquer
        if cnf_path.exists():
            cnf_path.unlink()
        if lrat_path.exists():
            lrat_path.unlink()
        single_info = {"single_timeout_sec": single_timeout_sec, "n_vars": n_vars, "n_clauses": n_clauses, "single_conflicts": res.get("conflicts", 0)}
    else:
        single_info = {}

    if not use_orbits:
        return {
            "status": "TIMEOUT",
            "mode": "single",
            "q": q,
            "rank": rank,
            "concise_dims": list(Tc.dims),
            "wall_sec": round(time.time() - t0, 3),
            **single_info,
        }

    # Check if mode-A orbit enumeration is tractable (|P(F_q^{dA})| <= 2048)
    n_proj_vecs = (q ** dA - 1) // (q - 1)
    if n_proj_vecs > 2048:
        return {
            "status": "TIMEOUT",
            "mode": "single_too_many_vecs_for_orbits",
            "q": q,
            "rank": rank,
            "concise_dims": list(Tc.dims),
            "n_proj_vecs_A": n_proj_vecs,
            "wall_sec": round(time.time() - t0, 3),
            **single_info,
        }

    # Verified Aut(T) orbit splitting!
    gens = build_verified_aut_generators(op, n, q, Tc, lifts, mode_perm)
    orbits = compute_modeA_orbits(dA, q, gens)
    n_branches = len(orbits)
    if n_branches > 128:
        return {
            "status": "TIMEOUT",
            "mode": f"single_too_many_orbits({n_branches})",
            "q": q,
            "rank": rank,
            "concise_dims": list(Tc.dims),
            "n_aut_gens": len(gens),
            "n_orbits": n_branches,
            "wall_sec": round(time.time() - t0, 3),
            **single_info,
        }

    # Build branch tasks (forbidding all earlier orbits in cols 1..rank-1!)
    tasks = []
    forbidden_so_far: List[Tuple[int, ...]] = []
    b_dir = work_dir / "branches"
    b_dir.mkdir(parents=True, exist_ok=True)
    for b_id, (rep, orb_vecs) in enumerate(orbits):
        tasks.append((
            b_id,
            Tc.dims,
            dict(Tc.entries),
            Tc.name,
            q,
            rank,
            assume_minimal,
            rep,
            list(forbidden_so_far),
            mode_perm,
            str(b_dir),
            branch_timeout_sec,
            False,  # clean each branch file right after lrat-check to avoid inode bloat
        ))
        forbidden_so_far.extend(orb_vecs)

    # Dispatch across CPU cores
    branch_results = []
    sat_witness = None
    any_timeout = False
    with ProcessPoolExecutor(max_workers=min(max_workers, len(tasks))) as ex:
        futs = {ex.submit(_solve_branch_worker, t): t[0] for t in tasks}
        for fut in as_completed(futs):
            bres = fut.result()
            branch_results.append(bres)
            if bres["status"] == "SAT":
                sat_witness = bres
                # Cancel pending branches
                for f2 in futs:
                    f2.cancel()
                break
            elif bres["status"] != "UNSAT":
                any_timeout = True

    if sat_witness is not None:
        factors_orig = lift_factors(sat_witness["factors_c"], lifts, q)
        assert verify_decomposition(T, factors_orig, q), "Cube-and-Conquer SAT witness FAILED on original T!"
        return {
            "status": "SAT",
            "mode": f"orbit_cc({n_branches}_orbits,{len(gens)}_gens)",
            "q": q,
            "rank": rank,
            "concise_dims": list(Tc.dims),
            "n_vars": sat_witness["n_vars"],
            "n_clauses": sat_witness["n_clauses"],
            "wall_sec": round(time.time() - t0, 3),
            "conflicts": sum(b.get("conflicts", 0) for b in branch_results),
            "verified_witness": True,
            "factors_orig": factors_orig,
        }

    if not any_timeout and len(branch_results) == n_branches:
        assert all(b.get("lrat_verified") for b in branch_results)
        return {
            "status": "UNSAT",
            "mode": f"orbit_cc({n_branches}_orbits,{len(gens)}_gens)",
            "q": q,
            "rank": rank,
            "concise_dims": list(Tc.dims),
            "n_aut_gens": len(gens),
            "n_orbits": n_branches,
            "n_vars": branch_results[0]["n_vars"],
            "n_clauses": branch_results[0]["n_clauses"],
            "wall_sec": round(time.time() - t0, 3),
            "total_lrat_bytes": sum(b.get("lrat_bytes", 0) for b in branch_results),
            "conflicts": sum(b.get("conflicts", 0) for b in branch_results),
            "lrat_verified": True,
        }

    n_unsat = sum(1 for b in branch_results if b["status"] == "UNSAT")
    return {
        "status": "TIMEOUT",
        "mode": f"orbit_cc({n_unsat}/{n_branches}_unsat,{len(gens)}_gens)",
        "q": q,
        "rank": rank,
        "concise_dims": list(Tc.dims),
        "n_aut_gens": len(gens),
        "n_orbits": n_branches,
        "n_branches_unsat": n_unsat,
        "wall_sec": round(time.time() - t0, 3),
        "conflicts": sum(b.get("conflicts", 0) for b in branch_results),
        **single_info,
    }
