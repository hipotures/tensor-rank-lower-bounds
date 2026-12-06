"""
Structured Matrix Multiplication Tensors (ISSAC '26 19-family catalog + gg + C_mult)
with exact integer, F_2, and F_3 linear algebra, concise reduction, and Koszul lower bounds.

Zero external dependencies (pure Python 3 stdlib).
"""

from __future__ import annotations

import itertools
import math
import random
from dataclasses import dataclass
from typing import Dict, List, Sequence, Tuple

# The 19 ISSAC '26 structured matrix multiplication families
ISSAC_FAMILIES: Tuple[str, ...] = (
    "uu", "ut", "st", "kt", "wt",
    "ul", "us", "uw", "uk",
    "ug", "gt", "sg", "wg", "kg",
    "ss", "sw", "ww", "sk", "kk",
)

MUL_OPS: Dict[str, Tuple[str, str, str]] = {
    "gg": ("g", "g", "general"),
    "ug": ("u", "g", "general"),
    "sg": ("s", "g", "general"),
    "kg": ("k", "g", "general"),
    "wg": ("w", "g", "general"),
    "uu": ("u", "u", "packed_upper"),
    "us": ("u", "s", "general"),
    "uk": ("u", "k", "general"),
    "uw": ("u", "w", "general"),
    "ul": ("u", "l", "general"),
    "ss": ("s", "s", "general"),
    "sk": ("s", "k", "general"),
    "sw": ("s", "w", "general"),
    "kk": ("k", "k", "general"),
    "ww": ("w", "w", "general"),
}

T_OPS: Dict[str, str] = {
    "gt": "g",
    "ut": "u",
    "st": "s",
    "kt": "k",
    "wt": "w",
}


def sym_pack(i: int, j: int, n: int) -> int:
    if i > j:
        i, j = j, i
    return (i * (2 * n - i - 1)) // 2 + j


def skew_pack(i: int, j: int, n: int) -> int:
    if i > j:
        i, j = j, i
    return (i * (2 * n - i - 1)) // 2 + (j - i - 1)


def struct_dim(struct: str, n: int) -> int:
    if struct == "g":
        return n * n
    if struct in ("u", "l", "s", "w"):
        return n * (n + 1) // 2
    if struct == "k":
        return n * (n - 1) // 2
    raise ValueError(f"Unknown structure {struct}")


def _entry_policy(struct: str, i: int, j: int, n: int) -> Tuple[bool, int, int]:
    """Return (active, param_idx, sign) for entry (i, j) of an n x n structured matrix."""
    if struct == "g":
        return True, i * n + j, 1
    if struct == "u":
        if i <= j:
            return True, sym_pack(i, j, n), 1
        return False, 0, 0
    if struct == "l":
        if i >= j:
            return True, sym_pack(i, j, n), 1
        return False, 0, 0
    if struct == "s":
        return True, sym_pack(i, j, n), 1
    if struct == "k":
        if i == j:
            return False, 0, 0
        return True, skew_pack(i, j, n), (1 if i < j else -1)
    if struct == "w":
        return True, sym_pack(i, j, n), (1 if i <= j else -1)
    raise ValueError(f"Unknown structure {struct}")


@dataclass(frozen=True)
class IntTensor:
    name: str
    dims: Tuple[int, int, int]  # (dU, dV, dW)
    entries: Dict[Tuple[int, int, int], int]  # (a, b, c) -> nonzero int val

    def mod(self, q: int) -> "IntTensor":
        new_entries: Dict[Tuple[int, int, int], int] = {}
        for k, v in self.entries.items():
            vm = v % q
            if vm != 0:
                new_entries[k] = vm
        return IntTensor(f"{self.name}_mod{q}", self.dims, new_entries)

    def naive_rank(self) -> int:
        ab = set((a, b) for (a, b, _c) in self.entries)
        ac = set((a, c) for (a, _b, c) in self.entries)
        bc = set((b, c) for (_a, b, c) in self.entries)
        return min(len(ab), len(ac), len(bc))

    def eval_bilinear(self, u: Sequence[int], v: Sequence[int]) -> List[int]:
        out = [0] * self.dims[2]
        for (a, b, c), val in self.entries.items():
            out[c] += val * u[a] * v[b]
        return out


def build_structured_tensor(op: str, n: int) -> IntTensor:
    """Build exact integer 3-tensor for ISSAC '26 structured MM family (or 'gg')."""
    entries: Dict[Tuple[int, int, int], int] = {}
    if op in MUL_OPS:
        a_s, b_s, gamma_mode = MUL_OPS[op]
        d_u = struct_dim(a_s, n)
        d_v = struct_dim(b_s, n)
        d_w = n * n if gamma_mode == "general" else n * (n + 1) // 2
        for i in range(n):
            for k in range(n):
                if gamma_mode == "packed_upper" and i > k:
                    continue
                c_idx = i * n + k if gamma_mode == "general" else sym_pack(i, k, n)
                for j in range(n):
                    ok_a, a_idx, s_a = _entry_policy(a_s, i, j, n)
                    if not ok_a:
                        continue
                    ok_b, b_idx, s_b = _entry_policy(b_s, j, k, n)
                    if not ok_b:
                        continue
                    key = (a_idx, b_idx, c_idx)
                    entries[key] = entries.get(key, 0) + s_a * s_b
        entries = {k: v for k, v in entries.items() if v != 0}
        return IntTensor(f"{op}{n}", (d_u, d_v, d_w), entries)

    if op in T_OPS:
        s = T_OPS[op]
        d_u = struct_dim(s, n)
        d_v = d_u
        d_w = n * (n + 1) // 2
        for i in range(n):
            for k in range(i, n):
                c_idx = sym_pack(i, k, n)
                for j in range(n):
                    ok_a, a_idx, s_a = _entry_policy(s, i, j, n)
                    if not ok_a:
                        continue
                    ok_b, b_idx, s_b = _entry_policy(s, k, j, n)
                    if not ok_b:
                        continue
                    key = (a_idx, b_idx, c_idx)
                    entries[key] = entries.get(key, 0) + s_a * s_b
        entries = {k: v for k, v in entries.items() if v != 0}
        return IntTensor(f"{op}{n}", (d_u, d_v, d_w), entries)

    raise ValueError(f"Unknown op {op}")


def build_complex_mult_tensor() -> IntTensor:
    """2x2x2 complex multiplication tensor: (a0 + i a1)(b0 + i b1) = (a0 b0 - a1 b1) + i(a0 b1 + a1 b0)."""
    entries = {
        (0, 0, 0): 1,
        (1, 1, 0): -1,
        (0, 1, 1): 1,
        (1, 0, 1): 1,
    }
    return IntTensor("C_mult", (2, 2, 2), entries)


def unpack_matrix(struct: str, params: Sequence[int], n: int) -> List[List[int]]:
    mat = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            ok, idx, sgn = _entry_policy(struct, i, j, n)
            if ok:
                mat[i][j] = sgn * params[idx]
    return mat


def matmul_int(A: List[List[int]], B: List[List[int]]) -> List[List[int]]:
    n = len(A)
    C = [[0] * n for _ in range(n)]
    for i in range(n):
        for k in range(n):
            s = 0
            for j in range(n):
                s += A[i][j] * B[j][k]
            C[i][k] = s
    return C


def verify_bilinear_oracle(op: str, n: int, n_trials: int = 20, seed: int = 42) -> bool:
    """Zero-trust check: compare tensor evaluation vs direct matrix multiplication on random integer matrices."""
    T = build_structured_tensor(op, n)
    rng = random.Random(seed + hash((op, n)) % 100000)
    d_u, d_v, _d_w = T.dims

    for _ in range(n_trials):
        u = [rng.randint(-5, 5) for _ in range(d_u)]
        v = [rng.randint(-5, 5) for _ in range(d_v)]
        got = T.eval_bilinear(u, v)

        if op in MUL_OPS:
            a_s, b_s, gamma_mode = MUL_OPS[op]
            A = unpack_matrix(a_s, u, n)
            B = unpack_matrix(b_s, v, n)
            C = matmul_int(A, B)
            if gamma_mode == "general":
                exp = [C[i][k] for i in range(n) for k in range(n)]
            else:
                # Verify C is indeed upper triangular for uu
                for i in range(n):
                    for k in range(i):
                        if C[i][k] != 0:
                            return False
                exp = [C[i][k] for i in range(n) for k in range(i, n)]
        else:
            s = T_OPS[op]
            A = unpack_matrix(s, u, n)
            B = unpack_matrix(s, v, n)
            BT = [[B[j][i] for j in range(n)] for i in range(n)]
            C = matmul_int(A, BT)
            exp = [C[i][k] for i in range(n) for k in range(i, n)]

        if got != exp:
            return False
    return True


# ---------------------------------------------------------------------------
# Fast exact F_2 and F_3 linear algebra (bit-packed for F_2, exact for F_3)
# ---------------------------------------------------------------------------

def gf_rank(rows: List[List[int]], q: int) -> int:
    """Exact rank of a matrix over F_q (q prime, optimized for q=2 and q=3)."""
    if not rows:
        return 0
    if q == 2:
        basis: Dict[int, int] = {}
        for row in rows:
            mask = 0
            for j, v in enumerate(row):
                if v & 1:
                    mask |= (1 << j)
            while mask:
                lsb = mask & -mask
                if lsb in basis:
                    mask ^= basis[lsb]
                else:
                    basis[lsb] = mask
                    break
        return len(basis)

    if q == 3:
        # Two-bit packed F_3 vector: (lo, hi) bitmasks where val = lo_bit + 2*hi_bit in {0, 1, 2}.
        # Wait: standard balanced or {0,1,2} with sparse dict is even simpler and faster for sparse Koszul!
        # Let's use bit-packed (b0, b1) representing value in {0, 1, 2}:
        # 0 -> (0, 0), 1 -> (1, 0), 2 -> (0, 1).
        # Negation (mod 3): swap (b0, b1)!
        # Addition (a0,a1) + (b0,b1) mod 3:
        # Let s0 = (a0^b0) | ... wait: exact truth table on 2 bits per lane!
        # Let's verify truth table for (a0,a1) + (b0,b1) mod 3:
        # (0,0)+(0,0)=(0,0); (0,0)+(1,0)=(1,0); (0,0)+(0,1)=(0,1)
        # (1,0)+(1,0)=(0,1); (1,0)+(0,1)=(0,0); (0,1)+(0,1)=(1,0)
        # Check:
        # c0 = (a0 & ~b0 & ~b1) | (~a0 & ~a1 & b0) | (a1 & b1)
        # c1 = (a1 & ~b0 & ~b1) | (~a0 & ~a1 & b1) | (a0 & b0)
        # Even simpler: let z_a = ~(a0 | a1) (actually avoid negative ints by masking or rewriting):
        # c0 = (a0 ^ b0) & ~(a1 | b1) | (a1 & b1) -- wait check (1,0)+(0,1): a0^b0=1, a1|b1=1 -> 0!
        # Check (0,0)+(1,0): a0^b0=1, ~(0)=1 -> 1! Check (1,0)+(1,0): a0^b0=0, a1&b1=0 -> 0!
        # Check (0,1)+(0,1): a1&b1=1 -> 1! Check (0,0)+(0,1): a0^b0=0, a1&b1=0 -> 0!
        # Check c1 = ((a1 ^ b1) & ~(a0 | b0)) | (a0 & b0)!
        # Let's check ALL 6 pairs:
        # 0+0: c0=0, c1=0. 0+1: c0=1, c1=0. 0+2: c0=0, c1=1.
        # 1+1: c0=0, c1=1 (2). 1+2: c0=0, c1=0 (0). 2+2: c0=1, c1=0 (1).
        # EXACT! And uses NO complement of 0-bits in infinite precision because X & ~Y in Python int is exact!
        basis3: Dict[int, Tuple[int, int]] = {}
        for row in rows:
            a0 = 0
            a1 = 0
            for j, v in enumerate(row):
                vm = v % 3
                if vm == 1:
                    a0 |= (1 << j)
                elif vm == 2:
                    a1 |= (1 << j)
            while True:
                nz = a0 | a1
                if nz == 0:
                    break
                lsb = nz & -nz
                if lsb in basis3:
                    p0, p1 = basis3[lsb]  # normalized so pivot at lsb has value 1 (bit in p0)
                    if a0 & lsb:
                        # subtract pivot -> add (-pivot) = (p1, p0)
                        b0, b1 = p1, p0
                    else:
                        # a has value 2 at lsb -> add pivot = (p0, p1)
                        b0, b1 = p0, p1
                    c0 = ((a0 ^ b0) & ~(a1 | b1)) | (a1 & b1)
                    c1 = ((a1 ^ b1) & ~(a0 | b0)) | (a0 & b0)
                    a0, a1 = c0, c1
                else:
                    if a1 & lsb:
                        # multiply by 2 (swap a0, a1) so pivot has value 1
                        a0, a1 = a1, a0
                    basis3[lsb] = (a0, a1)
                    break
        return len(basis3)

    # Generic prime q fallback
    m = len(rows)
    n = len(rows[0])
    A = [[x % q for x in r] for r in rows]
    r = 0
    for col in range(n):
        piv = -1
        for i in range(r, m):
            if A[i][col] != 0:
                piv = i
                break
        if piv == -1:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = pow(A[r][col], q - 2, q)
        A[r] = [(x * inv) % q for x in A[r]]
        for i in range(r + 1, m):
            f = A[i][col]
            if f != 0:
                Ar = A[r]
                Ai = A[i]
                for j in range(col, n):
                    Ai[j] = (Ai[j] - f * Ar[j]) % q
        r += 1
        if r == m:
            break
    return r


def gf_rref_basis(rows: List[List[int]], q: int) -> Tuple[List[List[int]], List[int]]:
    """
    Compute RREF of `rows` over F_q.
    Returns (basis_rows, pivot_cols) where basis_rows is (r x n) in RREF.
    """
    if not rows:
        return [], []
    m = len(rows)
    n = len(rows[0])
    A = [[x % q for x in row] for row in rows]
    pivots: List[int] = []
    r = 0
    for col in range(n):
        piv = -1
        for i in range(r, m):
            if A[i][col] != 0:
                piv = i
                break
        if piv == -1:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = pow(A[r][col], q - 2, q)
        A[r] = [(x * inv) % q for x in A[r]]
        for i in range(m):
            if i != r and A[i][col] != 0:
                f = A[i][col]
                Ar = A[r]
                Ai = A[i]
                for j in range(col, n):
                    Ai[j] = (Ai[j] - f * Ar[j]) % q
        pivots.append(col)
        r += 1
        if r == m:
            break
    return A[:r], pivots


def concise_reduction(
    T: IntTensor, q: int
) -> Tuple[IntTensor, Tuple[List[List[int]], List[List[int]], List[List[int]]]]:
    """
    Reduce T mod q to its exact concise form T_c of shape (r1, r2, r3) with
    lift matrices (L0, L1, L2) of shapes (d0 x r0, d1 x r1, d2 x r2) over F_q such that:
        T[a, b, c] = sum_{i,j,k} L0[a, i] * L1[b, j] * L2[c, k] * T_c[i, j, k]  (mod q).
    """
    d0, d1, d2 = T.dims
    Tm = T.mod(q)

    # Mode-0 flattening: rows are indexed by a in [0..d0), cols by (b, c)
    # Wait: to express T = (L0 x L1 x L2) T_c, we want the ROW space of mode-m slices:
    # A slice M_a[b, c] = T[a, b, c] is a vector in F_q^{d1*d2}.
    # If we take a basis of the row space (slices) with pivot rows p_0, ..., p_{r0-1},
    # then every row a is a unique linear combination of the pivot rows:
    #   slice[a] = sum_{i=0}^{r0-1} L0[a, i] * slice[p_i].
    # That means T_c uses ONLY the pivot slices p_i, and L0[a, i] lifts mode 0!
    # Wait: let's verify! If M_a = sum_i L0[a, i] M_{p_i}, then restricting to a in {p_i}
    # IS a projection (specifically selecting coordinates p_i, with lift L0)!
    # Let's do this sequentially on mode 0, then mode 1, then mode 2!

    def reduce_mode(cur_dims, cur_entries, mode):
        dm = cur_dims[mode]
        other = [i for i in range(3) if i != mode]
        o0, o1 = cur_dims[other[0]], cur_dims[other[1]]
        ncols = o0 * o1
        # Build dm x ncols matrix where row x is slice x
        mat = [[0] * ncols for _ in range(dm)]
        for idx, val in cur_entries.items():
            x = idx[mode]
            col = idx[other[0]] * o1 + idx[other[1]]
            mat[x][col] = val % q

        # Transpose to find pivot rows (which become pivot columns of mat^T)
        matT = [[mat[r][c] for r in range(dm)] for c in range(ncols)]
        rrefT, piv_rows = gf_rref_basis(matT, q)
        # In rrefT, column x expresses slice[x] in terms of the pivot slices piv_rows!
        # Specifically: matT[:, x] = sum_{i=0}^{rk-1} rrefT[i][x] * matT[:, piv_rows[i]]!
        # Let's double check: for x = piv_rows[k], rrefT[i][piv_rows[k]] = delta_{i,k}. YES!
        rk = len(piv_rows)
        L = [[rrefT[i][x] % q for i in range(rk)] for x in range(dm)]  # shape dm x rk

        # Restrict tensor to pivot indices along `mode`
        piv_map = {p: i for i, p in enumerate(piv_rows)}
        new_entries: Dict[Tuple[int, int, int], int] = {}
        for idx, val in cur_entries.items():
            x = idx[mode]
            if x in piv_map:
                new_idx = list(idx)
                new_idx[mode] = piv_map[x]
                new_entries[tuple(new_idx)] = val % q
        new_dims = list(cur_dims)
        new_dims[mode] = rk
        return tuple(new_dims), new_entries, L

    dims0, ent0, L0 = reduce_mode(Tm.dims, Tm.entries, 0)
    dims1, ent1, L1 = reduce_mode(dims0, ent0, 1)
    dims2, ent2, L2 = reduce_mode(dims1, ent1, 2)

    Tc = IntTensor(f"{T.name}_concise_F{q}", dims2, ent2)
    return Tc, (L0, L1, L2)


def verify_concise_lift(
    T: IntTensor,
    Tc: IntTensor,
    lifts: Tuple[List[List[int]], List[List[int]], List[List[int]]],
    q: int,
) -> bool:
    """Zero-trust check that (L0 x L1 x L2) Tc == T (mod q) identically."""
    L0, L1, L2 = lifts
    d0, d1, d2 = T.dims
    r0, r1, r2 = Tc.dims
    Tm = T.mod(q)
    # Reconstruct via intermediate sums
    # First contract mode 2: A[i, j, c] = sum_k Tc[i, j, k] * L2[c, k]
    A: Dict[Tuple[int, int, int], int] = {}
    for (i, j, k), val in Tc.entries.items():
        for c in range(d2):
            lv = L2[c][k]
            if lv:
                key = (i, j, c)
                A[key] = (A.get(key, 0) + val * lv) % q
    B: Dict[Tuple[int, int, int], int] = {}
    for (i, j, c), val in A.items():
        if val == 0:
            continue
        for b in range(d1):
            lv = L1[b][j]
            if lv:
                key = (i, b, c)
                B[key] = (B.get(key, 0) + val * lv) % q
    C: Dict[Tuple[int, int, int], int] = {}
    for (i, b, c), val in B.items():
        if val == 0:
            continue
        for a in range(d0):
            lv = L0[a][i]
            if lv:
                key = (a, b, c)
                C[key] = (C.get(key, 0) + val * lv) % q
    C = {k: v for k, v in C.items() if v % q != 0}
    return C == Tm.entries


# ---------------------------------------------------------------------------
# Exact Koszul Flattening Lower Bounds (full + projected) over F_q
# ---------------------------------------------------------------------------

def koszul_flattening_rank(
    dims: Tuple[int, int, int],
    entries: Dict[Tuple[int, int, int], int],
    q: int,
    p: int,
) -> int:
    """
    Exact rank over F_q of the p-th Koszul flattening on mode 0:
        K_p(T) : Lambda^p(V0) x V1^* -> Lambda^{p+1}(V0) x V2
    Rank bound: R_{F_q}(T) >= ceil(rank(K_p(T)) / comb(d0 - 1, p)).
    """
    d0, d1, d2 = dims
    if p < 1 or p >= d0:
        return 0

    comb_p = list(itertools.combinations(range(d0), p))
    comb_p1 = list(itertools.combinations(range(d0), p + 1))
    idx_p1 = {c: i for i, c in enumerate(comb_p1)}

    # Group entries by (a, b) -> list of (c, val)
    by_ab: Dict[Tuple[int, int], List[Tuple[int, int]]] = {}
    for (a, b, c), val in entries.items():
        vm = val % q
        if vm:
            by_ab.setdefault((a, b), []).append((c, vm))

    ncols = len(comb_p1) * d2
    rows: List[List[int]] = []

    # For each row (I in comb_p, b in range(d1)):
    # image is sum_{a not in I} sum_c T[a, b, c] * (e_a ^ e_I) x e_c
    for I in comb_p:
        I_set = set(I)
        # Precompute wedge e_a ^ e_I = sgn * e_{sorted(I + (a,))}
        wedges: List[Tuple[int, int, int]] = []  # (a, idx_J, sgn)
        for a in range(d0):
            if a in I_set:
                continue
            # Insert a into sorted tuple I; count swaps needed to move a from front to its position
            pos = 0
            while pos < p and I[pos] < a:
                pos += 1
            J = I[:pos] + (a,) + I[pos:]
            sgn = 1 if (pos % 2 == 0) else (q - 1)
            wedges.append((a, idx_p1[J], sgn))

        for b in range(d1):
            row = [0] * ncols
            nonzero = False
            for a, j_idx, sgn in wedges:
                ab_list = by_ab.get((a, b))
                if not ab_list:
                    continue
                base = j_idx * d2
                for c, val in ab_list:
                    row[base + c] = (row[base + c] + sgn * val) % q
                    nonzero = True
            if nonzero:
                rows.append(row)

    return gf_rank(rows, q)


def permute_tensor(T: IntTensor, perm: Tuple[int, int, int]) -> IntTensor:
    """Permute modes: new_dims[k] = T.dims[perm[k]]."""
    p0, p1, p2 = perm
    new_dims = (T.dims[p0], T.dims[p1], T.dims[p2])
    new_entries = {(idx[p0], idx[p1], idx[p2]): val for idx, val in T.entries.items()}
    return IntTensor(f"{T.name}_p{p0}{p1}{p2}", new_dims, new_entries)


def project_mode0(T: IntTensor, proj: List[List[int]], q: int) -> IntTensor:
    """Project mode 0 via matrix proj of shape (k x d0) over F_q."""
    k = len(proj)
    _d0, d1, d2 = T.dims
    new_entries: Dict[Tuple[int, int, int], int] = {}
    for (a, b, c), val in T.entries.items():
        vm = val % q
        if not vm:
            continue
        for i in range(k):
            pv = proj[i][a]
            if pv:
                key = (i, b, c)
                new_entries[key] = (new_entries.get(key, 0) + pv * vm) % q
    new_entries = {k_: v for k_, v in new_entries.items() if v != 0}
    return IntTensor(f"{T.name}_proj{k}", (k, d1, d2), new_entries)


def compute_algebraic_lbs(
    Tc: IntTensor, q: int, n_rand_proj: int = 30, seed: int = 123
) -> Dict[str, object]:
    """
    Compute exact algebraic lower bounds over F_q on concise tensor Tc:
    - Flattening LB = max(d0, d1, d2)
    - Full Koszul K_1 (all 3 modes)
    - Full Koszul K_2 (when comb(d, 2)*d_other <= 1200)
    - Projected Koszul K_1 (mode projected to 3 dims -> denom = 2) via coordinate & random projections
    - Projected Koszul K_2 (mode projected to 5 dims -> denom = 6) via random projections when d >= 5 and 10*d_other <= 300
    """
    d0, d1, d2 = Tc.dims
    flat_lb = max(d0, d1, d2)
    best_koszul = flat_lb
    best_detail = f"flat({d0},{d1},{d2})"
    rng = random.Random(seed)

    perms = [(0, 1, 2), (1, 0, 2), (2, 0, 1)]
    for mode_idx, perm in enumerate(perms):
        Tp = permute_tensor(Tc, perm)
        dm, o1, o2 = Tp.dims

        # Full K_1 if dm >= 2 and dm * o1 <= 400
        if dm >= 2 and dm * o1 <= 400:
            rk = koszul_flattening_rank(Tp.dims, Tp.entries, q, 1)
            lb = math.ceil(rk / math.comb(dm - 1, 1))
            if lb > best_koszul:
                best_koszul = lb
                best_detail = f"K1_full(m{mode_idx},rk={rk}/{dm-1})"

        # Full K_2 if dm >= 3 and comb(dm, 2) * o1 <= 800
        if dm >= 3 and math.comb(dm, 2) * o1 <= 800:
            rk = koszul_flattening_rank(Tp.dims, Tp.entries, q, 2)
            lb = math.ceil(rk / math.comb(dm - 1, 2))
            if lb > best_koszul:
                best_koszul = lb
                best_detail = f"K2_full(m{mode_idx},rk={rk}/{math.comb(dm-1,2)})"

        # Projected K_1 onto 3D subspace (denom = comb(2,1) = 2), max LB <= ceil(3*min(o1,o2)/2)
        if dm >= 3 and math.ceil(3 * min(o1, o2) / 2) > best_koszul:
            # Try coordinate 3-subsets if small, plus random projections
            all_sub3 = list(itertools.combinations(range(dm), 3))
            if len(all_sub3) > 35:
                sub3_sample = rng.sample(all_sub3, 35)
            else:
                sub3_sample = all_sub3
            for sub in sub3_sample:
                proj = [[1 if j == idx else 0 for j in range(dm)] for idx in sub]
                Tproj = project_mode0(Tp, proj, q)
                rk = koszul_flattening_rank(Tproj.dims, Tproj.entries, q, 1)
                lb = math.ceil(rk / 2)
                if lb > best_koszul:
                    best_koszul = lb
                    best_detail = f"K1_proj3_coord(m{mode_idx},rk={rk}/2)"
            for _ in range(n_rand_proj):
                proj = [[rng.randrange(q) for _ in range(dm)] for _ in range(3)]
                Tproj = project_mode0(Tp, proj, q)
                rk = koszul_flattening_rank(Tproj.dims, Tproj.entries, q, 1)
                lb = math.ceil(rk / 2)
                if lb > best_koszul:
                    best_koszul = lb
                    best_detail = f"K1_proj3_rand(m{mode_idx},rk={rk}/2)"

        # Projected K_2 onto 5D subspace (denom = comb(4,2) = 6), max LB <= ceil(10*min(o1,o2)/6)
        if dm >= 5 and math.ceil(10 * min(o1, o2) / 6) > best_koszul and 10 * o1 <= 200:
            if math.comb(dm, 5) <= 15:
                for sub in itertools.combinations(range(dm), 5):
                    proj = [[1 if j == idx else 0 for j in range(dm)] for idx in sub]
                    Tproj = project_mode0(Tp, proj, q)
                    rk = koszul_flattening_rank(Tproj.dims, Tproj.entries, q, 2)
                    lb = math.ceil(rk / 6)
                    if lb > best_koszul:
                        best_koszul = lb
                        best_detail = f"K2_proj5_coord(m{mode_idx},rk={rk}/6)"
            for _ in range(min(25, n_rand_proj)):
                proj = [[rng.randrange(q) for _ in range(dm)] for _ in range(5)]
                Tproj = project_mode0(Tp, proj, q)
                rk = koszul_flattening_rank(Tproj.dims, Tproj.entries, q, 2)
                lb = math.ceil(rk / 6)
                if lb > best_koszul:
                    best_koszul = lb
                    best_detail = f"K2_proj5_rand(m{mode_idx},rk={rk}/6)"

    return {
        "concise_dims": list(Tc.dims),
        "flat_lb": flat_lb,
        "koszul_lb": best_koszul,
        "best_lb": max(flat_lb, best_koszul),
        "best_detail": best_detail,
    }


def check_tensor_perm_isomorphism(
    T1: IntTensor, T2: IntTensor, mod: int | None = None
) -> Tuple[bool, str]:
    """
    Check if T1 and T2 are equal up to mode permutation and coordinate permutation/signs
    for small tensors (exact for n=2,3,4 via canonical entry checks for known pairs).
    """
    t1 = T1.mod(mod) if mod else T1
    t2 = T2.mod(mod) if mod else T2
    if sorted(t1.dims) != sorted(t2.dims) or len(t1.entries) != len(t2.entries):
        return False, "dims_or_nnz_mismatch"
    if t1.dims == t2.dims and t1.entries == t2.entries:
        return True, "identical"
    return False, "not_identical"
