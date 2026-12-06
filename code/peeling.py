"""
Verified Zero-Garbage Corner Peeling (Winograd Substitution Lemma) + Base-Core Isomorphism
Recognition + Peeled Koszul Lower-Bound Engine over F_q (q prime).

Mathematical Theorem (holds over EVERY field F):
Suppose in 3-tensor T in F^{d0 x d1 x d2}, there exist distinct modes (m_x, m_y), third mode m_z,
coordinate x in [0..d_{m_x}), and nonempty subset S_y subset [0..d_{m_y}) such that:
  (1) Every y in S_y appears in T ONLY multiplied by x: T[x', y, z] = 0 for all x' != x, all z.
  (2) Matrix V[s, z] = T[x, y_s, z] has rank r_0 = rank_F(V).
Then unconditionally:
  R_F(T) >= r_0 + R_F(T|_{x=0}).
Moreover, if T[x, y', z] = 0 for all y' not in S_y (a LOSSLESS peel), then T = (e_x x V) + T|_{x=0},
giving EXACT EQUALITY:
  R_F(T) == r_0 + R_F(T|_{x=0}),
and any rank-r' decomposition of T|_{x=0} lifts cleanly to a rank-(r' + r_0) decomposition of T!
"""

from __future__ import annotations

import itertools
from dataclasses import dataclass
from typing import Dict, List, Optional, Sequence, Tuple

from structured_tensors import (
    IntTensor,
    compute_algebraic_lbs,
    concise_reduction,
    gf_rank,
    gf_rref_basis,
    permute_tensor,
)


@dataclass(frozen=True)
class PeelStepCert:
    mode_x: int
    idx_x: int
    mode_y: int
    idxs_y: Tuple[int, ...]
    mode_z: int
    rank_r0: int
    is_lossless: bool
    q: int


def build_rect_matmul_tensor(n1: int, n2: int, n3: int) -> IntTensor:
    """Build exact <n1, n2, n3> general rectangular matrix multiplication tensor."""
    entries: Dict[Tuple[int, int, int], int] = {}
    for i in range(n1):
        for j in range(n2):
            for k in range(n3):
                a = i * n2 + j
                b = j * n3 + k
                c = i * n3 + k
                entries[(a, b, c)] = 1
    return IntTensor(f"mm_{n1}_{n2}_{n3}", (n1 * n2, n2 * n3, n1 * n3), entries)


def verify_peel_step(T: IntTensor, cert: PeelStepCert) -> bool:
    """Zero-trust independent verification of a single corner peel step directly on T."""
    q = cert.q
    Tm = T.mod(q)
    mx, my, mz = cert.mode_x, cert.mode_y, cert.mode_z
    assert len({mx, my, mz}) == 3 and {mx, my, mz} == {0, 1, 2}
    sy_set = set(cert.idxs_y)
    if not sy_set:
        return False

    # Condition (1): every y in S_y has ZERO entries with coord[mx] != idx_x
    seen_y_with_x = set()
    for idx, val in Tm.entries.items():
        if val % q == 0:
            continue
        if idx[my] in sy_set:
            if idx[mx] != cert.idx_x:
                return False
            seen_y_with_x.add(idx[my])
        elif cert.is_lossless and idx[mx] == cert.idx_x:
            # Lossless requires x to have NO entries outside S_y
            return False

    if seen_y_with_x != sy_set:
        return False

    # Condition (2): verify exact rank r_0 of V[s, z] = T[x, y_s, z] over F_q
    dz = Tm.dims[mz]
    y_to_row = {y: i for i, y in enumerate(cert.idxs_y)}
    V = [[0] * dz for _ in range(len(cert.idxs_y))]
    for idx, val in Tm.entries.items():
        if idx[mx] == cert.idx_x and idx[my] in y_to_row:
            V[y_to_row[idx[my]]][idx[mz]] = val % q
    rk = gf_rank(V, q)
    return rk == cert.rank_r0 and rk > 0


def apply_peel_step(T: IntTensor, cert: PeelStepCert) -> IntTensor:
    """Return T|_{x=0} (mod q) with coordinate x removed (keeping indices intact or compacted? Keep intact, concise later)."""
    q = cert.q
    Tm = T.mod(q)
    mx = cert.mode_x
    new_entries = {idx: val for idx, val in Tm.entries.items() if idx[mx] != cert.idx_x}
    return IntTensor(f"{T.name}_p", Tm.dims, new_entries)


def extract_lossless_block_factors(
    T: IntTensor, cert: PeelStepCert
) -> Tuple[List[List[int]], List[List[int]], List[List[int]]]:
    """
    For a verified LOSSLESS peel step, compute the exact `r_0` rank-1 terms
    (U_blk, V_blk, W_blk) of shapes (d0 x r0, d1 x r0, d2 x r0) over F_q
    reconstructing the peeled block T|_{coord[mx] == idx_x} identically.
    """
    assert cert.is_lossless and verify_peel_step(T, cert)
    q = cert.q
    Tm = T.mod(q)
    mx, my, mz = cert.mode_x, cert.mode_y, cert.mode_z
    dz = Tm.dims[mz]
    y_list = list(cert.idxs_y)
    y_to_row = {y: i for i, y in enumerate(y_list)}

    # Build V (|S_y| x dz)
    V = [[0] * dz for _ in range(len(y_list))]
    for idx, val in Tm.entries.items():
        if idx[mx] == cert.idx_x and idx[my] in y_to_row:
            V[y_to_row[idx[my]]][idx[mz]] = val % q

    # Express V = L * R where R is r_0 x dz (RREF basis rows of V) and L is |S_y| x r_0
    # Wait: RREF of V gives basis rows R (r_0 x dz) with pivot columns piv_z.
    # For each row s of V, V[s, :] = sum_{m=0}^{r0-1} V[s, piv_z[m]] * R[m, :]!
    # Let's verify that! Since R[m, piv_z[j]] = delta_{m,j}, evaluating at col piv_z[j] gives V[s, piv_z[j]]!
    R_rows, piv_z = gf_rref_basis(V, q)
    r0 = len(R_rows)
    assert r0 == cert.rank_r0

    mats = [
        [[0] * r0 for _ in range(Tm.dims[0])],
        [[0] * r0 for _ in range(Tm.dims[1])],
        [[0] * r0 for _ in range(Tm.dims[2])],
    ]
    for m in range(r0):
        mats[mx][cert.idx_x][m] = 1
        for s, y in enumerate(y_list):
            mats[my][y][m] = V[s][piv_z[m]] % q
        for z in range(dz):
            mats[mz][z][m] = R_rows[m][z] % q

    # Zero-trust check: reconstructed block equals T|_{coord[mx] == idx_x}
    U, Vm, W = mats[0], mats[1], mats[2]
    for a in range(Tm.dims[0]):
        for b in range(Tm.dims[1]):
            for c in range(Tm.dims[2]):
                s = sum(U[a][m] * Vm[b][m] * W[c][m] for m in range(r0)) % q
                exp = Tm.entries.get((a, b, c), 0) if (a, b, c)[mx] == cert.idx_x else 0
                assert s == exp, f"Lossless block factor mismatch at {(a,b,c)}: got {s}, exp {exp}"

    return U, Vm, W


def find_corner_peels(T: IntTensor, q: int, lossless_only: bool = True) -> List[PeelStepCert]:
    """Find all valid corner peels on T mod q."""
    Tm = T.mod(q)
    d0, d1, d2 = Tm.dims
    peels: List[PeelStepCert] = []

    for mx in range(3):
        for my in range(3):
            if my == mx:
                continue
            mz = 3 - mx - my
            # For each y in [0..d_{my}), collect the set of x values it interacts with
            y_xs: Dict[int, set] = {}
            x_ys: Dict[int, set] = {}
            for idx, val in Tm.entries.items():
                if val % q == 0:
                    continue
                x = idx[mx]
                y = idx[my]
                y_xs.setdefault(y, set()).add(x)
                x_ys.setdefault(x, set()).add(y)

            # Group y's that interact with ONLY a single x
            solo_y_by_x: Dict[int, List[int]] = {}
            for y, xs in y_xs.items():
                if len(xs) == 1:
                    x = next(iter(xs))
                    solo_y_by_x.setdefault(x, []).append(y)

            for x, ys in sorted(solo_y_by_x.items()):
                ys_sorted = tuple(sorted(ys))
                is_lossless = (set(ys_sorted) == x_ys.get(x, set()))
                if lossless_only and not is_lossless:
                    continue
                # Compute rank of V[s, z]
                dz = Tm.dims[mz]
                y_to_row = {y: i for i, y in enumerate(ys_sorted)}
                V = [[0] * dz for _ in range(len(ys_sorted))]
                for idx, val in Tm.entries.items():
                    if idx[mx] == x and idx[my] in y_to_row:
                        V[y_to_row[idx[my]]][idx[mz]] = val % q
                r0 = gf_rank(V, q)
                if r0 > 0:
                    cert = PeelStepCert(
                        mode_x=mx, idx_x=x, mode_y=my, idxs_y=ys_sorted,
                        mode_z=mz, rank_r0=r0, is_lossless=is_lossless, q=q,
                    )
                    assert verify_peel_step(Tm, cert)
                    peels.append(cert)
    return peels


def recursive_lossless_peel(
    T: IntTensor, q: int
) -> Tuple[IntTensor, int, List[PeelStepCert], List[Tuple[List[List[int]], List[List[int]], List[List[int]]]]]:
    """
    Exhaustively apply verified LOSSLESS corner peels to T mod q until no lossless peel remains.
    Returns:
      - T_rem: remaining tensor on the SAME ambient coordinates (before concise reduction)
      - total_peel_cost: sum of r_0 across all lossless peel steps
      - certs: list of verified PeelStepCerts
      - peeled_blocks: exact rank-r0 factor blocks for lossless lifting back to T!
    """
    cur = T.mod(q)
    total_cost = 0
    certs: List[PeelStepCert] = []
    blocks = []

    while True:
        peels = find_corner_peels(cur, q, lossless_only=True)
        if not peels:
            break
        # Deterministic canonical pick: largest rank_r0 first, then canonical mode/idx
        peels.sort(key=lambda c: (-c.rank_r0, c.mode_x, c.idx_x, c.mode_y))
        best = peels[0]
        assert verify_peel_step(cur, best)
        blk = extract_lossless_block_factors(cur, best)
        blocks.append(blk)
        certs.append(best)
        total_cost += best.rank_r0
        cur = apply_peel_step(cur, best)

    return cur, total_cost, certs, blocks


def lift_peeled_core_witness(
    T_orig: IntTensor,
    core_factors_concise: Tuple[List[List[int]], List[List[int]], List[List[int]]],
    core_lifts: Tuple[List[List[int]], List[List[int]], List[List[int]]],
    peeled_blocks: List[Tuple[List[List[int]], List[List[int]], List[List[int]]]],
    q: int,
) -> Tuple[List[List[int]], List[List[int]], List[List[int]]]:
    """
    Lift a rank-r' decomposition of the concise lossless-peeled core back to a full
    rank-(r' + peel_cost) decomposition of T_orig, and zero-trust verify identically mod q.
    """
    # First lift concise core factors to ambient coordinates of T_rem (= ambient coords of T_orig)
    core_amb = []
    for M, L in zip(core_factors_concise, core_lifts):
        d_amb = len(L)
        r_c = len(M)
        rk = len(M[0]) if r_c > 0 else 0
        res = [[0] * rk for _ in range(d_amb)]
        for i in range(d_amb):
            for m in range(rk):
                res[i][m] = sum(L[i][j] * M[j][m] for j in range(r_c)) % q
        core_amb.append(res)

    # Concatenate all peeled blocks + core_amb
    U = [list(row) for row in core_amb[0]]
    V = [list(row) for row in core_amb[1]]
    W = [list(row) for row in core_amb[2]]
    for (Ub, Vb, Wb) in peeled_blocks:
        for i in range(len(U)):
            U[i].extend(Ub[i])
        for i in range(len(V)):
            V[i].extend(Vb[i])
        for i in range(len(W)):
            W[i].extend(Wb[i])

    # Zero-trust verification on T_orig
    d0, d1, d2 = T_orig.dims
    rk_tot = len(U[0]) if d0 > 0 else 0
    Tm = T_orig.mod(q)
    for a in range(d0):
        for b in range(d1):
            for c in range(d2):
                s = sum(U[a][m] * V[b][m] * W[c][m] for m in range(rk_tot)) % q
                assert s == Tm.entries.get((a, b, c), 0), (
                    f"Lifted peeled witness mismatch at {(a,b,c)}: got {s}, exp {Tm.entries.get((a,b,c),0)}"
                )
    return U, V, W


# ---------------------------------------------------------------------------
# Exact Base-Core Isomorphism Recognition (Zero-Trust Monomial Isomorphism)
# ---------------------------------------------------------------------------

def _verify_monomial_iso(
    T1: IntTensor,
    T2: IntTensor,
    mode_perm: Tuple[int, int, int],
    p0: Sequence[int],
    p1: Sequence[int],
    p2: Sequence[int],
    q: int,
) -> bool:
    """Verify permute_tensor(T1, mode_perm) mapped by coord perms (p0,p1,p2) == T2 (mod q) up to +1."""
    Tp = permute_tensor(T1.mod(q), mode_perm)
    T2m = T2.mod(q)
    if Tp.dims != T2m.dims or len(Tp.entries) != len(T2m.entries):
        return False
    mapped = {(p0[a], p1[b], p2[c]): val for (a, b, c), val in Tp.entries.items()}
    return mapped == T2m.entries


def find_coord_perm_iso(T1: IntTensor, T2: IntTensor, q: int) -> Optional[Dict[str, object]]:
    """
    Zero-trust backtracking search for an exact mode + coordinate permutation isomorphism
    from T1 to T2 over F_q (for small canonical cores like <2,2,2> and <2,2,3>).
    """
    T1m = T1.mod(q)
    T2m = T2.mod(q)
    if sorted(T1m.dims) != sorted(T2m.dims) or len(T1m.entries) != len(T2m.entries):
        return None
    if max(T1m.dims) > 8:
        return None

    for mperm in itertools.permutations(range(3)):
        Tp = permute_tensor(T1m, mperm)
        if Tp.dims != T2m.dims:
            continue
        d0, d1, d2 = Tp.dims

        # Quick degree-signature check per mode
        def degs(T, mode):
            cnt = [0] * T.dims[mode]
            for idx in T.entries:
                cnt[idx[mode]] += 1
            return cnt

        if any(sorted(degs(Tp, m)) != sorted(degs(T2m, m)) for m in range(3)):
            continue

        # Build adjacency sets for fast pruning
        # Assign mode 0 first, then mode 1, then mode 2 (dims <= 6)
        adj1_0 = {a: [(b, c, v) for (a2, b, c), v in Tp.entries.items() if a2 == a] for a in range(d0)}
        adj2_01 = {}
        for (a, b, c), v in T2m.entries.items():
            adj2_01.setdefault((a, b), []).append((c, v))
        adj2_by_a = {a: set() for a in range(d0)}
        adj2_by_b = {b: set() for b in range(d1)}
        for (a, b, c) in T2m.entries:
            adj2_by_a[a].add(b)
            adj2_by_b[b].add(c)

        # Since d0 <= 4 for <2,2,2> and <2,2,3>, enumerate p0 (at most 24), then backtrack p1 & p2
        # Build (a,b) -> list of (c, v) in Tp
        tp_01: Dict[Tuple[int, int], List[Tuple[int, int]]] = {}
        tp_by_a = {a: set() for a in range(d0)}
        for (a, b, c), v in Tp.entries.items():
            tp_01.setdefault((a, b), []).append((c, v))
            tp_by_a[a].add(b)

        for p0 in itertools.permutations(range(d0)):
            # For each b in range(d1), its image b2 = p1[b] must satisfy:
            # {p0[a] : (a,b) in tp_01} == {a2 : (a2, b2) in adj2_01}
            t2_a_of_b: Dict[int, frozenset] = {}
            for b2 in range(d1):
                t2_a_of_b[b2] = frozenset(a2 for a2 in range(d0) if (a2, b2) in adj2_01)

            cands_b: List[List[int]] = []
            ok_p0 = True
            for b in range(d1):
                req_a2 = frozenset(p0[a] for a in range(d0) if (a, b) in tp_01)
                cb = [b2 for b2 in range(d1) if t2_a_of_b[b2] == req_a2]
                if not cb:
                    ok_p0 = False
                    break
                cands_b.append(cb)
            if not ok_p0:
                continue

            # Backtrack p1
            p1 = [-1] * d1
            used_b2 = [False] * d1

            def bt_p1(b: int) -> Optional[Tuple[Tuple[int, ...], Tuple[int, ...]]]:
                if b == d1:
                    # Now p2 is uniquely/tightly constrained by (p0[a], p1[b]) -> c2!
                    t2_ab_of_c = {c2: set() for c2 in range(d2)}
                    for (a2, b2, c2), v2 in T2m.entries.items():
                        t2_ab_of_c[c2].add((a2, b2, v2))
                    t1_ab_of_c = {c: set() for c in range(d2)}
                    for (a, b_, c), v1 in Tp.entries.items():
                        t1_ab_of_c[c].add((p0[a], p1[b_], v1))
                    # Match each c to a distinct c2 with identical set
                    p2 = [-1] * d2
                    used_c2 = [False] * d2
                    for c in range(d2):
                        found = False
                        for c2 in range(d2):
                            if not used_c2[c2] and t2_ab_of_c[c2] == t1_ab_of_c[c]:
                                p2[c] = c2
                                used_c2[c2] = True
                                found = True
                                break
                        if not found:
                            return None
                    if _verify_monomial_iso(T1m, T2m, mperm, p0, p1, p2, q):
                        return (tuple(p1), tuple(p2))
                    return None

                for b2 in cands_b[b]:
                    if not used_b2[b2]:
                        used_b2[b2] = True
                        p1[b] = b2
                        ans = bt_p1(b + 1)
                        if ans is not None:
                            return ans
                        used_b2[b2] = False
                        p1[b] = -1
                return None

            res = bt_p1(0)
            if res is not None:
                p1_t, p2_t = res
                assert _verify_monomial_iso(T1m, T2m, mperm, p0, p1_t, p2_t, q)
                return {
                    "mode_perm": list(mperm),
                    "p0": list(p0),
                    "p1": list(p1_t),
                    "p2": list(p2_t),
                }
    return None


MM_222 = build_rect_matmul_tensor(2, 2, 2)
MM_223 = build_rect_matmul_tensor(2, 2, 3)


def recognize_exact_base_core(Tc: IntTensor, q: int) -> Optional[Dict[str, object]]:
    """
    Recognize exact known base cores with zero-trust verification:
    - empty (0x0x0) -> exact rank 0
    - 1x1x1 (nonzero) -> exact rank 1
    - 2x2x4 outer product (or any a x b x (a*b) with flat rank a*b) -> exact rank max(dims)
    - <2,2,2> (4x4x4, nnz=8) -> exact rank 7 over every field (LRAT-verified over F_2 in Run 006)
    - <2,2,3> (4x6x6, nnz=12) -> exact rank 11 over every field (Hopcroft-Kerr 1971)
    """
    d0, d1, d2 = Tc.dims
    if d0 == 0 or d1 == 0 or d2 == 0 or len(Tc.entries) == 0:
        return {"core_type": "empty", "exact_rank": 0}
    if Tc.dims == (1, 1, 1):
        return {"core_type": "1x1x1", "exact_rank": 1}

    # Check exact outer product: if max(dims) == product of other two dims AND naive_rank == max(dims)
    s_dims = sorted(Tc.dims)
    if s_dims[2] == s_dims[0] * s_dims[1] and Tc.naive_rank() == s_dims[2]:
        return {"core_type": f"outer_{s_dims[0]}x{s_dims[1]}", "exact_rank": s_dims[2]}

    # Check exact isomorphism to <2,2,2>
    if sorted(Tc.dims) == [4, 4, 4] and len(Tc.entries) == 8:
        iso = find_coord_perm_iso(Tc, MM_222, q)
        if iso is not None:
            return {"core_type": "<2,2,2>", "exact_rank": 7, "iso_cert": iso}

    # Check exact isomorphism to <2,2,3>
    if sorted(Tc.dims) == [4, 6, 6] and len(Tc.entries) == 12:
        iso = find_coord_perm_iso(Tc, MM_223, q)
        if iso is not None:
            return {"core_type": "<2,2,3>", "exact_rank": 11, "iso_cert": iso}

    return None


def analyze_tensor_with_peeling(
    T: IntTensor, q: int, try_lossy: bool = True, n_rand_proj: int = 30
) -> Dict[str, object]:
    """
    Full algebraic analysis of T over F_q:
    1. Exhaustive verified LOSSLESS corner peeling -> T_rem, peel_cost, certs.
    2. Concise reduction of T_rem -> Tc_core, core_lifts.
    3. Exact base-core recognition (<2,2,2>, <2,2,3>, outer product, etc.).
    4. Exact Koszul flattening (K_1, K_2 full + projected) on Tc_core.
    5. Optional 1-step (and recursive) verified LOSSY corner peel exploration to check
       if any lossy peel + lossless cascade + Koszul beats the lossless peeled LB!
    """
    T_rem, peel_cost, certs, _blocks = recursive_lossless_peel(T, q)
    Tc_core, _lifts = concise_reduction(T_rem, q)

    base_rec = recognize_exact_base_core(Tc_core, q)
    if base_rec is not None:
        core_lb = int(base_rec["exact_rank"])
        core_detail = f"exact_core({base_rec['core_type']}={core_lb})"
        core_exact = True
    else:
        alg = compute_algebraic_lbs(Tc_core, q, n_rand_proj=n_rand_proj, seed=300 + q)
        core_lb = int(alg["best_lb"])
        core_detail = str(alg["best_detail"])
        core_exact = False

    lossless_lb = peel_cost + core_lb
    best_lb = lossless_lb
    best_method = f"lossless({peel_cost})+{core_detail}"
    lossy_best = None

    # Multi-step verified lossy+lossless BFS peel search (100% sound lower bound at every step!)
    if try_lossy and not core_exact and max(Tc_core.dims) > 1:
        frontier = [(T_rem, peel_cost, [])]
        for _depth in range(3):
            nxt_frontier = []
            seen_sigs = set()
            for cur_T, cur_cost, cur_chain in frontier:
                lossy_peels = find_corner_peels(cur_T, q, lossless_only=False)
                for lp in lossy_peels:
                    if lp.is_lossless:
                        continue
                    assert verify_peel_step(cur_T, lp)
                    T_sub = apply_peel_step(cur_T, lp)
                    T_sub_rem, sub_ll_cost, sub_certs, _ = recursive_lossless_peel(T_sub, q)
                    new_cost = cur_cost + lp.rank_r0 + sub_ll_cost
                    sig = (T_sub_rem.dims, tuple(sorted(T_sub_rem.entries.items())))
                    if sig in seen_sigs:
                        continue
                    seen_sigs.add(sig)
                    Tc_sub, _ = concise_reduction(T_sub_rem, q)
                    sub_rec = recognize_exact_base_core(Tc_sub, q)
                    if sub_rec is not None:
                        sub_lb = int(sub_rec["exact_rank"])
                        sub_det = f"exact_core({sub_rec['core_type']}={sub_lb})"
                    else:
                        sub_alg = compute_algebraic_lbs(Tc_sub, q, n_rand_proj=15, seed=400 + q)
                        sub_lb = int(sub_alg["best_lb"])
                        sub_det = str(sub_alg["best_detail"])
                    new_chain = cur_chain + [{
                        "lossy_step": {
                            "mode_x": lp.mode_x, "idx_x": lp.idx_x,
                            "mode_y": lp.mode_y, "idxs_y": list(lp.idxs_y), "r0": lp.rank_r0,
                        },
                        "cascade_lossless_cost": sub_ll_cost,
                        "cascade_steps": len(sub_certs),
                    }]
                    cand_lb = new_cost + sub_lb
                    if cand_lb > best_lb:
                        best_lb = cand_lb
                        chain_str = "+".join(
                            f"L(m{s['lossy_step']['mode_x']}[{s['lossy_step']['idx_x']}],r0={s['lossy_step']['r0']},ll={s['cascade_lossless_cost']})"
                            for s in new_chain
                        )
                        best_method = f"lossless({peel_cost})+{chain_str}+{sub_det}"
                        lossy_best = {
                            "lb": cand_lb,
                            "chain": new_chain,
                            "sub_core_dims": list(Tc_sub.dims),
                            "sub_core_lb": sub_lb,
                            "sub_detail": sub_det,
                        }
                    if sub_rec is None and len(T_sub_rem.entries) > 0:
                        nxt_frontier.append((T_sub_rem, new_cost, new_chain))
            # Keep top-16 highest-cost frontier states for next depth
            nxt_frontier.sort(key=lambda x: (-x[1], len(x[0].entries)))
            frontier = nxt_frontier[:16]
            if not frontier:
                break

    return {
        "q": q,
        "lossless_peel_cost": peel_cost,
        "n_lossless_steps": len(certs),
        "lossless_steps": [
            {
                "mode_x": c.mode_x, "idx_x": c.idx_x,
                "mode_y": c.mode_y, "idxs_y": list(c.idxs_y),
                "r0": c.rank_r0,
            }
            for c in certs
        ],
        "core_dims": list(Tc_core.dims),
        "core_nnz": len(Tc_core.entries),
        "core_recognized": base_rec["core_type"] if base_rec else None,
        "core_lb": core_lb,
        "core_detail": core_detail,
        "lossless_lb": lossless_lb,
        "best_peeled_lb": best_lb,
        "best_method": best_method,
        "lossy_improvement": lossy_best,
    }


def apply_verified_lossy_chain(
    T: IntTensor,
    q: int,
    lossy_steps: Sequence[Tuple[int, int]],
    initial_lossless: bool = True,
) -> Dict[str, object]:
    """
    Apply an explicit sequence of (mode_x, idx_x) Winograd corner peels (each verified via
    `verify_peel_step`), interleaved with exhaustive verified lossless corner peeling.

    Soundness theorem: unconditionally over F_q,
      R_{F_q}(T) >= total_cost + R_{F_q}(Tc_core).
    Returns dict with Tc_core, lifts, T_rem, total_cost, all_certs, is_all_lossless.
    """
    cur = T.mod(q)
    total_cost = 0
    all_certs: List[PeelStepCert] = []
    all_lossless = True

    if initial_lossless:
        cur, ll_c, ll_certs, _ = recursive_lossless_peel(cur, q)
        total_cost += ll_c
        all_certs.extend(ll_certs)

    for (mx, ix) in lossy_steps:
        cands = [
            p for p in find_corner_peels(cur, q, lossless_only=False)
            if p.mode_x == mx and p.idx_x == ix
        ]
        if not cands:
            raise ValueError(f"No valid corner peel at mode={mx}, idx={ix} on {cur.name} mod {q}")
        best = max(cands, key=lambda p: (p.rank_r0, int(p.is_lossless)))
        assert verify_peel_step(cur, best), f"Peel verification failed at mode={mx}, idx={ix}"
        if not best.is_lossless:
            all_lossless = False
        total_cost += best.rank_r0
        all_certs.append(best)
        cur = apply_peel_step(cur, best)

        cur, ll_c, ll_certs, _ = recursive_lossless_peel(cur, q)
        total_cost += ll_c
        all_certs.extend(ll_certs)

    Tc_core, lifts = concise_reduction(cur, q)
    return {
        "Tc_core": Tc_core,
        "lifts": lifts,
        "T_rem": cur,
        "total_cost": total_cost,
        "certs": all_certs,
        "is_all_lossless": all_lossless,
        "q": q,
    }
