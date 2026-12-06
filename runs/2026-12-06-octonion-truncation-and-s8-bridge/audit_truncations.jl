#!/usr/bin/env julia
"""
Run 004 — Part A (Truncation Audit of r=24, 25, 26 across all 3 modes)
        & Part B1 (Polytope & Algebraic Audit of Existing r=24 S3-Krawczyk Solution).

1. Parses:
   - inputs/oct_r26_zt.scheme.txt     (r=26 over Z_T = {-1, 0, +1})
   - inputs/octonion_r25_z12_nnz291.txt (r=25 over Z[1/2])
   - inputs/oct_r24_s3_krawczyk.cert.txt (r=24 over R, S3-equivariant Krawczyk cert;
     polished within S3 ansatz inside the certified 2^-22 box to < 1e-15!)
2. Zero-trust verification of all 3 schemes as genuine octonion multiplication tensors
   (norm multiplicativity ||T(x,y)|| == ||x|| ||y|| on 20 random pairs + Clifford alternativity).
3. Exact max-killed-terms truncation audit across ALL 3 modes (W, U, V) and all
   codimensions d = 1..5 (S_7, S_6, S_5, S_4, S_3), verifying induced Clifford slices & residuals.
4. Part B1: Full cosine spectrum, collinear/coplanar/orthogonal counts, exact |Aut| order,
   and algebraic structure audit on all 3 modes of the r=24 Krawczyk solution.
"""

using LinearAlgebra
using Random
using Printf
using Statistics
using JSON3

BLAS.set_num_threads(1)

const REPO_ROOT = abspath(joinpath(@__DIR__, "..", ".."))
include(joinpath(REPO_ROOT, "code", "clifford_tensors.jl"))
include(joinpath(REPO_ROOT, "code", "lm_solver.jl"))
using .CliffordTensors
using .LMSolver

# ==============================================================================
# 1. Parsers for r=26 (Z_T), r=25 (Z[1/2]), and r=24 (S3-Krawczyk)
# ==============================================================================

function parse_r26_zt(path::String)
    W_cols = Vector{Vector{Float64}}()
    U_cols = Vector{Vector{Float64}}()
    V_cols = Vector{Vector{Float64}}()
    char_val(c::Char) = c == '+' ? 1.0 : (c == '-' ? -1.0 : (c == '0' ? 0.0 : error("Bad char $c")))
    for raw in eachline(path)
        s = strip(raw)
        (isempty(s) || startswith(s, "#") || startswith(s, "shape=")) && continue
        _, body = split(s, ":", limit=2)
        parts = split(strip(body))
        @assert length(parts) == 3 && all(p -> length(p) == 8, parts)
        push!(W_cols, [char_val(c) for c in parts[1]])
        push!(U_cols, [char_val(c) for c in parts[2]])
        push!(V_cols, [char_val(c) for c in parts[3]])
    end
    @assert length(W_cols) == 26
    return hcat(W_cols...), hcat(U_cols...), hcat(V_cols...)
end

function parse_frac_float(tok::AbstractString)::Float64
    t = strip(tok)
    if occursin("/", t)
        a, b = split(t, "/", limit=2)
        return parse(Float64, a) / parse(Float64, b)
    else
        return parse(Float64, t)
    end
end

function parse_r25_z12(path::String)
    W_cols = Vector{Vector{Float64}}()
    U_cols = Vector{Vector{Float64}}()
    V_cols = Vector{Vector{Float64}}()
    for raw in eachline(path)
        s = strip(raw)
        (isempty(s) || startswith(s, "#") || startswith(s, "shape=")) && continue
        _, body = split(s, ":", limit=2)
        parts = split(body, "|")
        @assert length(parts) == 3
        vecs = [[parse_frac_float(tok) for tok in split(strip(p), ",")] for p in parts]
        @assert all(v -> length(v) == 8, vecs)
        push!(W_cols, vecs[1])
        push!(U_cols, vecs[2])
        push!(V_cols, vecs[3])
    end
    @assert length(W_cols) == 25
    return hcat(W_cols...), hcat(U_cols...), hcat(V_cols...)
end

function parse_bracket_ints(line::AbstractString, key::String)
    idx = findfirst(key * "=", line)
    @assert idx !== nothing
    rest = line[(last(idx) + 1):end]
    lb = findfirst('[', rest)
    rb = findfirst(']', rest)
    inner = rest[(lb + 1):(rb - 1)]
    return [parse(Int, strip(t)) for t in split(inner, ",")]
end

function compose_sp(p1, p2)
    pi1, s1 = p1
    pi2, s2 = p2
    pi = [pi1[pi2[i] + 1] for i in 1:8]  # 0-based values
    sg = [s2[i] * s1[pi2[i] + 1] for i in 1:8]
    return (pi, sg)
end

function parse_and_polish_r24_s3(path::String)
    pi3 = Int[]; s3 = Int[]; pi2 = Int[]; s2 = Int[]
    shift_x = 0
    x0_num = Int[]
    for raw in eachline(path)
        s = strip(raw)
        isempty(s) && continue
        if startswith(s, "#")
            if occursin("PI3=", s)
                pi3 = parse_bracket_ints(s, "PI3")
                s3 = parse_bracket_ints(s, "S3")
            elseif occursin("PI2=", s)
                pi2 = parse_bracket_ints(s, "PI2")
                s2 = parse_bracket_ints(s, "S2")
            elseif occursin("shift_x=", s)
                for tok in split(s[2:end])
                    if startswith(tok, "shift_x=")
                        shift_x = parse(Int, split(tok, "=")[2])
                    end
                end
            end
        elseif startswith(s, "X0_NUM:")
            body = strip(split(s, ":", limit=2)[2])
            x0_num = [parse(Int, strip(t)) for t in split(body, ",")]
        end
    end
    @assert length(x0_num) == 108 && shift_x == 26
    x0 = Float64.(x0_num) ./ (2.0^shift_x)

    # Build S3 elements (0-based permutation arrays)
    ident = (collect(0:7), ones(Int, 8))
    P3 = (pi3, s3)
    P2 = (pi2, s2)
    P3_2 = compose_sp(P3, P3)
    elems = [ident, P3, P3_2, P2, compose_sp(P2, P3), compose_sp(P2, P3_2)]

    # Build 24 term maps: var[m, a] (1-based into 1:108), sgn[m, a]
    fix_off = [0, 1, 2, 3, 2, 3, 2, 3]
    fix_sgn = [1, 1, 1, 1, 1, 1, 1, -1]

    inv_src = zeros(Int, 6, 8)
    inv_sgn = zeros(Int, 6, 8)
    for (g_idx, (pi, sg)) in enumerate(elems)
        for i in 1:8
            inv_src[g_idx, pi[i] + 1] = i - 1
            inv_sgn[g_idx, pi[i] + 1] = sg[i]
        end
    end

    vmap = zeros(Int, 24, 3, 8)
    smap = zeros(Int, 24, 3, 8)
    t_idx = 0
    for j in 0:2
        base = j * 12
        t_idx += 1
        for m in 1:3, a in 1:8
            vmap[t_idx, m, a] = base + (m - 1) * 4 + fix_off[a] + 1
            smap[t_idx, m, a] = fix_sgn[a]
        end
        t_idx += 1
        for m in 1:3, a in 1:8
            pa = pi2[a] + 1
            vmap[t_idx, m, a] = base + (m - 1) * 4 + fix_off[pa] + 1
            smap[t_idx, m, a] = s2[pa] * fix_sgn[pa]
        end
    end
    for k in 0:2
        base = 36 + k * 24
        for g_idx in 1:6
            t_idx += 1
            for m in 1:3, a in 1:8
                vmap[t_idx, m, a] = base + (m - 1) * 8 + inv_src[g_idx, a] + 1
                smap[t_idx, m, a] = inv_sgn[g_idx, a]
            end
        end
    end
    @assert t_idx == 24

    function unpack_108(x::Vector{Float64})
        W = zeros(Float64, 8, 24)
        U = zeros(Float64, 8, 24)
        V = zeros(Float64, 8, 24)
        for t in 1:24, a in 1:8
            W[a, t] = smap[t, 1, a] * x[vmap[t, 1, a]]
            U[a, t] = smap[t, 2, a] * x[vmap[t, 2, a]]
            V[a, t] = smap[t, 3, a] * x[vmap[t, 3, a]]
        end
        return W, U, V
    end

    # Reconstruct target T_0 from x0 rounded to exact {-1, 0, +1} (since ||F_512(x0)||_inf ~ 1e-7!)
    W0, U0, V0 = unpack_108(x0)
    T0 = zeros(Float64, 8, 8, 8)
    for t in 1:24, c in 1:8, b in 1:8, a in 1:8
        T0[a, b, c] += W0[a, t] * U0[b, t] * V0[c, t]
    end
    T_exact = round.(T0)
    err0 = maximum(abs.(T0 .- T_exact))
    @assert err0 < 1e-5 "r=24 midpoint T0 far from exact integer tensor: max err = $err0"

    # Polish x0 -> x* inside the exact 108-var S3 ansatz via Gauss-Newton (preserving exact S3 symmetry!)
    x = copy(x0)
    for _ in 1:12
        W, U, V = unpack_108(x)
        res = zeros(Float64, 512)
        J = zeros(Float64, 512, 108)
        idx = 0
        for a in 1:8, b in 1:8, c in 1:8
            idx += 1
            val = -T_exact[a, b, c]
            for t in 1:24
                wa = W[a, t]; ub = U[b, t]; vc = V[c, t]
                val += wa * ub * vc
                J[idx, vmap[t, 1, a]] += smap[t, 1, a] * ub * vc
                J[idx, vmap[t, 2, b]] += smap[t, 2, b] * wa * vc
                J[idx, vmap[t, 3, c]] += smap[t, 3, c] * wa * ub
            end
            res[idx] = val
        end
        norm(res) < 1e-14 && break
        dx = -(J \ res)
        x .+= dx
    end
    step_from_x0 = maximum(abs.(x .- x0))
    @assert step_from_x0 < 2.0^(-22) "Polished S3 root outside certified Krawczyk box 2^-22: $step_from_x0"

    Wf, Uf, Vf = unpack_108(x)
    return Wf, Uf, Vf, T_exact, err0, step_from_x0
end

# ==============================================================================
# 2. Zero-Trust Octonion Tensor Verification
# ==============================================================================

function build_tensor_from_factors(W::Matrix{Float64}, U::Matrix{Float64}, V::Matrix{Float64})
    r = size(W, 2)
    T = zeros(Float64, 8, 8, 8)
    for m in 1:r, c in 1:8, b in 1:8, a in 1:8
        T[a, b, c] += W[a, m] * U[b, m] * V[c, m]
    end
    return T
end

"""
Verify that T (8x8x8) is a real composition algebra (octonion) tensor:
  - Identify which mode is output vs inputs by checking norm multiplicativity in all 3 interpretations,
    actually for ANY composition algebra tensor T(x, y, z) = <x*y, z>, ALL 3 bilinear maps
    (a,b)->c, (a,c)->b, (b,c)->a preserve Euclidean norms ||B(x,y)|| = ||x|| ||y|| (triality!).
  - Also verify Clifford relations on random slices of EACH of the 3 modes!
"""
function verify_octonion_tensor(name::String, W::Matrix{Float64}, U::Matrix{Float64}, V::Matrix{Float64})
    T = build_tensor_from_factors(W, U, V)
    T_int_err = maximum(abs.(T .- round.(T)))
    rng = MersenneTwister(404)

    # Check norm multiplicativity ||T(x, y, :)|| == ||x|| ||y|| on 20 random pairs
    max_norm_err = 0.0
    for _ in 1:20
        x = randn(rng, 8)
        y = randn(rng, 8)
        z = zeros(Float64, 8)
        for c in 1:8, b in 1:8, a in 1:8
            z[c] += T[a, b, c] * x[a] * y[b]
        end
        err = abs(norm(z) - norm(x) * norm(y))
        err > max_norm_err && (max_norm_err = err)
    end

    # Check Clifford relations on a random orthonormal 5-frame on EACH of the 3 modes!
    I8 = Matrix{Float64}(I, 8, 8)
    max_cliff_err = 0.0
    for mode_idx in 1:3
        # Permute so mode_idx is mode 1
        perm = mode_idx == 1 ? (1, 2, 3) : (mode_idx == 2 ? (2, 1, 3) : (3, 1, 2))
        Tp = permutedims(T, perm)
        Q = Matrix(qr(randn(rng, 8, 5)).Q)
        S = [sum(Q[s, a] .* Tp[s, :, :] for s in 1:8) for a in 1:5]
        # Verify S[1] is orthogonal and J_a = S[1]' * S[a] satisfy Clifford relations
        S1T = transpose(S[1])
        e0 = norm(S1T * S[1] - I8)
        e0 > max_cliff_err && (max_cliff_err = e0)
        Js = [S1T * S[a] for a in 2:5]
        for a in 1:4
            es = norm(Js[a] * Js[a] + I8)
            es > max_cliff_err && (max_cliff_err = es)
            for b in (a+1):4
                ea = norm(Js[a] * Js[b] + Js[b] * Js[a])
                ea > max_cliff_err && (max_cliff_err = ea)
            end
        end
    end

    ok = (T_int_err < 1e-12 && max_norm_err < 1e-12 && max_cliff_err < 1e-12)
    @printf("  [VERIFY %-10s] r=%2d | int_err=%.2e | norm_mul_err=%.2e | 3-mode_cliff_err=%.2e -> %s\n",
            name, size(W, 2), T_int_err, max_norm_err, max_cliff_err, ok ? "PASS" : "FAIL")
    @assert ok "Octonion verification failed for $name"
    return T
end

# ==============================================================================
# 3. Exact Max-Subspace Killing Enumeration for Truncation Audit
# ==============================================================================

function deduplicate_lines(M::Matrix{Float64}; tol::Float64=1e-7)
    r = size(M, 2)
    reps = Vector{Vector{Float64}}()
    mults = Int[]
    groups = Vector{Vector{Int}}()
    for m in 1:r
        v = M[:, m]
        nrm = norm(v)
        @assert nrm > 1e-12 "Zero factor column found!"
        vn = v ./ nrm
        found = 0
        for (idx, u) in enumerate(reps)
            if abs(dot(vn, u)) > 1.0 - tol
                found = idx; break
            end
        end
        if found == 0
            push!(reps, vn)
            push!(mults, 1)
            push!(groups, [m])
        else
            mults[found] += 1
            push!(groups[found], m)
        end
    end
    return hcat(reps...), mults, groups
end

"""
Exact enumeration of max total vector multiplicity lying in any d-dimensional subspace of R^8.
Returns (c_max, Q_best::Matrix{Float64}) where Q_best (8 x d) is an orthonormal basis of U_d.
"""
function exact_max_subspace_count(V_lines::Matrix{Float64}, mults::Vector{Int}, d::Int; tol::Float64=1e-7)
    L = size(V_lines, 2)
    @assert 1 <= d <= 7

    best_count = 0
    best_Q = zeros(Float64, 8, d)
    Q_buf = zeros(Float64, 8, d)
    w_buf = zeros(Float64, 8)
    tol_proj = 1.0 - tol

    function dfs(depth::Int, start_idx::Int)
        if depth == d
            # Count total multiplicity of ALL lines lying in span(Q_buf[:, 1:d])
            cnt = 0
            @inbounds for j in 1:L
                p2 = 0.0
                for b in 1:d
                    s = 0.0
                    for i in 1:8
                        s += Q_buf[i, b] * V_lines[i, j]
                    end
                    p2 += s * s
                end
                if p2 >= tol_proj
                    cnt += mults[j]
                end
            end
            if cnt > best_count
                best_count = cnt
                best_Q .= Q_buf
            end
            return
        end

        max_i = L - (d - depth) + 1
        for idx in start_idx:max_i
            # Project V_lines[:, idx] orthogonal to Q_buf[:, 1:depth]
            @inbounds for i in 1:8
                w_buf[i] = V_lines[i, idx]
            end
            @inbounds for b in 1:depth
                s = 0.0
                for i in 1:8
                    s += Q_buf[i, b] * w_buf[i]
                end
                for i in 1:8
                    w_buf[i] -= s * Q_buf[i, b]
                end
            end
            nrm = norm(w_buf)
            if nrm < 1e-5
                continue # linearly dependent, skip!
            end
            inv_n = 1.0 / nrm
            @inbounds for i in 1:8
                Q_buf[i, depth + 1] = w_buf[i] * inv_n
            end
            dfs(depth + 1, idx + 1)
        end
    end

    dfs(0, 1)
    return best_count, best_Q
end

function verify_truncated_scheme(T::Array{Float64, 3}, W::Matrix{Float64}, U::Matrix{Float64}, V::Matrix{Float64},
                                 mode_idx::Int, Q_d::Matrix{Float64})
    d = size(Q_d, 2)
    k = 8 - d
    # Orthonormal basis Q_k (8 x k) of U_d^\perp
    Q_k = nullspace(transpose(Q_d); atol=1e-10)
    @assert size(Q_k) == (8, k)

    # Permute T so mode_idx is mode 1, and extract (M_slice, M_u, M_v)
    if mode_idx == 1
        Tp = T; Ms = W; Mu = U; Mv = V
    elseif mode_idx == 2
        Tp = permutedims(T, (2, 1, 3)); Ms = U; Mu = W; Mv = V
    else
        Tp = permutedims(T, (3, 1, 2)); Ms = V; Mu = W; Mv = U
    end

    # Induced k-slice tensor: T_sub[s, i, j] = sum_a Q_k[a, s] * Tp[a, i, j]
    T_sub = zeros(Float64, k, 8, 8)
    for s in 1:k, a in 1:8
        T_sub[s, :, :] .+= Q_k[a, s] .* Tp[a, :, :]
    end

    # Verify Clifford relations on T_sub!
    I8 = Matrix{Float64}(I, 8, 8)
    S1T = transpose(T_sub[1, :, :])
    max_cliff = norm(S1T * T_sub[1, :, :] - I8)
    Js = [S1T * T_sub[s, :, :] for s in 2:k]
    for a in 1:(k-1)
        max_cliff = max(max_cliff, norm(Js[a]^2 + I8))
        for b in (a+1):(k-1)
            max_cliff = max(max_cliff, norm(Js[a] * Js[b] + Js[b] * Js[a]))
        end
    end

    # Truncated factors: W_sub = Q_k' * Ms; keep only nonzero columns
    W_all = transpose(Q_k) * Ms
    keep = [m for m in 1:size(Ms, 2) if norm(@view W_all[:, m]) > 1e-7]
    W_sub = W_all[:, keep]
    U_sub = Mu[:, keep]
    V_sub = Mv[:, keep]
    r_trunc = length(keep)

    # Reconstruct T_sub from truncated factors
    T_rec = zeros(Float64, k, 8, 8)
    for m in 1:r_trunc, s in 1:k, j in 1:8, i in 1:8
        T_rec[s, i, j] += W_sub[s, m] * U_sub[i, m] * V_sub[j, m]
    end
    rec_err = norm(T_rec - T_sub)
    @assert rec_err < 1e-11 && max_cliff < 1e-11 "Truncated verification failed: rec=$rec_err cliff=$max_cliff"
    return r_trunc, rec_err, max_cliff, W_sub, U_sub, V_sub, Q_k
end

# ==============================================================================
# 4. Part B1: Polytope & Algebraic Audit of r=24 S3-Krawczyk Solution
# ==============================================================================

function projective_aut_dedup(M::Matrix{Float64}; tol::Float64=1e-3, cap::Int=20000)
    Wu, mults, _ = deduplicate_lines(M; tol=1e-5)
    k, ru = size(Wu)
    Gu = abs.(transpose(Wu) * Wu)
    sigs = [(mults[i], sort(round.(Gu[i, :]; digits=3))) for i in 1:ru]
    same_sig = [findall(j -> sigs[j] == sigs[i], 1:ru) for i in 1:ru]

    order_cands = sortperm(1:ru, by = i -> length(same_sig[i]))
    basis_idx = Int[]
    for idx in order_cands
        cand = vcat(basis_idx, idx)
        if rank(Wu[:, cand]; atol=1e-6) == length(cand)
            push!(basis_idx, idx)
            length(basis_idx) == k && break
        end
    end
    Binv = inv(Wu[:, basis_idx])
    aut = 0
    chosen = zeros(Int, k)
    used = falses(ru)

    function bt(pos::Int)
        aut >= cap && return
        if pos > k
            B_img_base = Wu[:, chosen]
            for smask in 0:(1 << (k - 1)) - 1
                B_img = copy(B_img_base)
                for j in 2:k
                    ((smask >> (j - 2)) & 1) == 1 && (B_img[:, j] .*= -1.0)
                end
                Q = B_img * Binv
                norm(transpose(Q) * Q - Matrix{Float64}(I, k, k)) > 5e-3 && continue
                QW = Q * Wu
                ok = true
                hit = falses(ru)
                for m in 1:ru
                    best_c = 0.0; best_j = 0
                    for j in 1:ru
                        c = abs(dot(@view(QW[:, m]), @view(Wu[:, j])))
                        if c > best_c; best_c = c; best_j = j; end
                    end
                    if best_c < 1.0 - tol || hit[best_j] || mults[best_j] != mults[m]
                        ok = false; break
                    end
                    hit[best_j] = true
                end
                ok && (aut += 1)
            end
            return
        end
        src = basis_idx[pos]
        for dst in same_sig[src]
            used[dst] && continue
            compat = true
            for prev in 1:(pos - 1)
                if abs(Gu[src, basis_idx[prev]] - Gu[dst, chosen[prev]]) > tol
                    compat = false; break
                end
            end
            !compat && continue
            chosen[pos] = dst; used[dst] = true
            bt(pos + 1)
            used[dst] = false
        end
    end

    bt(1)
    return aut, ru, mults, length(unique(sigs))
end

function audit_mode_polytope(label::String, M::Matrix{Float64})
    k, r = size(M)
    Mn = hcat([M[:, m] ./ norm(M[:, m]) for m in 1:r]...)
    G = abs.(transpose(Mn) * Mn)
    vals = [round(G[i, j], digits=4) for i in 1:r for j in (i+1):r]
    counts = Dict{String, Int}()
    for v in vals
        ks = @sprintf("%.4f", v)
        counts[ks] = get(counts, ks, 0) + 1
    end
    n_collinear = count(v -> v > 1.0 - 1e-4, vals)
    n_orthog = count(v -> v < 1e-4, vals)
    n_coplanar = 0
    for i in 1:r, j in (i+1):r, l in (j+1):r
        sv = svdvals(hcat(@view(Mn[:, i]), @view(Mn[:, j]), @view(Mn[:, l])))
        sv[3] < 1e-6 && (n_coplanar += 1)
    end
    # Check algebraic alignment of cos^2 against small rationals (d <= 24) and Q(sqrt(d))
    tot_pairs = length(vals)
    rat_hits = 0
    for i in 1:r, j in (i+1):r
        c2 = G[i, j]^2
        for den in 1:24
            if abs(c2 * den - round(c2 * den)) < 1e-5
                rat_hits += 1; break
            end
        end
    end
    aut, n_lines, mults, n_sig = projective_aut_dedup(M)
    @printf("  %-8s | lines=%2d (collinear=%d) | distinct|cos|=%3d | orthog=%2d | coplanar=%3d | |Aut|=%d (buckets=%d) | cos^2_rat24=%.1f%%\n",
            label, n_lines, n_collinear, length(counts), n_orthog, n_coplanar, aut, n_sig, 100.0 * rat_hits / tot_pairs)
    return Dict{String, Any}(
        "mode" => label, "r" => r, "n_distinct_lines" => n_lines,
        "line_mults" => mults, "n_collinear_pairs" => n_collinear,
        "n_distinct_cos_4dp" => length(counts), "n_orthog_pairs" => n_orthog,
        "n_coplanar_triples" => n_coplanar, "projective_aut_order" => aut,
        "signature_buckets" => n_sig,
        "frac_cos2_near_rat_d24" => rat_hits / tot_pairs,
        "gram_eigs" => sort(eigvals(Symmetric(Mn * transpose(Mn))); rev=true),
    )
end

function main()
    in_dir = joinpath(@__DIR__, "inputs")
    out_dir = joinpath(@__DIR__, "results")
    mkpath(out_dir)

    println("=== 1. Parsing & Zero-Trust Verification of Existing T_O Schemes (r=26, 25, 24) ===")
    W26, U26, V26 = parse_r26_zt(joinpath(in_dir, "oct_r26_zt.scheme.txt"))
    T26 = verify_octonion_tensor("r26_ZT", W26, U26, V26)

    W25, U25, V25 = parse_r25_z12(joinpath(in_dir, "octonion_r25_z12_nnz291.txt"))
    T25 = verify_octonion_tensor("r25_Z12", W25, U25, V25)

    W24, U24, V24, _, err0_24, step_24 = parse_and_polish_r24_s3(joinpath(in_dir, "oct_r24_s3_krawczyk.cert.txt"))
    @printf("  [r24_S3 polish] x0 max_T_err=%.2e, ||x*-x0||_inf=%.2e (< 2^-22 = %.2e)\n",
            err0_24, step_24, 2.0^(-22))
    T24 = verify_octonion_tensor("r24_S3", W24, U24, V24)

    schemes = [
        ("r26_ZT",  26, T26, (W26, U26, V26)),
        ("r25_Z12", 25, T25, (W25, U25, V25)),
        ("r24_S3",  24, T24, (W24, U24, V24)),
    ]
    run13_best = Dict(3 => 14, 4 => 15, 5 => 16, 6 => 20, 7 => 22)

    println("\n=== 2. Part A: Exact 3-Mode Truncation Audit (k = 3, 4, 5, 6, 7) ===")
    audit_results = Dict{String, Any}()
    saved_beaters = Dict{String, Any}()

    for (sname, r, T, modes) in schemes
        s_rec = Dict{String, Any}("r" => r, "by_k" => Dict{String, Any}())
        mode_names = ("W", "U", "V")
        lines_info = [deduplicate_lines(M) for M in modes]
        @printf("\n  Scheme %s (r=%d): distinct lines (W,U,V) = (%d, %d, %d)\n",
                sname, r, size(lines_info[1][1], 2), size(lines_info[2][1], 2), size(lines_info[3][1], 2))

        for k in 3:7
            d = 8 - k
            best_r = r
            best_mode = ""
            per_mode = Dict{String, Any}()
            best_sub = nothing
            for m_idx in 1:3
                Vl, mults, _ = lines_info[m_idx]
                c_max, Q_d = exact_max_subspace_count(Vl, mults, d)
                r_tr, rec_err, cliff_err, Ws, Us, Vs, Qk = verify_truncated_scheme(
                    T, modes[1], modes[2], modes[3], m_idx, Q_d)
                @assert r_tr == r - c_max "Mismatch r_tr=$r_tr vs r-c_max=$(r-c_max)"
                per_mode[mode_names[m_idx]] = Dict(
                    "c_max_killed" => c_max,
                    "r_trunc" => r_tr,
                    "rec_err" => rec_err,
                    "cliff_err" => cliff_err,
                )
                if r_tr < best_r
                    best_r = r_tr
                    best_mode = mode_names[m_idx]
                    best_sub = (Ws, Us, Vs, Qk, rec_err, cliff_err)
                end
            end
            s_rec["by_k"]["S_$k"] = Dict(
                "k" => k, "d" => d, "best_r_trunc" => best_r, "best_mode" => best_mode,
                "per_mode" => per_mode,
            )
            @printf("    S_%d (d=%d): W->%2d, U->%2d, V->%2d | best=%2d (%s) vs Run001-003=%2d\n",
                    k, d, per_mode["W"]["r_trunc"], per_mode["U"]["r_trunc"], per_mode["V"]["r_trunc"],
                    best_r, best_mode, run13_best[k])

            # Save any truncated subscheme that matches or beats Run 001-003!
            if best_r <= run13_best[k]
                Ws, Us, Vs, Qk, rec_err, cliff_err = best_sub
                saved_beaters["$(sname)_S$(k)_r$(best_r)"] = Dict(
                    "source_scheme" => sname, "k" => k, "mode" => best_mode, "r" => best_r,
                    "rec_err" => rec_err, "cliff_err" => cliff_err,
                    "Q_k" => [Qk[i, :] for i in 1:8],
                    "W_sub" => [Ws[s, :] for s in 1:k],
                    "U_sub" => [Us[i, :] for i in 1:8],
                    "V_sub" => [Vs[j, :] for j in 1:8],
                )
            end
        end
        audit_results[sname] = s_rec
    end

    println("\n=== Summary Comparison Table (Part A) ===")
    summary_table = Dict{String, Any}()
    for k in 3:7
        r26 = audit_results["r26_ZT"]["by_k"]["S_$k"]["best_r_trunc"]
        r25 = audit_results["r25_Z12"]["by_k"]["S_$k"]["best_r_trunc"]
        r24 = audit_results["r24_S3"]["by_k"]["S_$k"]["best_r_trunc"]
        best_trunc = min(r26, r25, r24)
        ours = run13_best[k]
        status = ours < best_trunc ? "GENUINELY LOWER" :
                 (ours == best_trunc ? "MATCHED BY TRUNCATION" : "BEATEN BY TRUNCATION")
        summary_table["S_$k"] = Dict(
            "r26_ZT" => r26, "r25_Z12" => r25, "r24_S3" => r24,
            "best_trunc" => best_trunc, "run001_003" => ours, "status" => status,
        )
        @printf("  S_%d: r26->%2d | r25->%2d | r24->%2d | best_trunc=%2d | Run001-003=%2d => [%s]\n",
                k, r26, r25, r24, best_trunc, ours, status)
    end

    println("\n=== 3. Part B1: Polytope & Algebraic Audit of Existing r=24 (S3-Krawczyk) ===")
    b1_modes = Dict{String, Any}(
        "W" => audit_mode_polytope("r24_W", W24),
        "U" => audit_mode_polytope("r24_U", U24),
        "V" => audit_mode_polytope("r24_V", V24),
    )

    out_path = joinpath(out_dir, "part_a_truncation_and_b1_r24_audit.json")
    open(out_path, "w") do io
        JSON3.pretty(io, Dict(
            "part_a_details" => audit_results,
            "part_a_summary" => summary_table,
            "part_b1_r24_polytope" => b1_modes,
        ))
    end
    println("\nSaved Part A & Part B1 results to: $out_path")

    if !isempty(saved_beaters)
        bp = joinpath(out_dir, "part_a_matched_or_beaten_truncations.json")
        open(bp, "w") do io
            JSON3.write(io, saved_beaters)
        end
        println("Saved $(length(saved_beaters)) matched/beaten truncated subschemes to: $bp")
    end
end

main()
