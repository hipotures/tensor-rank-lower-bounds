#!/usr/bin/env julia
"""
Run 003 — Track C: Exact Algebraic Reconstruction of S_5 (r=16) & S_4 (r=15)
+ Polytope & Symmetry Order Audit of S_6 (r=20) & S_7 (r=22).

1. S_5 (r=16): Rotate W by O(5) onto exact 5-cube vertices {+1} x {-1,+1}^4,
   intertwine (U, V) back to canonical S_5, inspect Walsh-Hadamard transform of X_m = u_m v_m^T,
   gauge-align via Cent(Cl_{0,4}) = Sp(1), and reconstruct exact Rational{BigInt} / Z[1/2]
   or Q(sqrt(d)) closed form with exact zero-error arithmetic verification!
2. S_4 (r=15): Rotate W onto exact S_5-symmetric 4-simplex (5 vertices + 10 edge midpoints),
   inspect X_m and attempt exact rational / Q(sqrt(d)) reconstruction & exact verification.
3. S_6 (r=20) & S_7 (r=22): Cosine spectrum, collinear/coplanar triple counts, and exact
   signed-permutation projective automorphism group order |Aut(W)| in RP^{k-1}.
"""

using LinearAlgebra
using Statistics
using Printf
using JSON3
using DoubleFloats

BLAS.set_num_threads(1)

const REPO_ROOT = abspath(joinpath(@__DIR__, "..", ".."))
include(joinpath(REPO_ROOT, "code", "clifford_tensors.jl"))
include(joinpath(REPO_ROOT, "code", "lm_solver.jl"))
using .CliffordTensors
using .LMSolver

function load_run001_factor(path::String)
    d = JSON3.read(read(path, String))
    k, r = Int(d["k"]), Int(d["r"])
    W = [Float64(d["W"][s][m]) for s in 1:k, m in 1:r]
    U = [Float64(d["U"][i][m]) for i in 1:8, m in 1:r]
    V = [Float64(d["V"][j][m]) for j in 1:8, m in 1:r]
    # Re-polish 20 steps in Float64 in case JSON serialized fewer than 16 digits
    Sk = canonical_sk_slices(k, Float64)
    ws = RealLMWorkspace(Sk, r)
    ws.x .= vcat(vec(W), vec(U), vec(V))
    lm_solve!(ws; lam=0.0, max_iter=30, tol_res=1e-15, tol_step=1e-15)
    W2, U2, V2 = unpack_real(ws.x, k, 8, 8, r)
    return k, r, W2, U2, V2
end

"""
Find orthogonal intertwiner P in O(8) such that P * J_a_src * P^T = J_a_dst for a = 1..k-1.
Returns all orthonormal basis matrices of the intertwiner space (dim 4 for S_5, dim 8 for S_4).
"""
function find_intertwiner_space(J_src::Vector{Matrix{Float64}}, J_dst::Vector{Matrix{Float64}})
    I8 = Matrix{Float64}(I, 8, 8)
    M = vcat([kron(transpose(J_src[a]), I8) .- kron(I8, J_dst[a]) for a in eachindex(J_src)]...)
    F = svd(M; full=true)
    null_idx = findall(s -> s < 1e-10, F.S)
    basis = [reshape(F.V[:, idx], 8, 8) for idx in null_idx]
    return basis
end

"""
Given W (5 x 16) whose normalized columns are the 16 projective vertices of the 5-cube,
find exact Q in O(5) and column signs sigma_m in {+-1} such that
(Q * Wn)[:, m] * sigma_m == (+1, +-1, +-1, +-1, +-1) / sqrt(5).
"""
function align_s5_to_5cube(W::Matrix{Float64}, U::Matrix{Float64}, V::Matrix{Float64})
    k, r = size(W)
    @assert k == 5 && r == 16
    norms = [norm(@view W[:, m]) for m in 1:r]
    Wn = hcat([W[:, m] ./ norms[m] for m in 1:r]...)
    # Absorb ||w_m|| into U[:, m] so sum_m Wn[:,m] (x) U1[:,m] (x) V[:,m] = S_5
    U1 = hcat([U[:, m] .* norms[m] for m in 1:r]...)

    # Pick vertex 1 as (+1, +1, +1, +1, +1)/sqrt(5)
    v0 = Wn[:, 1]
    nbrs = Int[]
    for m in 2:r
        c = dot(v0, @view Wn[:, m])
        if abs(abs(c) - 0.6) < 1e-4
            push!(nbrs, m)
        end
    end
    @assert length(nbrs) == 5 "Expected 5 Hamming-1 neighbors of vertex 1, got $(length(nbrs))"

    # Construct orthogonal rows q_a = (v0 - sign(dot)*v_nbr) / norm(...)
    Q = zeros(Float64, 5, 5)
    for a in 1:5
        vn = Wn[:, nbrs[a]]
        if dot(v0, vn) < 0
            vn = -vn
        end
        axis = v0 .- vn
        Q[a, :] = axis ./ norm(axis)
    end
    @assert norm(Q * transpose(Q) - Matrix{Float64}(I, 5, 5)) < 1e-12 "Q not orthogonal!"

    # Rotate W: W_rot = sqrt(5) * Q * Wn should have entries in {+-1}
    W_rot = sqrt(5.0) .* (Q * Wn)
    W_int = zeros(Int, 5, 16)
    U2 = copy(U1) ./ sqrt(5.0)
    for m in 1:16
        # Flip sign so first row is +1
        sgn = W_rot[1, m] >= 0 ? 1.0 : -1.0
        col = sgn .* W_rot[:, m]
        U2[:, m] .*= sgn
        @assert maximum(abs.(abs.(col) .- 1.0)) < 1e-6 "Rotated W not in {+-1}: max dev = $(maximum(abs.(abs.(col) .- 1.0)))"
        W_int[:, m] = round.(Int, col)
    end
    @assert all(x -> x == 1, W_int[1, :])

    # Sort columns in standard binary order of rows 2..5
    perm = sortperm(1:16, by = m -> (W_int[2, m], W_int[3, m], W_int[4, m], W_int[5, m]))
    W_int = W_int[:, perm]
    U2 = U2[:, perm]
    V2 = V[:, perm]

    # Now sum_m W_int[a, m] * U2[:, m] * V2[:, m]' = sum_b Q[a, b] * S_5[b] = S'_5[a]
    S5 = canonical_sk_slices(5, Float64)
    Sp = [sum(Q[a, b] .* S5[b, :, :] for b in 1:5) for a in 1:5]
    # Normalize slice 1 to I_8: multiply left by Sp[1]'
    S1T = transpose(Sp[1])
    @assert norm(S1T * Sp[1] - Matrix{Float64}(I, 8, 8)) < 1e-12
    J_src = [S1T * Sp[a] for a in 2:5]
    J_dst = [S5[a, :, :] for a in 2:5]

    # Intertwine J_src -> J_dst via orthogonal P in O(8)
    basis = find_intertwiner_space(J_src, J_dst)
    @assert length(basis) == 4 "Expected 4D intertwiner space for Cl_{0,4}, got $(length(basis))"
    P = basis[1] .* (sqrt(8.0) / norm(basis[1]))
    @assert norm(P * transpose(P) - Matrix{Float64}(I, 8, 8)) < 1e-12
    for a in 1:4
        @assert norm(P * J_src[a] * transpose(P) - J_dst[a]) < 1e-12
    end

    U_can = P * S1T * U2
    V_can = P * V2

    # Verify exact reconstruction of canonical S_5 with W_int in {+-1}^{5x16}!
    max_err = 0.0
    for a in 1:5
        rec = sum(W_int[a, m] .* (U_can[:, m] * transpose(V_can[:, m])) for m in 1:16)
        err = norm(rec - S5[a, :, :])
        err > max_err && (max_err = err)
    end
    @assert max_err < 1e-6 "5-cube canonical reconstruction failed: $max_err"

    return W_int, U_can, V_can, max_err
end

"""
Inspect Walsh-Hadamard coefficients M_S = sum_{m=1}^{16} chi_S(m) * (u_m v_m^T)
and search for a centralizer rotation g in Sp(1) = Cent(Cl_{0,4}) cap O(8) that makes
16 * X_m (and U, V) maximally sparse / exact rational!
"""
function reconstruct_s5_exact(W_int::Matrix{Int}, U_can::Matrix{Float64}, V_can::Matrix{Float64})
    S5 = canonical_sk_slices(5, Float64)
    # Build orthonormal basis of Cent(Cl_{0,4}) = H: I_8, K1=L5*L6, K2=L5*L7, K3=L6*L7
    L = build_octonion_basis_matrices(Float64)
    I8 = Matrix{Float64}(I, 8, 8)
    K1 = L[6] * L[7]
    K2 = L[6] * L[8]
    K3 = L[7] * L[8]
    # Verify quaternion algebra
    @assert norm(K1^2 + I8) < 1e-14 && norm(K2^2 + I8) < 1e-14 && norm(K3^2 + I8) < 1e-14
    for a in 2:5, K in (K1, K2, K3)
        @assert norm(K * S5[a, :, :] - S5[a, :, :] * K) < 1e-14
    end

    # Compute rank-1 matrices X_m = u_m v_m^T and their gauge-invariant traces & products
    X = [U_can[:, m] * transpose(V_can[:, m]) for m in 1:16]
    traces_16 = [16.0 * tr(X[m]) for m in 1:16]
    frob2_16 = [256.0 * dot(X[m], X[m]) for m in 1:16]
    @printf("  [S_5 5-cube] 16*tr(X_m) unique: %s\n", string(sort(unique(round.(traces_16; digits=6)))))
    @printf("  [S_5 5-cube] 256*||X_m||_F^2 unique: %s\n", string(sort(unique(round.(frob2_16; digits=6)))))

    # Walsh-Hadamard transform M_S = sum_m chi_S(m) * X_m for all 16 subsets S of {2,3,4,5}
    println("  [S_5 5-cube] Walsh-Hadamard norms ||M_S||_F (for |S| >= 2):")
    M_S_dict = Dict{Vector{Int}, Matrix{Float64}}()
    for mask in 0:15
        S_bits = [b + 1 for b in 1:4 if ((mask >> (b - 1)) & 1) == 1]
        MS = zeros(Float64, 8, 8)
        for m in 1:16
            chi = 1
            for b in S_bits
                chi *= W_int[b, m]
            end
            MS .+= chi .* X[m]
        end
        M_S_dict[S_bits] = MS
        if length(S_bits) >= 2
            sv = svdvals(MS)
            # Check inner products with all basis products of J_1..J_4 and K_1..K_3!
            @printf("    S=%-12s | ||M_S||_F = %.6f | sv[1..2] = (%.4f, %.4f) | sym=%.4f, skew=%.4f\n",
                    string(S_bits), norm(MS), sv[1], sv[2],
                    norm(0.5*(MS + MS')), norm(0.5*(MS - MS')))
        end
    end

    # Expand each M_S (|S| >= 2) in the 64-dim Clifford x Centralizer basis {Gamma_A * K_B}!
    # Gamma_A (16 mats: products of subsets of J_1..J_4), K_B in {I, K1, K2, K3} -> 64 orthogonal mats of norm sqrt(8)!
    J = [S5[a, :, :] for a in 2:5]
    gammas = Tuple{String, Matrix{Float64}}[]
    for mask in 0:15
        M = copy(I8)
        lbl = ""
        for b in 1:4
            if ((mask >> (b - 1)) & 1) == 1
                M = M * J[b]
                lbl *= "J$b"
            end
        end
        lbl == "" && (lbl = "I")
        push!(gammas, (lbl, M))
    end
    ks = [("1", I8), ("K1", K1), ("K2", K2), ("K3", K3)]

    # Under centralizer conjugation X -> g X g^T (g in Sp(1)), Gamma_A is fixed and K_B rotates by SO(3)!
    # So the vector c_A = (tr(M_S^T Gamma_A K1), tr(M_S^T Gamma_A K2), tr(M_S^T Gamma_A K3)) / 8 rotates by SO(3)!
    println("  [S_5 5-cube] Clifford x Centralizer decomposition of M_S (|S| >= 2):")
    so3_vecs = Vector{Vector{Float64}}()
    for mask in 0:15
        S_bits = [b + 1 for b in 1:4 if ((mask >> (b - 1)) & 1) == 1]
        length(S_bits) < 2 && continue
        MS = M_S_dict[S_bits]
        terms = String[]
        for (glbl, G) in gammas
            c0 = dot(MS, G) / 8.0
            ck = [dot(MS, G * K) / 8.0 for (_, K) in ks[2:4]]
            if abs(c0) > 1e-5
                push!(terms, @sprintf("%.4f*%s", c0, glbl))
            end
            if norm(ck) > 1e-5
                push!(terms, @sprintf("|c|=%.4f*%s*K", norm(ck), glbl))
                push!(so3_vecs, ck)
            end
        end
        println("    S=$(S_bits): ", join(terms, " + "))
    end

    # Use SVD / Gram-Schmidt on the SO(3) vectors so3_vecs to find the exact quaternion g in Sp(1)
    # that aligns the K-directions to the canonical axes (K1, K2, K3)!
    g_best = copy(I8)
    if !isempty(so3_vecs)
        # Find up to 3 mutually orthogonal directions among so3_vecs
        V_mat = hcat([v ./ norm(v) for v in so3_vecs]...)
        # Check pairwise angles of so3_vecs!
        # Take first vector as e_1, find one orthogonal to it as e_2, cross product as e_3!
        e1 = V_mat[:, 1]
        e2 = zeros(3)
        for j in 2:size(V_mat, 2)
            v = V_mat[:, j] .- dot(e1, V_mat[:, j]) .* e1
            if norm(v) > 0.1
                e2 = v ./ norm(v)
                break
            end
        end
        if norm(e2) < 0.5
            # Only 1 direction: complete to orthonormal basis
            cand = abs(e1[1]) < 0.9 ? [1.0, 0.0, 0.0] : [0.0, 1.0, 0.0]
            e2 = cand .- dot(e1, cand) .* e1
            e2 ./= norm(e2)
        end
        e3 = cross(e1, e2)
        # R_so3 maps (e1, e2, e3) -> canonical basis: R_so3 = [e1 e2 e3]'
        R = vcat(transpose(e1), transpose(e2), transpose(e3))
        if det(R) < 0
            R[3, :] .*= -1.0
        end
        # Convert R in SO(3) to unit quaternion q = (q0, q1, q2, q3) such that q (x_1 K1 + x_2 K2 + x_3 K3) q^{-1}
        # corresponds to R * x. Note: let's check sign of K1*K2 vs K3!
        # Let s_k = sign(dot(K1*K2, K3))
        s_k = dot(K1 * K2, K3) >= 0 ? 1.0 : -1.0
        # Map R to unit quaternion via trace formula (standard Shepperd method)
        trR = tr(R)
        if trR > 0
            s = 0.5 / sqrt(trR + 1.0)
            qw = 0.25 / s
            qx = (R[3, 2] - R[2, 3]) * s
            qy = (R[1, 3] - R[3, 1]) * s
            qz = (R[2, 1] - R[1, 2]) * s
        elseif R[1, 1] > R[2, 2] && R[1, 1] > R[3, 3]
            s = 2.0 * sqrt(1.0 + R[1, 1] - R[2, 2] - R[3, 3])
            qw = (R[3, 2] - R[2, 3]) / s
            qx = 0.25 * s
            qy = (R[1, 2] + R[2, 1]) / s
            qz = (R[1, 3] + R[3, 1]) / s
        elseif R[2, 2] > R[3, 3]
            s = 2.0 * sqrt(1.0 + R[2, 2] - R[1, 1] - R[3, 3])
            qw = (R[1, 3] - R[3, 1]) / s
            qx = (R[1, 2] + R[2, 1]) / s
            qy = 0.25 * s
            qz = (R[2, 3] + R[3, 2]) / s
        else
            s = 2.0 * sqrt(1.0 + R[3, 3] - R[1, 1] - R[2, 2])
            qw = (R[2, 1] - R[1, 2]) / s
            qx = (R[1, 3] + R[3, 1]) / s
            qy = (R[2, 3] + R[3, 2]) / s
            qz = 0.25 * s
        end
        # Test both q and conj(q) (and s_k sign) to pick the one that makes X_m cleanest!
        cands = [
            qw .* I8 .+ qx .* K1 .+ qy .* K2 .+ (s_k * qz) .* K3,
            qw .* I8 .- qx .* K1 .- qy .* K2 .- (s_k * qz) .* K3,
            qw .* I8 .+ qx .* K1 .+ qy .* K2 .- (s_k * qz) .* K3,
            qw .* I8 .- qx .* K1 .- qy .* K2 .+ (s_k * qz) .* K3,
        ]
        best_score = Inf
        for g in cands
            # Measure closeness of 16 * g * X_m * g' entries to integers/half-integers
            sc = sum(minimum(abs.(16.0 .* (g * X[m] * transpose(g)) .- round.(16.0 .* (g * X[m] * transpose(g)))))
                     for m in 1:16)
            # Better: L1 distance of ALL entries of 16 * g X_m g' to nearest 1/2
            sc2 = sum(sum(abs.(32.0 .* (g * X[m] * transpose(g)) .- round.(32.0 .* (g * X[m] * transpose(g)))))
                      for m in 1:16)
            if sc2 < best_score
                best_score = sc2
                g_best = g
            end
        end
    end

    U_al = g_best * U_can
    V_al = g_best * V_can
    X_al = [U_al[:, m] * transpose(V_al[:, m]) for m in 1:16]

    # Check exact rationalization of 16 * X_al and U_al, V_al!
    max_int16_err = maximum(maximum(abs.(16.0 .* X_al[m] .- round.(16.0 .* X_al[m]))) for m in 1:16)
    max_int32_err = maximum(maximum(abs.(32.0 .* X_al[m] .- round.(32.0 .* X_al[m]))) for m in 1:16)
    @printf("  [S_5 5-cube aligned] max|16*X_m - round| = %.3e, max|32*X_m - round| = %.3e\n",
            max_int16_err, max_int32_err)

    # Check unique entry values of 16 * X_al[1]
    uvals = sort(unique(round.(16.0 .* X_al[1]; digits=6)))
    println("  [S_5 5-cube aligned] 16*X_1 unique entries: ", uvals[1:min(12, end)])

    # Check if 16 * X_al is exact integer/rational AND each X_m has rank 1 in exact Rational{BigInt}!
    exact_verified = false
    exact_payload = nothing
    for scale in (16, 32, 64, 48, 80, 96, 128)
        err = maximum(maximum(abs.(scale .* X_al[m] .- round.(scale .* X_al[m]))) for m in 1:16)
        if err < 1e-8
            # Verify EXACT Rational{BigInt} reconstruction and exact rank-1 factorization!
            L_int = build_octonion_basis_matrices(BigInt)
            X_rat = [Rational{BigInt}.(round.(BigInt, scale .* X_al[m]), BigInt(scale)) for m in 1:16]
            # Extract exact u_m, v_m from each rank-1 rational matrix X_rat[m]
            U_rat = Matrix{Rational{BigInt}}(undef, 8, 16)
            V_rat = Matrix{Rational{BigInt}}(undef, 8, 16)
            all_rank1 = true
            for m in 1:16
                Xm = X_rat[m]
                # Find pivot entry (pi, pj) != 0
                piv = findfirst(!iszero, Xm)
                if piv === nothing
                    all_rank1 = false; break
                end
                pi, pj = Tuple(piv)
                val = Xm[pi, pj]
                um = Xm[:, pj]          # u_m
                vm = Xm[pi, :] .// val  # v_m so u_m * v_m' == Xm
                if um * transpose(vm) != Xm
                    all_rank1 = false; break
                end
                U_rat[:, m] = um
                V_rat[:, m] = vm
            end
            if all_rank1
                # Verify sum_m W_int[a, m] * U_rat[:, m] * V_rat[:, m]' == L_int[a] EXACTLY!
                exact_ok = true
                for a in 1:5
                    rec = zeros(Rational{BigInt}, 8, 8)
                    for m in 1:16
                        rec .+= W_int[a, m] .* (U_rat[:, m] * transpose(V_rat[:, m]))
                    end
                    if rec != Rational{BigInt}.(L_int[a])
                        exact_ok = false; break
                    end
                end
                if exact_ok
                    exact_verified = true
                    println("  *** EXACT RATIONAL (scale=1/$scale) S_5 (r=16) VERIFIED WITH ZERO ERROR IN Rational{BigInt}! ***")
                    exact_payload = Dict{String, Any}(
                        "tensor" => "S_5",
                        "k" => 5, "n" => 8, "r" => 16,
                        "field" => "Q (Z[1/$(scale)])",
                        "denominator_scale" => scale,
                        "exact_bigrat_verified" => true,
                        "W" => [W_int[s, :] for s in 1:5],
                        "U_rational" => [[string(U_rat[i, m]) for m in 1:16] for i in 1:8],
                        "V_rational" => [[string(V_rat[j, m]) for m in 1:16] for j in 1:8],
                    )
                    break
                end
            end
        end
    end

    return exact_verified, exact_payload, X_al
end

"""
Rotate S_4 (r=15) W (4 x 15) into exact S_5-symmetric 4-simplex coordinates:
  - 5 vertices of regular 4-simplex Delta_4 (pairwise |cos| = 1/4)
  - 10 edge midpoints (pairwise |cos| in {1/6, 2/3})
And inspect X_m = u_m v_m^T in both an orthogonal basis and rational simplex basis!
"""
function reconstruct_s4_simplex(W::Matrix{Float64}, U::Matrix{Float64}, V::Matrix{Float64})
    k, r = size(W)
    @assert k == 4 && r == 15
    norms = [norm(@view W[:, m]) for m in 1:r]
    Wn = hcat([W[:, m] ./ norms[m] for m in 1:r]...)
    U1 = hcat([U[:, m] .* norms[m] for m in 1:r]...)

    # Identify the 5 vertices: each vertex has exactly 4 pairs at |cos| = 0.25!
    G = abs.(transpose(Wn) * Wn)
    verts = Int[]
    edges = Int[]
    for m in 1:15
        n_025 = count(j -> j != m && abs(G[m, j] - 0.25) < 1e-4, 1:15)
        if n_025 == 4
            push!(verts, m)
        else
            push!(edges, m)
        end
    end
    @assert length(verts) == 5 && length(edges) == 10 "Expected 5 verts + 10 edges, got $(length(verts))+$(length(edges))"

    # Orient the 5 vertices so sum_{i=1}^5 v_i = 0 (all pairwise dots = -1/4)!
    V5 = zeros(Float64, 4, 5)
    V5[:, 1] = Wn[:, verts[1]]
    signs_v = ones(Float64, 5)
    for i in 2:5
        sgn = dot(V5[:, 1], @view Wn[:, verts[i]]) < 0 ? 1.0 : -1.0
        V5[:, i] = sgn .* Wn[:, verts[i]]
        signs_v[i] = sgn
    end
    @assert norm(sum(V5, dims=2)) < 1e-10 "5 simplex vertices do not sum to 0!"

    # Express ALL 15 vectors in the 4-basis B = [v_1, v_2, v_3, v_4] (so v_5 = -(v_1+v_2+v_3+v_4))!
    # Wait: in this rational non-orthogonal basis B of R^4, every vertex is e_1..e_4 or (-1,-1,-1,-1),
    # and every edge midpoint is (v_a + v_b) with entries in {0, +-1}!
    B = V5[:, 1:4]
    W_rat_coords = B \ Wn  # 4 x 15
    # Rescale each column so it's exact integer in {0, +-1} (vertices scale 1, edge midpoints scale sqrt(3/2))!
    W_int = zeros(Int, 4, 15)
    U_int_basis = copy(U1)
    for m in 1:15
        col = W_rat_coords[:, m]
        # Divide by largest magnitude entry to make entries in {0, +-1}
        mx = maximum(abs.(col))
        c_norm = col ./ mx
        # Canonicalize sign so first nonzero entry is +1
        nz = findfirst(x -> abs(x) > 0.5, c_norm)
        sgn = c_norm[nz] >= 0 ? 1.0 : -1.0
        c_norm .*= sgn
        @assert maximum(abs.(c_norm .- round.(c_norm))) < 1e-6 "Non-integer simplex coord: $c_norm"
        W_int[:, m] = round.(Int, c_norm)
        U_int_basis[:, m] .*= (mx * sgn)
    end

    # Also build an ORTHONORMAL rotated basis Q in O(4) aligned to the canonical 4-simplex
    # (using standard Hadamard-like embedding of 4-simplex in R^5: v_i = e_i - (1/5)1, projected to R^4)
    # Wait: even simpler, check the slice tensors in the rational basis B!
    # sum_m W_int[a, m] * U_int_basis[:, m] * V[:, m]' = sum_b B[b, a] * S_4[b]  (Wait: Wn = B * W_scaled =>
    # S_4[b] = sum_m Wn[b,m] U1_m V_m' = sum_a B[b, a] * (sum_m W_scaled[a,m] U1_m V_m')!)
    # Let S_B[a] = sum_m W_int[a,m] U_int_basis[:,m] V[:,m]' = sum_b (B^{-1})[a, b] S_4[b]!
    # Note: since B' * B = (5/4) I_4 - (1/4) 1 1^T, (B^{-1})[a, :] are NOT orthogonal!
    # Let's check BOTH:
    # (a) Canonical orthogonal simplex in R^4: v_1=(1,1,1,1)/2? No, 5 vertices in R^4 have inner product -1/4:
    #     Use standard orthogonal coordinates:
    #     q1 = v1 (norm 1) -> actually use QR on V5[:, 1:4]!
    F_qr = qr(V5[:, 1:4])
    Q4 = Matrix(F_qr.Q)
    # Check rotated W_orth = Q4' * Wn
    # First check gauge-invariant traces & Frobenius norms of X_m = U1[:, m] * V[:, m]' (unit-norm W)!
    X_unit = [U1[:, m] * transpose(V[:, m]) for m in 1:15]
    tr_verts = [tr(X_unit[m]) for m in verts]
    tr_edges = [tr(X_unit[m]) for m in edges]
    frob_verts = [norm(X_unit[m]) for m in verts]
    frob_edges = [norm(X_unit[m]) for m in edges]
    @printf("  [S_4 4-simplex] 5 verts ||X_m||_F: %s\n", string(round.(frob_verts; digits=6)))
    @printf("  [S_4 4-simplex] 10 edges ||X_m||_F: %s\n", string(round.(frob_edges; digits=6)))
    @printf("  [S_4 4-simplex] |tr(X_m)| verts: %s | edges: %s\n",
            string(round.(abs.(tr_verts); digits=6)), string(round.(abs.(tr_edges); digits=6)))

    # Check if there is an exact linear combination in the 8D centralizer of S_4 = T_H (+) T_H^opp!
    # Recall S_4 splits cleanly into two 4x4 blocks: the (+1) and (-1) eigenspaces of J_1 J_2 J_3!
    S4 = canonical_sk_slices(4, Float64)
    vol = S4[2, :, :] * S4[3, :, :] * S4[4, :, :]
    # vol is exact signed permutation with eigenvalues (+1)^4 and (-1)^4!
    # Check block structure of X_m in the eigenbasis of vol!
    eig_v = eigen(Symmetric(vol))
    P_vol = eig_v.vectors  # orthogonal
    # Check how each X_m acts between the (+1) block (T_H) and (-1) block (T_H^opp)
    cross_norms = [norm((P_vol' * X_unit[m] * P_vol)[1:4, 5:8]) for m in 1:15]
    diag1_norms = [norm((P_vol' * X_unit[m] * P_vol)[1:4, 1:4]) for m in 1:15]
    diag2_norms = [norm((P_vol' * X_unit[m] * P_vol)[5:8, 5:8]) for m in 1:15]
    @printf("  [S_4 vol-blocks] verts: diag1=%.4f, diag2=%.4f, cross=%.4f\n",
            mean(diag1_norms[verts]), mean(diag2_norms[verts]), mean(cross_norms[verts]))
    @printf("  [S_4 vol-blocks] edges: diag1=%.4f, diag2=%.4f, cross=%.4f\n",
            mean(diag1_norms[edges]), mean(diag2_norms[edges]), mean(cross_norms[edges]))

    return Dict{String, Any}(
        "n_verts" => length(verts),
        "n_edges" => length(edges),
        "W_int_simplex_basis" => [W_int[a, :] for a in 1:4],
        "verts_frob_norms" => frob_verts,
        "edges_frob_norms" => frob_edges,
        "verts_abs_traces" => abs.(tr_verts),
        "edges_abs_traces" => abs.(tr_edges),
        "vol_block_verts_mean" => Dict("diag1" => mean(diag1_norms[verts]), "diag2" => mean(diag2_norms[verts]), "cross" => mean(cross_norms[verts])),
        "vol_block_edges_mean" => Dict("diag1" => mean(diag1_norms[edges]), "diag2" => mean(diag2_norms[edges]), "cross" => mean(cross_norms[edges])),
    )
end

"""
Compute exact projective symmetry order |Aut(W)| = |{pi in S_r : exists Q in O(k), s_m in {+-1}, Q w_m = s_m w_{pi(m)}}|
by backtracking over permutations preserving the absolute Gram matrix G_ij = |w_i . w_j| (and signed triple products).
"""
function projective_aut_order(W::Matrix{Float64}; tol::Float64=1e-4, cap::Int=100000)
    k, r = size(W)
    Wn = hcat([W[:, m] ./ norm(W[:, m]) for m in 1:r]...)
    G = abs.(transpose(Wn) * Wn)

    # Signature of each vertex: sorted row of G (rounded)
    sigs = [sort(round.(G[i, :]; digits=3)) for i in 1:r]
    # Group vertices by signature
    same_sig = [findall(j -> sigs[j] == sigs[i], 1:r) for i in 1:r]

    # Pick an ordered basis B_idx of k linearly independent columns of Wn with smallest signature buckets
    order_cands = sortperm(1:r, by = i -> length(same_sig[i]))
    basis_idx = Int[]
    for idx in order_cands
        cand = vcat(basis_idx, idx)
        if rank(Wn[:, cand]; atol=1e-6) == length(cand)
            push!(basis_idx, idx)
            length(basis_idx) == k && break
        end
    end
    @assert length(basis_idx) == k
    B = Wn[:, basis_idx]
    Binv = inv(B)

    # A projective automorphism is uniquely determined by the image of the basis_idx (with signs,
    # fixing sign of basis_idx[1] to +1 to avoid the global -I_k sign!).
    count_aut = 0
    chosen = zeros(Int, k)
    used = falses(r)

    function backtrack(pos::Int)
        count_aut >= cap && return
        if pos > k
            # Check all 2^(k-1) sign choices for chosen[2..k]
            B_img_base = Wn[:, chosen]
            for smask in 0:(1 << (k - 1)) - 1
                B_img = copy(B_img_base)
                for j in 2:k
                    if ((smask >> (j - 2)) & 1) == 1
                        B_img[:, j] .*= -1.0
                    end
                end
                # Candidate linear map Q = B_img * Binv; must be orthogonal!
                Q = B_img * Binv
                if norm(transpose(Q) * Q - Matrix{Float64}(I, k, k)) > tol * k
                    continue
                end
                # Check Q maps every column of Wn to +- some column of Wn (bijectively)
                QW = Q * Wn
                ok = true
                hit_cols = falses(r)
                for m in 1:r
                    # Match QW[:, m] against Wn
                    best_c = 0.0; best_j = 0
                    for j in 1:r
                        c = abs(dot(@view(QW[:, m]), @view(Wn[:, j])))
                        if c > best_c
                            best_c = c; best_j = j
                        end
                    end
                    if best_c < 1.0 - tol || hit_cols[best_j]
                        ok = false; break
                    end
                    hit_cols[best_j] = true
                end
                if ok
                    count_aut += 1
                    count_aut >= cap && return
                end
            end
            return
        end

        src = basis_idx[pos]
        for dst in same_sig[src]
            used[dst] && continue
            # Check pairwise |cos| with already chosen basis images
            compat = true
            for prev in 1:(pos - 1)
                if abs(G[src, basis_idx[prev]] - G[dst, chosen[prev]]) > tol
                    compat = false; break
                end
            end
            !compat && continue
            chosen[pos] = dst
            used[dst] = true
            backtrack(pos + 1)
            used[dst] = false
        end
    end

    backtrack(1)
    return count_aut, length(unique(sigs))
end

function polytope_audit(label::String, W::Matrix{Float64})
    k, r = size(W)
    Wn = hcat([W[:, m] ./ norm(W[:, m]) for m in 1:r]...)
    G = abs.(transpose(Wn) * Wn)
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
        sv = svdvals(hcat(@view(Wn[:, i]), @view(Wn[:, j]), @view(Wn[:, l])))
        sv[3] < 1e-6 && (n_coplanar += 1)
    end
    aut_ord, n_orbits_sig = projective_aut_order(W; tol=1e-3, cap=10000)
    @printf("  %-10s (k=%d, r=%2d): distinct|cos|=%2d, collinear=%d, orthog=%d, coplanar=%3d, |Aut(W)|=%d%s (sig_buckets=%d)\n",
            label, k, r, length(counts), n_collinear, n_orthog, n_coplanar,
            aut_ord, aut_ord >= 10000 ? "+" : "", n_orbits_sig)
    return Dict{String, Any}(
        "label" => label, "k" => k, "r" => r,
        "n_distinct_cos" => length(counts),
        "cos_histogram" => counts,
        "n_collinear_pairs" => n_collinear,
        "n_orthog_pairs" => n_orthog,
        "n_coplanar_triples" => n_coplanar,
        "projective_aut_order" => aut_ord,
        "aut_capped" => (aut_ord >= 10000),
        "signature_buckets" => n_orbits_sig,
    )
end

function main()
    out_dir = joinpath(@__DIR__, "results")
    mkpath(out_dir)

    run1_dir = joinpath(REPO_ROOT, "runs", "2026-12-06-octonion-clifford-lb-prototype", "results")
    run2_dir = joinpath(REPO_ROOT, "runs", "2026-12-06-octonion-complex-s5-and-s6-s7-ladder", "results")

    println("=== 1. S_5 (r=16) Exact 5-Cube Reconstruction ===")
    _, _, W5, U5, V5 = load_run001_factor(joinpath(run1_dir, "S5_r16_factors.json"))
    W5_int, U5_can, V5_can, err5 = align_s5_to_5cube(W5, U5, V5)
    @printf("  Aligned W to exact 5-cube {+1} x {-1,+1}^4: reconstruction err = %.3e\n", err5)
    s5_verified, s5_exact_payload, _ = reconstruct_s5_exact(W5_int, U5_can, V5_can)
    if s5_exact_payload !== nothing
        p5 = joinpath(out_dir, "S5_r16_exact_algebraic.json")
        open(p5, "w") do io
            JSON3.pretty(io, s5_exact_payload)
        end
        println("  Saved exact algebraic S_5 (r=16) to: $p5")
    end

    println("\n=== 2. S_4 (r=15) Exact 4-Simplex Reconstruction ===")
    _, _, W4, U4, V4 = load_run001_factor(joinpath(run1_dir, "S4_r15_factors.json"))
    s4_info = reconstruct_s4_simplex(W4, U4, V4)

    println("\n=== 3. Polytope & Symmetry Order Audit (S_4, S_5, S_6, S_7) ===")
    tb = JSON3.read(read(joinpath(run2_dir, "track_b_certified_factors.json"), String))
    W6, _, _ = unpack_real(Float64.(tb["S_6_R_r20"]["x_fp64"]), 6, 8, 8, 20)
    W7, _, _ = unpack_real(Float64.(tb["S_7_R_r22"]["x_fp64"]), 7, 8, 8, 22)

    poly = Dict{String, Any}(
        "S_4_r15" => polytope_audit("S_4_r15", W4),
        "S_5_r16" => polytope_audit("S_5_r16", W5),
        "S_6_r20" => polytope_audit("S_6_r20", W6),
        "S_7_r22" => polytope_audit("S_7_r22", W7),
    )

    out_path = joinpath(out_dir, "track_c_polytopes_and_exact.json")
    open(out_path, "w") do io
        JSON3.pretty(io, Dict(
            "S_5_exact_verified" => s5_verified,
            "S_4_simplex_diagnostics" => s4_info,
            "polytope_audits" => poly,
        ))
    end
    println("\nSaved Track C summary to: $out_path")
end

main()
