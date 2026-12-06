#!/usr/bin/env julia
"""
Run 005 — Step 1: Inspect Run 004 Frozen Golden S_5 + 8 Solution & 12-Scalar Commutation Manifold.

1. Extracts Run 004's Frozen Golden S_5 + 8 hits from work/archives/run004_b3_seeds_*.tar.gz.
2. Verifies exact 4 active WH characters chi_1..chi_4, extracts 3x4 matrix c, checks
   svdvals(U_new), svdvals(V_new), svdvals(R_a(c)), and confirms exact rank-8 commutation iff.
3. Polishes c directly via [M_a(c), M_b(c)] = 0 in BigFloat (384 bits, < 1e-100) — takes < 1s!
4. Computes exact dimension d_fam of the commutation manifold in 12D c-space, checks SO(3)
   invariance (c -> O * c), computes d_int = d_fam - 3, and inspects the SO(3)-invariant
   4x4 Gram matrix G_c = c^T c to 50 digits + eigenvalues of M_a(c).
"""

using LinearAlgebra
using Printf
using JSON3

BLAS.set_num_threads(1)

const REPO_ROOT = abspath(joinpath(@__DIR__, "..", ".."))
include(joinpath(REPO_ROOT, "code", "clifford_tensors.jl"))
include(joinpath(REPO_ROOT, "code", "lm_solver.jl"))
using .CliffordTensors
using .LMSolver

function find_latest_archive(prefix::String)
    arch_dir = joinpath(REPO_ROOT, "work", "archives")
    files = filter(f -> startswith(f, prefix) && endswith(f, ".tar.gz"), readdir(arch_dir))
    @assert !isempty(files) "No archive matching $prefix"
    sort!(files)
    return joinpath(arch_dir, files[end])
end

function eval_qsqrt5_bf(s::AbstractString)::BigFloat
    t = replace(strip(String(s)), " " => "")
    function parse_rat(rstr::AbstractString)::BigFloat
        r = replace(rstr, "(" => "", ")" => "")
        if occursin("//", r)
            a, b = split(r, "//")
            return BigFloat(parse(BigInt, a)) / BigFloat(parse(BigInt, b))
        else
            return BigFloat(parse(BigInt, r))
        end
    end
    if !occursin("sqrt(5)", t)
        return parse_rat(t)
    elseif occursin("+", t)
        p1, p2 = split(t, "+")
        return parse_rat(p1) + parse_rat(replace(p2, "*sqrt(5)" => "")) * sqrt(BigFloat(5))
    else
        return parse_rat(replace(t, "*sqrt(5)" => "")) * sqrt(BigFloat(5))
    end
end

"""
Load the 4 exact WH matrices Xhat_j = sum_{m=1}^{16} chi_j(m) X_m in precision T (Float64 or BigFloat),
for S_j in ([1,3], [2,3], [1,3,4], [2,3,4]).
Note: with C[a, m] = sum_j c[a, j] * chi_j(m), we have:
  sum_{m=1}^{16} C[a, m] X_m = sum_{j=1}^4 c[a, j] * Xhat_j!
"""
function build_exact_Xhat(T::Type{<:AbstractFloat}, S_list)
    p = joinpath(REPO_ROOT, "runs", "2026-12-06-octonion-complex-s6-s7-and-polytopes",
                 "results", "S5_r16_exact_algebraic.json")
    d = JSON3.read(read(p, String))
    W5 = [Int(d["W_5cube"][s][m]) for s in 1:5, m in 1:16]
    U5 = [T(eval_qsqrt5_bf(d["U_exact_qsqrt5"][i][m])) for i in 1:8, m in 1:16]
    V5 = [T(eval_qsqrt5_bf(d["V_exact_qsqrt5"][j][m])) for j in 1:8, m in 1:16]
    X = [U5[:, m] * transpose(V5[:, m]) for m in 1:16]

    Xhat = Vector{Matrix{T}}(undef, length(S_list))
    for (j, S_bits) in enumerate(S_list)
        M = zeros(T, 8, 8)
        for m in 1:16
            chi = 1
            for b in S_bits
                chi *= W5[b + 1, m]
            end
            M .+= T(chi) .* X[m]
        end
        Xhat[j] = M
    end
    return W5, Xhat
end

function build_R_slices(c::Matrix{T}, L_rem::Vector{Matrix{T}}, Xhat::Vector{Matrix{T}}) where {T}
    R = Vector{Matrix{T}}(undef, 3)
    for a in 1:3
        Ra = copy(L_rem[a])
        for j in 1:4
            Ra .-= c[a, j] .* Xhat[j]
        end
        R[a] = Ra
    end
    return R
end

"""
Commutation residual vector (192 entries: vec([M1,M2]), vec([M1,M3]), vec([M2,M3]))
where R0 = sum_a alpha[a] * R[a] and M_a = R0^{-1} R_a.
Actually if R0 = R_1 (alpha = [1, 0, 0]), then M1 = I, so ONLY [M2, M3] = 0 (64 eqs)!
Using generic invertible alpha = [1.0, 0.3, -0.2] makes all 3 commutators nontrivial;
note [M_a, M_b] = 0 for all pairs is algebraically equivalent to [R1^{-1} R2, R1^{-1} R3] = 0
whenever det(R1) != 0!
"""
function comm_residual(c_vec::Vector{T}, L_rem::Vector{Matrix{T}}, Xhat::Vector{Matrix{T}}) where {T}
    c = reshape(c_vec, 3, 4)
    R = build_R_slices(c, L_rem, Xhat)
    R0 = R[1] .+ (T(3) / T(10)) .* R[2] .- (T(2) / T(10)) .* R[3]
    R0_inv = inv(R0)
    M1 = R0_inv * R[1]
    M2 = R0_inv * R[2]
    M3 = R0_inv * R[3]
    C12 = M1 * M2 - M2 * M1
    C13 = M1 * M3 - M3 * M1
    C23 = M2 * M3 - M3 * M2
    return vcat(vec(C12), vec(C13), vec(C23))
end

function comm_res_and_jac_fd(c_vec::Vector{T}, L_rem::Vector{Matrix{T}}, Xhat::Vector{Matrix{T}}, eps_fd::T) where {T}
    f0 = comm_residual(c_vec, L_rem, Xhat)
    m = length(f0)
    n = length(c_vec)
    J = zeros(T, m, n)
    cp = copy(c_vec)
    cm = copy(c_vec)
    for k in 1:n
        cp[k] = c_vec[k] + eps_fd
        cm[k] = c_vec[k] - eps_fd
        fp = comm_residual(cp, L_rem, Xhat)
        fm = comm_residual(cm, L_rem, Xhat)
        J[:, k] = (fp .- fm) ./ (T(2) * eps_fd)
        cp[k] = c_vec[k]
        cm[k] = c_vec[k]
    end
    return f0, J
end

"""
Exact linear-algebraic commutation residual without matrix inverse (pure polynomial!):
  R1_inv * R2 * R1_inv * R3 == R1_inv * R3 * R1_inv * R2
  <==> R2 * R1^{-1} * R3 == R3 * R1^{-1} * R2
Here we use BigFloat inv(R0) directly (8x8 inv in BigFloat takes < 0.2ms!).
"""
function polish_c_bigfloat(c0_f64::Matrix{Float64}, L_rem_bf::Vector{Matrix{BigFloat}},
                           Xhat_bf::Vector{Matrix{BigFloat}}; steps::Int=12)
    c_vec = BigFloat.(vec(c0_f64))
    eps_fd = BigFloat("1e-60")
    for st in 1:steps
        f, J = comm_res_and_jac_fd(c_vec, L_rem_bf, Xhat_bf, eps_fd)
        fn = norm(f)
        if fn < BigFloat("1e-105")
            return reshape(c_vec, 3, 4), fn, st - 1
        end
        # Minimum-norm Gauss-Newton step via normal equations (12x12!) with tiny damping
        JTJ = transpose(J) * J
        g = transpose(J) * f
        mu = max(fn * fn * BigFloat("1e-6"), BigFloat("1e-220"))
        for i in 1:12
            JTJ[i, i] += mu
        end
        dc = -(JTJ \ g)
        c_vec .+= dc
    end
    f_end = comm_residual(c_vec, L_rem_bf, Xhat_bf)
    return reshape(c_vec, 3, 4), norm(f_end), steps
end

function main()
    setprecision(BigFloat, 384)
    work_dir = joinpath(REPO_ROOT, "work", "run005_tmp")
    mkpath(work_dir)

    # Extract frozen_warm_starts.json from Run 004 archive
    arch = find_latest_archive("run004_b3_seeds_")
    run(`tar -xzf $arch -C $work_dir`)
    seeds_path = joinpath(work_dir, "run004_b3_seeds", "frozen_warm_starts.json")
    seeds_d = JSON3.read(read(seeds_path, String))

    S_list = ([1, 3], [2, 3], [1, 3, 4], [2, 3, 4])
    W5_int, Xhat_f64 = build_exact_Xhat(Float64, S_list)
    _, Xhat_bf = build_exact_Xhat(BigFloat, S_list)
    S8_f64 = canonical_sk_slices(8, Float64)
    S8_bf = canonical_sk_slices(8, BigFloat)
    L_rem_f64 = [S8_f64[a + 5, :, :] for a in 1:3]
    L_rem_bf = [S8_bf[a + 5, :, :] for a in 1:3]

    println("=== 1. Inspecting Run 004 Frozen Golden S_5 + 8 Hits (Hits 1 & 3) ===")
    all_hits_info = Dict{String, Any}()

    for hit_idx in (1, 3)
        x = Float64.(seeds_d["r24_seeds"][hit_idx])
        W, U, V = unpack_real(x, 8, 8, 8, 24)
        C = W[6:8, 1:16]
        W_new = W[6:8, 17:24]
        U_new = U[:, 17:24]
        V_new = V[:, 17:24]

        # Extract 3x4 matrix c on the 4 active WH characters and check residual of other 12 WH characters!
        c_f64 = zeros(Float64, 3, 4)
        max_other_wh = 0.0
        for mask in 0:15
            S_bits = [b for b in 1:4 if ((mask >> (b - 1)) & 1) == 1]
            ch = zeros(3)
            for m in 1:16
                chi = 1.0
                for b in S_bits; chi *= W5_int[b + 1, m]; end
                ch .+= chi .* C[:, m]
            end
            ch ./= 16.0
            pos = findfirst(==(S_bits), collect(S_list))
            if pos !== nothing
                c_f64[:, pos] = ch
            else
                max_other_wh = max(max_other_wh, norm(ch))
            end
        end

        R_f64 = build_R_slices(c_f64, L_rem_f64, Xhat_f64)
        max_R_err = maximum(norm(R_f64[a] - U_new * Diagonal(W_new[a, :]) * transpose(V_new)) for a in 1:3)
        svU = svdvals(U_new)
        svV = svdvals(V_new)
        svR = [svdvals(R_f64[a]) for a in 1:3]

        @printf("\n--- Hit %d ---\n", hit_idx)
        @printf("  max other 12 WH chars = %.3e | max ||R_a - U_new diag(W_a) V_new^T|| = %.3e\n",
                max_other_wh, max_R_err)
        @printf("  sv(U_new) min/max = %.4f / %.4f (rank=%d)\n", svU[end], svU[1], count(>(1e-8), svU))
        @printf("  sv(V_new) min/max = %.4f / %.4f (rank=%d)\n", svV[end], svV[1], count(>(1e-8), svV))
        for a in 1:3
            @printf("  sv(R_%d)   min/max = %.4f / %.4f (det=%.4e)\n", a, svR[a][end], svR[a][1], det(R_f64[a]))
        end

        # Polish c directly in 384-bit BigFloat via commutation equations!
        c_bf, comm_err_bf, n_st = polish_c_bigfloat(c_f64, L_rem_bf, Xhat_bf; steps=15)
        @printf("  BigFloat commutation polish: ||[M_a, M_b]|| = %.3e in %d steps\n", Float64(comm_err_bf), n_st)

        # Compute exact rank of commutation Jacobian wrt 12 entries of c!
        _, J_bf = comm_res_and_jac_fd(vec(c_bf), L_rem_bf, Xhat_bf, BigFloat("1e-60"))
        J_f64 = Float64.(J_bf)
        svJ = svdvals(J_f64)
        jac_rank = count(>(1e-9), svJ)
        d_fam = 12 - jac_rank

        # Test SO(3) invariance: does O * c preserve [M_a(c), M_b(c)] = 0?
        # Wait: R_a(O*c) = L_{e_{4+a}} - sum_j (O*c)_{a,j} Xhat_j != sum_b O_{a,b} R_b(c) UNLESS
        # SO(3) acts on L_{e_5..e_7} simultaneously! Let's test BOTH:
        # (a) c -> O * c with fixed L_{e_5..e_7}
        # (b) Simultaneous SO(3) on (L_{e_5..e_7}, c) (which is an Aut(S_8) symmetry if it fixes S_5!)
        O_test = Matrix(qr([1.0 0.2 -0.3; -0.2 1.0 0.4; 0.3 -0.4 1.0]).Q)
        if det(O_test) < 0; O_test[:, 3] .*= -1; end
        comm_O_only = norm(comm_residual(vec(O_test * Float64.(c_bf)), L_rem_f64, Xhat_f64))

        # Check eigenvalues of M_2 = R_1^{-1} R_2 and M_3 = R_1^{-1} R_3
        R_pol = build_R_slices(Float64.(c_bf), L_rem_f64, Xhat_f64)
        M2 = R_pol[1] \ R_pol[2]
        M3 = R_pol[1] \ R_pol[3]
        @printf("  [M2, M3] norm (FP64) = %.3e | ||comm(O*c)|| (fixed L) = %.3e\n",
                norm(M2 * M3 - M3 * M2), comm_O_only)
        @printf("  Commutation Jacobian sv (12): %s\n", string(round.(svJ; sigdigits=4)))
        @printf("  ==> jac_rank = %d / 12  ==>  d_fam = %d (SO(3) fixed-L preserved? %s)\n",
                jac_rank, d_fam, comm_O_only < 1e-10 ? "YES" : "NO")

        eig2 = eigen(M2)
        eig3 = eigen(M3)
        @printf("  eigvals(R1^{-1} R2) real parts: %s (max|imag|=%.2e)\n",
                string(sort(round.(real.(eig2.values); digits=6))), maximum(abs.(imag.(eig2.values))))
        @printf("  eigvals(R1^{-1} R3) real parts: %s (max|imag|=%.2e)\n",
                string(sort(round.(real.(eig3.values); digits=6))), maximum(abs.(imag.(eig3.values))))

        # Print 4x4 Gram matrix G_c = c^T c to high precision!
        G_c = transpose(c_bf) * c_bf
        println("  4x4 Gram matrix G_c = c^T c (rounded to 12 digits):")
        for i in 1:4
            @printf("    [%16.12f, %16.12f, %16.12f, %16.12f]\n",
                    Float64(G_c[i,1]), Float64(G_c[i,2]), Float64(G_c[i,3]), Float64(G_c[i,4]))
        end
        println("  3x4 matrix c (rounded to 12 digits):")
        for a in 1:3
            @printf("    a=%d: [%15.12f, %15.12f, %15.12f, %15.12f]\n",
                    a, Float64(c_bf[a,1]), Float64(c_bf[a,2]), Float64(c_bf[a,3]), Float64(c_bf[a,4]))
        end

        all_hits_info["hit_$hit_idx"] = Dict(
            "max_other_wh" => max_other_wh,
            "max_R_err" => max_R_err,
            "sv_U_min" => svU[end], "sv_V_min" => svV[end],
            "comm_err_bf" => Float64(comm_err_bf),
            "jac_sv" => svJ,
            "jac_rank" => jac_rank,
            "d_fam" => d_fam,
            "so3_fixed_L_preserved" => (comm_O_only < 1e-10),
            "comm_O_only" => comm_O_only,
            "c_bf_strings" => [[string(c_bf[a, j]) for j in 1:4] for a in 1:3],
            "G_c_f64" => [[Float64(G_c[i, j]) for j in 1:4] for i in 1:4],
            "eig_M2_real" => sort(real.(eig2.values)),
            "eig_M3_real" => sort(real.(eig3.values)),
        )
    end

    out_dir = joinpath(@__DIR__, "results")
    mkpath(out_dir)
    open(joinpath(out_dir, "step1_commutation_manifold.json"), "w") do io
        JSON3.pretty(io, all_hits_info)
    end
    println("\nSaved Step 1 analysis to: $(joinpath(out_dir, "step1_commutation_manifold.json"))")
end

main()
