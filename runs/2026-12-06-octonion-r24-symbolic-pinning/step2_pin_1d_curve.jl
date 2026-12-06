#!/usr/bin/env julia
"""
Run 005 — Step 2: Trace the 1D Commutation Curve c(t), Pin Algebraic Points,
and Run LLL/PSLQ Minimal-Polynomial & Q(sqrt(5)) Recognition (100-digit BigFloat).

Also audits Hit 3's WH support and checks if any other branch has cleaner algebraic invariants.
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

# ==============================================================================
# Exact LLL-based Integer Relation / Minimal Polynomial Finder (100-digit BigFloat)
# ==============================================================================

"""
Simple LLL lattice basis reduction on integer columns of B (m x n Matrix{BigInt})
using exact BigFloat Gram-Schmidt (384 bits). Fast and exact for n <= 12.
"""
function lll_reduce(B_in::Matrix{BigInt}; delta::Float64=0.75)
    B = copy(B_in)
    m, n = size(B)

    function compute_gs(Bm::Matrix{BigInt})
        Bs = zeros(BigFloat, m, n)
        mu = zeros(BigFloat, n, n)
        Bnorm2 = zeros(BigFloat, n)
        for i in 1:n
            v = BigFloat.(Bm[:, i])
            for j in 1:(i - 1)
                mu[i, j] = dot(v, @view Bs[:, j]) / Bnorm2[j]
                v .-= mu[i, j] .* @view Bs[:, j]
            end
            Bs[:, i] = v
            Bnorm2[i] = dot(v, v)
        end
        return Bs, mu, Bnorm2
    end

    Bs, mu, Bnorm2 = compute_gs(B)
    k = 2
    while k <= n
        for j in (k - 1):-1:1
            if abs(mu[k, j]) > 0.5
                q = round(BigInt, mu[k, j])
                B[:, k] .-= q .* B[:, j]
                Bs, mu, Bnorm2 = compute_gs(B)
            end
        end
        if Bnorm2[k] >= (BigFloat(delta) - mu[k, k - 1]^2) * Bnorm2[k - 1]
            k += 1
        else
            B[:, k], B[:, k - 1] = B[:, k - 1], B[:, k]
            Bs, mu, Bnorm2 = compute_gs(B)
            k = max(k - 1, 2)
        end
    end
    return B
end

"""
Find small integer linear relation sum_i a_i v_i == 0 among BigFloat vector v using LLL
scaled by 10^scale_digits. Returns (found::Bool, coeffs::Vector{BigInt}, residual::Float64).
"""
function find_int_relation(v::Vector{BigFloat}; scale_digits::Int=70, max_coeff::Int=10^6, tol::Float64=1e-45)
    n = length(v)
    S = BigFloat(10)^scale_digits
    B = zeros(BigInt, n + 1, n)
    for i in 1:n
        B[i, i] = BigInt(1)
        B[n + 1, i] = round(BigInt, v[i] * S)
    end
    R = lll_reduce(B)
    # Check first few reduced columns
    best_res = Inf
    best_c = zeros(BigInt, n)
    for col in 1:n
        c = R[1:n, col]
        all(iszero, c) && continue
        maximum(abs.(c)) > max_coeff && continue
        res = abs(sum(BigFloat(c[i]) * v[i] for i in 1:n))
        rf = Float64(res)
        if rf < best_res
            best_res = rf
            best_c = c
        end
    end
    if best_res < tol
        # Canonicalize sign of last nonzero coeff
        nz = findlast(!iszero, best_c)
        if nz !== nothing && best_c[nz] < 0
            best_c .= -best_c
        end
        return true, best_c, best_res
    end
    return false, best_c, best_res
end

function recognize_algebraic(x::BigFloat; max_deg::Int=4)
    # 1. Check Q(sqrt(5)) linear relation: a + b*sqrt(5) + c*x == 0
    s5 = sqrt(BigFloat(5))
    ok5, c5, r5 = find_int_relation([BigFloat(1), s5, x]; scale_digits=70, max_coeff=100000, tol=1e-45)
    if ok5 && c5[3] != 0
        return @sprintf("Q(sqrt(5)): (%s + %s*sqrt(5)) / %s (res=%.1e)",
                        string(-c5[1]), string(-c5[2]), string(c5[3]), r5)
    end
    # 2. Check minimal polynomial over Q up to max_deg
    for d in 1:max_deg
        pows = [x^k for k in 0:d]
        ok, c, r = find_int_relation(pows; scale_digits=70, max_coeff=100000, tol=1e-45)
        if ok && c[d + 1] != 0
            return "deg-$d over Q: coeffs(x^0..x^$d)=$(Int.(c)) (res=$(@sprintf("%.1e", r)))"
        end
    end
    # 3. Check quadratic over Q(sqrt(5)): (a0 + b0*s5) + (a1 + b1*s5)*x + (a2 + b2*s5)*x^2 == 0
    basis_q2 = [BigFloat(1), s5, x, x * s5, x^2, x^2 * s5]
    okq2, cq2, rq2 = find_int_relation(basis_q2; scale_digits=70, max_coeff=50000, tol=1e-40)
    if okq2 && (cq2[5] != 0 || cq2[6] != 0)
        return "quad over Q(sqrt(5)): coeffs=$(Int.(cq2)) (res=$(@sprintf("%.1e", rq2)))"
    end
    return "NONE (up to deg-$max_deg/Q or quad/Q(sqrt5))"
end

# ==============================================================================
# Helpers for 12-scalar commutation curve
# ==============================================================================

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

function build_exact_Xhat_bf(S_list)
    p = joinpath(REPO_ROOT, "runs", "2026-12-06-octonion-complex-s6-s7-and-polytopes",
                 "results", "S5_r16_exact_algebraic.json")
    d = JSON3.read(read(p, String))
    W5 = [Int(d["W_5cube"][s][m]) for s in 1:5, m in 1:16]
    U5 = [eval_qsqrt5_bf(d["U_exact_qsqrt5"][i][m]) for i in 1:8, m in 1:16]
    V5 = [eval_qsqrt5_bf(d["V_exact_qsqrt5"][j][m]) for j in 1:8, m in 1:16]
    X = [U5[:, m] * transpose(V5[:, m]) for m in 1:16]
    Xhat = Vector{Matrix{BigFloat}}(undef, length(S_list))
    for (j, S_bits) in enumerate(S_list)
        M = zeros(BigFloat, 8, 8)
        for m in 1:16
            chi = 1
            for b in S_bits; chi *= W5[b + 1, m]; end
            M .+= BigFloat(chi) .* X[m]
        end
        Xhat[j] = M
    end
    return W5, Xhat
end

function build_R_bf(c::Matrix{BigFloat}, L_rem::Vector{Matrix{BigFloat}}, Xhat::Vector{Matrix{BigFloat}})
    return [L_rem[a] .- sum(c[a, j] .* Xhat[j] for j in 1:4) for a in 1:3]
end

function comm_res_bf(c_vec::Vector{BigFloat}, L_rem, Xhat)
    c = reshape(c_vec, 3, 4)
    R = build_R_bf(c, L_rem, Xhat)
    R0 = R[1] .+ (BigFloat(3) / BigFloat(10)) .* R[2] .- (BigFloat(2) / BigFloat(10)) .* R[3]
    R0_inv = inv(R0)
    M1 = R0_inv * R[1]; M2 = R0_inv * R[2]; M3 = R0_inv * R[3]
    return vcat(vec(M1*M2 - M2*M1), vec(M1*M3 - M3*M1), vec(M2*M3 - M3*M2))
end

function comm_jac_bf(c_vec::Vector{BigFloat}, L_rem, Xhat)
    eps = BigFloat("1e-60")
    f0 = comm_res_bf(c_vec, L_rem, Xhat)
    J = zeros(BigFloat, length(f0), 12)
    cp = copy(c_vec); cm = copy(c_vec)
    for k in 1:12
        cp[k] = c_vec[k] + eps; cm[k] = c_vec[k] - eps
        J[:, k] = (comm_res_bf(cp, L_rem, Xhat) .- comm_res_bf(cm, L_rem, Xhat)) ./ (BigFloat(2) * eps)
        cp[k] = c_vec[k]; cm[k] = c_vec[k]
    end
    return f0, J
end

"""
Solve [M_a(c), M_b(c)] = 0 PLUS one scalar constraint g(c) = 0 in BigFloat (384 bits)!
"""
function solve_pinned_bf(c_init::Vector{BigFloat}, L_rem, Xhat, g_func; steps::Int=20)
    c_vec = copy(c_init)
    eps = BigFloat("1e-60")
    for st in 1:steps
        f_comm, J_comm = comm_jac_bf(c_vec, L_rem, Xhat)
        g0 = g_func(c_vec)
        # FD gradient of g
        grad_g = zeros(BigFloat, 1, 12)
        cp = copy(c_vec); cm = copy(c_vec)
        for k in 1:12
            cp[k] = c_vec[k] + eps; cm[k] = c_vec[k] - eps
            grad_g[1, k] = (g_func(cp) - g_func(cm)) / (BigFloat(2) * eps)
            cp[k] = c_vec[k]; cm[k] = c_vec[k]
        end
        f_all = vcat(f_comm, [g0])
        J_all = vcat(J_comm, grad_g)
        fn = norm(f_all)
        if fn < BigFloat("1e-100")
            return c_vec, fn, true
        end
        JTJ = transpose(J_all) * J_all
        rhs = -(transpose(J_all) * f_all)
        mu = max(fn * fn * BigFloat("1e-8"), BigFloat("1e-220"))
        for i in 1:12; JTJ[i, i] += mu; end
        dc = JTJ \ rhs
        # Backtracking line search if step is large
        alpha = BigFloat(1)
        for _ in 1:8
            c_tr = c_vec .+ alpha .* dc
            try
                ft = norm(vcat(comm_res_bf(c_tr, L_rem, Xhat), [g_func(c_tr)]))
                if ft < fn
                    c_vec = c_tr
                    break
                end
            catch
            end
            alpha /= BigFloat(2)
        end
    end
    fn = norm(vcat(comm_res_bf(c_vec, L_rem, Xhat), [g_func(c_vec)]))
    return c_vec, fn, (fn < BigFloat("1e-90"))
end

"""
Compute exact Faddeev-LeVerrier characteristic polynomial coefficients of an 8x8 BigFloat matrix M:
  det(lam I - M) = lam^8 + p_1 lam^7 + ... + p_8
"""
function charpoly_bf(M::Matrix{BigFloat})
    n = size(M, 1)
    p = zeros(BigFloat, n + 1)
    p[1] = BigFloat(1)
    B = copy(M)
    for k in 1:n
        pk = -tr(B) / BigFloat(k)
        p[k + 1] = pk
        if k < n
            B = M * (B .+ pk .* Matrix{BigFloat}(I, n, n))
        end
    end
    return p
end

function main()
    setprecision(BigFloat, 384)
    S_list = ([1, 3], [2, 3], [1, 3, 4], [2, 3, 4])
    W5_int, Xhat_bf = build_exact_Xhat_bf(S_list)
    S8_bf = canonical_sk_slices(8, BigFloat)
    L_rem_bf = [S8_bf[a + 5, :, :] for a in 1:3]

    # Load Hit 1 polished c_bf from Step 1
    st1 = JSON3.read(read(joinpath(@__DIR__, "results", "step1_commutation_manifold.json"), String))
    c_hit1 = [parse(BigFloat, String(st1["hit_1"]["c_bf_strings"][a][j])) for a in 1:3, j in 1:4]
    c0 = vec(c_hit1)

    println("=== 1. Tangent Vector Analysis of 1D Commutation Curve (d_fam = 1) ===")
    _, J0 = comm_jac_bf(c0, L_rem_bf, Xhat_bf)
    F0 = svd(Float64.(J0); full=true)
    v_null = BigFloat.(F0.V[:, 12])
    println("  Null tangent vector v_null (3x4):")
    v_mat = reshape(v_null, 3, 4)
    for a in 1:3
        @printf("    a=%d: [%+.6f, %+.6f, %+.6f, %+.6f]\n",
                a, Float64(v_mat[a,1]), Float64(v_mat[a,2]), Float64(v_mat[a,3]), Float64(v_mat[a,4]))
    end
    # Check d(G_c)/dt along v_null!
    G0 = transpose(c_hit1) * c_hit1
    dG = transpose(v_mat) * c_hit1 .+ transpose(c_hit1) * v_mat
    @printf("  ||d(G_c)/dt||_F = %.6e  ==> G_c is %s along the 1D curve!\n",
            Float64(norm(dG)), Float64(norm(dG)) < 1e-10 ? "CONSTANT (pure SO(3) subgroup!)" : "VARYING (genuine internal DOF!)")

    println("\n=== 2. Algebraic Recognition (LLL/PSLQ) on Hit 1 Invariants G_c ===")
    for (lbl, val) in [
        ("G[1,1]=||c1||^2", G0[1,1]),
        ("G[2,2]=||c2||^2", G0[2,2]),
        ("G[1,2]=c1.c2",    G0[1,2]),
        ("G[1,3]=c1.c3",    G0[1,3]),
        ("G[1,4]=c1.c4",    G0[1,4]),
        ("G[2,3]=c2.c3",    G0[2,3]),
        ("tr(G_c)",         tr(G0)),
        ("G[1,1]+G[2,2]",   G0[1,1] + G0[2,2]),
    ]
        println("  $lbl = $(@sprintf("%.15f", Float64(val)))  -->  ", recognize_algebraic(val))
    end

    # Also check Hit 3's true active WH characters!
    seeds_path = joinpath(REPO_ROOT, "work", "run005_tmp", "run004_b3_seeds", "frozen_warm_starts.json")
    seeds_d = JSON3.read(read(seeds_path, String))
    println("\n=== 3. Active WH Characters Across All 10 Run 004 Frozen S_5+8 Hits ===")
    for h in 1:10
        x = Float64.(seeds_d["r24_seeds"][h])
        W, _, _ = unpack_real(x, 8, 8, 8, 24)
        C = W[6:8, 1:16]
        active = String[]
        for mask in 0:15
            S_bits = [b for b in 1:4 if ((mask >> (b - 1)) & 1) == 1]
            ch = zeros(3)
            for m in 1:16
                chi = 1.0
                for b in S_bits; chi *= W5_int[b + 1, m]; end
                ch .+= chi .* C[:, m]
            end
            ch ./= 16.0
            if norm(ch) > 1e-4
                push!(active, "$(S_bits)($(round(norm(ch); digits=3)))")
            end
        end
        println("  Hit $h: ", join(active, ", "))
    end

    println("\n=== 4. Pinning the 1D Curve c(t) to Clean Algebraic Constraints ===")
    pins = [
        ("G[1,3] == 0 (c1 perp c3)",  cv -> begin cm = reshape(cv,3,4); dot(cm[:,1], cm[:,3]) end),
        ("c[1,3] == 0",               cv -> reshape(cv,3,4)[1,3]),
        ("c[2,1] == 0",               cv -> reshape(cv,3,4)[2,1]),
        ("c[3,3] == 0",               cv -> reshape(cv,3,4)[3,3]),
        ("c[1,1] == 1",               cv -> reshape(cv,3,4)[1,1] - BigFloat(1)),
        ("G[1,1] == G[2,2]",          cv -> begin cm = reshape(cv,3,4); dot(cm[:,1],cm[:,1]) - dot(cm[:,2],cm[:,2]) end),
        ("G[2,3] == 0 (c2 perp c3)",  cv -> begin cm = reshape(cv,3,4); dot(cm[:,2], cm[:,3]) end),
        ("c[1,4] == -c[1,2]",         cv -> reshape(cv,3,4)[1,4] + reshape(cv,3,4)[1,2]),
    ]

    pin_results = Dict{String, Any}()
    for (pname, gfun) in pins
        c_pin, err_pin, ok = solve_pinned_bf(c0, L_rem_bf, Xhat_bf, gfun; steps=25)
        if !ok
            @printf("  Pin %-26s -> FAILED (res=%.2e)\n", pname, Float64(err_pin))
            pin_results[pname] = Dict("converged" => false, "res" => Float64(err_pin))
            continue
        end
        cm = reshape(c_pin, 3, 4)
        R_p = build_R_bf(cm, L_rem_bf, Xhat_bf)
        R_f64 = [Float64.(Ra) for Ra in R_p]
        M2_f64 = R_f64[1] \ R_f64[2]
        M3_f64 = R_f64[1] \ R_f64[3]
        e2 = eigen(M2_f64); e3 = eigen(M3_f64)
        all_real = (maximum(abs.(imag.(e2.values))) < 1e-8) && (maximum(abs.(imag.(e3.values))) < 1e-8)
        Gp = transpose(cm) * cm
        @printf("  Pin %-26s -> OK (res=%.1e, real_eigs=%s) | G11=%.8f G22=%.8f G12=%.8f G13=%.8f G14=%.8f G23=%.8f\n",
                pname, Float64(err_pin), string(all_real),
                Float64(Gp[1,1]), Float64(Gp[2,2]), Float64(Gp[1,2]),
                Float64(Gp[1,3]), Float64(Gp[1,4]), Float64(Gp[2,3]))
        # Check algebraic recognition of Gp[1,1], Gp[2,2], cm[1,1], and charpoly(M2) coeffs!
        rec_g11 = recognize_algebraic(Gp[1,1]; max_deg=4)
        rec_g22 = recognize_algebraic(Gp[2,2]; max_deg=4)
        rec_c11 = recognize_algebraic(cm[1,1]; max_deg=4)
        M2_bf = inv(R_p[1]) * R_p[2]
        cp2 = charpoly_bf(M2_bf)
        rec_tr = recognize_algebraic(-cp2[2]; max_deg=4)
        rec_det = recognize_algebraic(cp2[9]; max_deg=4)
        println("    LLL: G11 -> $rec_g11 | G22 -> $rec_g22")
        println("    LLL: c11 -> $rec_c11 | tr(M2) -> $rec_tr | det(M2) -> $rec_det")
        pin_results[pname] = Dict(
            "converged" => true, "res" => Float64(err_pin), "all_real_eigs" => all_real,
            "c_f64" => [[Float64(cm[a,j]) for j in 1:4] for a in 1:3],
            "G_f64" => [[Float64(Gp[i,j]) for j in 1:4] for i in 1:4],
            "lll_G11" => rec_g11, "lll_G22" => rec_g22, "lll_c11" => rec_c11,
            "lll_trM2" => rec_tr, "lll_detM2" => rec_det,
        )
    end

    out_dir = joinpath(@__DIR__, "results")
    open(joinpath(out_dir, "step2_pinning_and_lll.json"), "w") do io
        JSON3.pretty(io, Dict(
            "dG_dt_norm" => Float64(norm(dG)),
            "G_c_constant_along_1d_curve" => (Float64(norm(dG)) < 1e-10),
            "pins" => pin_results,
        ))
    end
    println("\nSaved Step 2 results to: $(joinpath(out_dir, "step2_pinning_and_lll.json"))")
end

main()
