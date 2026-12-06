#!/usr/bin/env julia
"""
Run 005 — Step 2b: Predictor-Corrector Continuation Along the 1D Curve c(t) to the
Exact Symmetric Point ||c_1|| == ||c_2|| == ||c_3|| == ||c_4|| (and Clean Algebraic Pins).
"""

using LinearAlgebra
using Printf
using JSON3

BLAS.set_num_threads(1)

const REPO_ROOT = abspath(joinpath(@__DIR__, "..", ".."))
include(joinpath(REPO_ROOT, "code", "clifford_tensors.jl"))
using .CliffordTensors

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

function find_int_relation(v::Vector{BigFloat}; scale_digits::Int=80, max_coeff::Int=10^7, tol::Float64=1e-45)
    n = length(v)
    S = BigFloat(10)^scale_digits
    B = zeros(BigInt, n + 1, n)
    for i in 1:n
        B[i, i] = BigInt(1)
        B[n + 1, i] = round(BigInt, v[i] * S)
    end
    R = lll_reduce(B)
    best_res = Inf
    best_c = zeros(BigInt, n)
    for col in 1:n
        c = R[1:n, col]
        all(iszero, c) && continue
        maximum(abs.(c)) > max_coeff && continue
        rf = Float64(abs(sum(BigFloat(c[i]) * v[i] for i in 1:n)))
        if rf < best_res
            best_res = rf
            best_c = c
        end
    end
    if best_res < tol
        nz = findlast(!iszero, best_c)
        if nz !== nothing && best_c[nz] < 0; best_c .= -best_c; end
        return true, best_c, best_res
    end
    return false, best_c, best_res
end

function recognize_alg(x::BigFloat)
    s5 = sqrt(BigFloat(5))
    # 1. Q(sqrt(5))
    ok5, c5, r5 = find_int_relation([BigFloat(1), s5, x]; scale_digits=75, max_coeff=500000, tol=1e-45)
    if ok5 && c5[3] != 0
        return @sprintf("Q(sqrt(5)): (%s + %s*s5)/%s (%.1e)", string(-c5[1]), string(-c5[2]), string(c5[3]), r5)
    end
    # 2. deg 1..6 over Q
    for d in 1:6
        ok, c, r = find_int_relation([x^k for k in 0:d]; scale_digits=75, max_coeff=500000, tol=1e-40)
        if ok && c[d + 1] != 0
            return "deg-$d/Q: $(Int.(c)) ($(@sprintf("%.1e", r)))"
        end
    end
    # 3. deg 2..3 over Q(sqrt(5))
    for d in 2:3
        basis = BigFloat[]
        for k in 0:d
            push!(basis, x^k); push!(basis, x^k * s5)
        end
        ok, c, r = find_int_relation(basis; scale_digits=75, max_coeff=200000, tol=1e-35)
        if ok && (c[2*d + 1] != 0 || c[2*d + 2] != 0)
            return "deg-$d/Q(s5): $(Int.(c)) ($(@sprintf("%.1e", r)))"
        end
    end
    return "NONE (up to deg-6/Q, deg-3/Q(s5))"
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
            for b in S_bits; chi *= W5[b + 1, m]; end
            M .+= T(chi) .* X[m]
        end
        Xhat[j] = M
    end
    return Xhat
end

function comm_res(c_vec::Vector{T}, L_rem, Xhat) where {T}
    c = reshape(c_vec, 3, 4)
    R = [L_rem[a] .- sum(c[a, j] .* Xhat[j] for j in 1:4) for a in 1:3]
    R0 = R[1] .+ (T(3) / T(10)) .* R[2] .- (T(2) / T(10)) .* R[3]
    R0_inv = inv(R0)
    M1 = R0_inv * R[1]; M2 = R0_inv * R[2]; M3 = R0_inv * R[3]
    return vcat(vec(M1*M2 - M2*M1), vec(M1*M3 - M3*M1), vec(M2*M3 - M3*M2))
end

function comm_jac(c_vec::Vector{T}, L_rem, Xhat, eps::T) where {T}
    f0 = comm_res(c_vec, L_rem, Xhat)
    J = zeros(T, length(f0), 12)
    cp = copy(c_vec); cm = copy(c_vec)
    for k in 1:12
        cp[k] = c_vec[k] + eps; cm[k] = c_vec[k] - eps
        J[:, k] = (comm_res(cp, L_rem, Xhat) .- comm_res(cm, L_rem, Xhat)) ./ (T(2) * eps)
        cp[k] = c_vec[k]; cm[k] = c_vec[k]
    end
    return f0, J
end

function correct_onto_curve(c_init::Vector{Float64}, L_rem, Xhat; steps::Int=10)
    c = copy(c_init)
    for _ in 1:steps
        f, J = comm_jac(c, L_rem, Xhat, 1e-7)
        norm(f) < 1e-13 && return c, norm(f), J
        JTJ = transpose(J) * J + 1e-18 * I
        dc = -(JTJ \ (transpose(J) * f))
        c .+= dc
    end
    f, J = comm_jac(c, L_rem, Xhat, 1e-7)
    return c, norm(f), J
end

function solve_pinned_bf(c_init::Vector{BigFloat}, L_rem, Xhat, g_func; steps::Int=20)
    c_vec = copy(c_init)
    eps = BigFloat("1e-60")
    for _ in 1:steps
        f_comm, J_comm = comm_jac(c_vec, L_rem, Xhat, eps)
        g0 = g_func(c_vec)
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
        fn < BigFloat("1e-100") && return c_vec, fn, true
        JTJ = transpose(J_all) * J_all
        rhs = -(transpose(J_all) * f_all)
        mu = max(fn * fn * BigFloat("1e-8"), BigFloat("1e-220"))
        for i in 1:12; JTJ[i, i] += mu; end
        dc = JTJ \ rhs
        c_vec .+= dc
    end
    fn = norm(vcat(comm_res(c_vec, L_rem, Xhat), [g_func(c_vec)]))
    return c_vec, fn, (fn < BigFloat("1e-90"))
end

function charpoly_bf(M::Matrix{BigFloat})
    n = size(M, 1)
    p = zeros(BigFloat, n + 1)
    p[1] = BigFloat(1)
    B = copy(M)
    for k in 1:n
        pk = -tr(B) / BigFloat(k)
        p[k + 1] = pk
        k < n && (B = M * (B .+ pk .* Matrix{BigFloat}(I, n, n)))
    end
    return p
end

function main()
    setprecision(BigFloat, 384)
    S_list = ([1, 3], [2, 3], [1, 3, 4], [2, 3, 4])
    Xhat_f64 = build_exact_Xhat(Float64, S_list)
    Xhat_bf = build_exact_Xhat(BigFloat, S_list)
    S8_f64 = canonical_sk_slices(8, Float64)
    S8_bf = canonical_sk_slices(8, BigFloat)
    L_rem_f64 = [S8_f64[a + 5, :, :] for a in 1:3]
    L_rem_bf = [S8_bf[a + 5, :, :] for a in 1:3]

    st1 = JSON3.read(read(joinpath(@__DIR__, "results", "step1_commutation_manifold.json"), String))
    c_start = [parse(BigFloat, String(st1["hit_1"]["c_bf_strings"][a][j])) for a in 1:3, j in 1:4]

    # Walk along the 1D curve in FP64 in BOTH directions to map G11, G22, G12, G13, G14, G23!
    println("=== 1. Tracing 1D Commutation Curve c(t) in Both Directions ===")
    c_eq_guess = nothing
    c_min_tr_guess = nothing
    min_tr = Inf
    c_clean_guesses = Dict{String, Vector{Float64}}()

    for dir in (+1.0, -1.0)
        c = Float64.(vec(c_start))
        _, _, J = correct_onto_curve(c, L_rem_f64, Xhat_f64)
        v_prev = svd(J; full=true).V[:, 12] .* dir
        println("\n  Direction $(dir > 0 ? "+1" : "-1"):")
        prev_diff = NaN
        for step in 0:30
            cm = reshape(c, 3, 4)
            G = transpose(cm) * cm
            R = [L_rem_f64[a] .- sum(cm[a, j] .* Xhat_f64[j] for j in 1:4) for a in 1:3]
            M2 = R[1] \ R[2]; M3 = R[1] \ R[3]
            im2 = maximum(abs.(imag.(eigvals(M2))))
            im3 = maximum(abs.(imag.(eigvals(M3))))
            real_ok = (im2 < 1e-6 && im3 < 1e-6)
            diff = G[1,1] - G[2,2]
            if step % 3 == 0 || (isfinite(prev_diff) && prev_diff * diff <= 0)
                @printf("    st=%2d | G11=%.6f G22=%.6f diff=%+.6f tr=%.6f G13=%+.5f G23=%+.5f | real=%s\n",
                        step, G[1,1], G[2,2], diff, tr(G), G[1,3], G[2,3], string(real_ok))
            end
            if isfinite(prev_diff) && prev_diff * diff <= 0 && c_eq_guess === nothing
                c_eq_guess = copy(c)
                println("    >>> CROSSED EXACT SYMMETRY POINT G11 == G22 near step $(step)! <<<")
            end
            if tr(G) < min_tr && real_ok
                min_tr = tr(G); c_min_tr_guess = copy(c)
            end
            if abs(G[1,1] - 1.0) < 0.08 && !haskey(c_clean_guesses, "G11==1")
                c_clean_guesses["G11==1"] = copy(c)
            end
            if abs(G[2,2] - 1.0) < 0.08 && !haskey(c_clean_guesses, "G22==1")
                c_clean_guesses["G22==1"] = copy(c)
            end
            if abs(G[1,1] + G[2,2] - 2.0) < 0.05 && !haskey(c_clean_guesses, "G11+G22==2")
                c_clean_guesses["G11+G22==2"] = copy(c)
            end
            prev_diff = diff

            # Predictor-corrector step
            c_pred = c .+ 0.08 .* v_prev
            c_new, err, J_new = correct_onto_curve(c_pred, L_rem_f64, Xhat_f64)
            if err > 1e-9 || norm(c_new) > 30.0
                println("    stopped at step $step (err=$err, |c|=$(norm(c_new)))")
                break
            end
            v_new = svd(J_new; full=true).V[:, 12]
            if dot(v_new, v_prev) < 0; v_new .= -v_new; end
            c = c_new; v_prev = v_new
        end
    end

    # Pin the exact symmetric point G[1,1] == G[2,2] in 384-bit BigFloat!
    println("\n=== 2. Inspecting Exact Symmetric Midpoint G[1,1] == G[2,2] (384-bit BigFloat) ===")
    sym_out = Dict{String, Any}()
    if c_eq_guess !== nothing
        c_sym, err_sym, ok_sym = solve_pinned_bf(
            BigFloat.(c_eq_guess), L_rem_bf, Xhat_bf,
            cv -> begin cm = reshape(cv,3,4); dot(cm[:,1],cm[:,1]) - dot(cm[:,2],cm[:,2]) end;
            steps=25
        )
        cm = reshape(c_sym, 3, 4)
        Gs = transpose(cm) * cm
        R_s = [L_rem_bf[a] .- sum(cm[a, j] .* Xhat_bf[j] for j in 1:4) for a in 1:3]
        R_f = [Float64.(Ra) for Ra in R_s]
        M2_f = R_f[1] \ R_f[2]; M3_f = R_f[1] \ R_f[3]
        e2 = eigen(M2_f); e3 = eigen(M3_f)
        all_real = (maximum(abs.(imag.(e2.values))) < 1e-8) && (maximum(abs.(imag.(e3.values))) < 1e-8)

        @printf("  Converged=%s (res=%.2e) | all_real_eigs=%s\n", string(ok_sym), Float64(err_sym), string(all_real))
        println("  4x4 Gram matrix G_c at symmetric point G11 == G22:")
        for i in 1:4
            @printf("    [%16.12f, %16.12f, %16.12f, %16.12f]\n",
                    Float64(Gs[i,1]), Float64(Gs[i,2]), Float64(Gs[i,3]), Float64(Gs[i,4]))
        end
        println("  3x4 matrix c at symmetric point:")
        for a in 1:3
            @printf("    a=%d: [%15.12f, %15.12f, %15.12f, %15.12f]\n",
                    a, Float64(cm[a,1]), Float64(cm[a,2]), Float64(cm[a,3]), Float64(cm[a,4]))
        end
        println("  eigvals(M2): ", sort(round.(real.(e2.values); digits=8)), " (max|imag|=", maximum(abs.(imag.(e2.values))), ")")
        println("  eigvals(M3): ", sort(round.(real.(e3.values); digits=8)), " (max|imag|=", maximum(abs.(imag.(e3.values))), ")")

        # Run LLL/PSLQ up to deg-6/Q and deg-3/Q(sqrt5) on G_c entries, c entries, and charpoly(M2)!
        println("\n  LLL/PSLQ Algebraic Recognition at Symmetric Point G11 == G22:")
        lll_sym = Dict{String, String}()
        for (lbl, val) in [
            ("G[1,1]=G[2,2]", Gs[1,1]),
            ("G[1,2]",        Gs[1,2]),
            ("G[1,3]",        Gs[1,3]),
            ("G[1,4]",        Gs[1,4]),
            ("G[2,3]",        Gs[2,3]),
            ("c[1,1]",        cm[1,1]),
            ("c[2,1]",        cm[2,1]),
            ("c[3,1]",        cm[3,1]),
        ]
            r = recognize_alg(val)
            lll_sym[lbl] = r
            @printf("    %-15s = %18.14f  -->  %s\n", lbl, Float64(val), r)
        end
        M2_bf = inv(R_s[1]) * R_s[2]
        cp2 = charpoly_bf(M2_bf)
        for k in 2:9
            lbl = "cp(M2)[p_$(k-1)]"
            r = recognize_alg(cp2[k])
            lll_sym[lbl] = r
            @printf("    %-15s = %18.14f  -->  %s\n", lbl, Float64(cp2[k]), r)
        end
        sym_out = Dict(
            "converged" => ok_sym, "res" => Float64(err_sym), "all_real_eigs" => all_real,
            "G_f64" => [[Float64(Gs[i,j]) for j in 1:4] for i in 1:4],
            "c_f64" => [[Float64(cm[a,j]) for j in 1:4] for a in 1:3],
            "lll" => lll_sym,
        )
    else
        println("  Did NOT cross G11 == G22 along curve!")
    end

    # Also test G11 == 1 and G11 + G22 == 2 if found!
    println("\n=== 3. Checking Additional Clean Curve Points ===")
    extra_pins = Dict{String, Any}()
    for (nm, gfun) in [
        ("G11==1",      cv -> begin cm = reshape(cv,3,4); dot(cm[:,1],cm[:,1]) - BigFloat(1) end),
        ("G22==1",      cv -> begin cm = reshape(cv,3,4); dot(cm[:,2],cm[:,2]) - BigFloat(1) end),
        ("G11+G22==2",  cv -> begin cm = reshape(cv,3,4); dot(cm[:,1],cm[:,1]) + dot(cm[:,2],cm[:,2]) - BigFloat(2) end),
    ]
        !haskey(c_clean_guesses, nm) && continue
        cp, ep, ok = solve_pinned_bf(BigFloat.(c_clean_guesses[nm]), L_rem_bf, Xhat_bf, gfun; steps=25)
        !ok && continue
        cm = reshape(cp, 3, 4); Gp = transpose(cm) * cm
        r1 = recognize_alg(Gp[1,1]); r2 = recognize_alg(Gp[2,2]); r14 = recognize_alg(Gp[1,4])
        @printf("  %-12s (res=%.1e): G11=%.10f (%s) | G22=%.10f (%s) | G14=%.10f (%s)\n",
                nm, Float64(ep), Float64(Gp[1,1]), r1, Float64(Gp[2,2]), r2, Float64(Gp[1,4]), r14)
        extra_pins[nm] = Dict("G11" => r1, "G22" => r2, "G14" => r14, "res" => Float64(ep))
    end

    out_path = joinpath(@__DIR__, "results", "step2b_symmetry_point.json")
    open(out_path, "w") do io
        JSON3.pretty(io, Dict("symmetric_midpoint" => sym_out, "extra_pins" => extra_pins))
    end
    println("\nSaved Step 2b results to: $out_path")
end

main()
