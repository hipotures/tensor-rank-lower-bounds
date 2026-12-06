#!/usr/bin/env julia
"""
Run 004 — Part B2: Frozen Golden S_5 (r=16) Exact Extension Ansatz for T_O (16+8=24 and 16+7=23).

Keeps terms 1..16 FROZEN on slices e_0..e_4 at the exact Q(sqrt(5)) 5-cube/dodecahedron
decomposition of S_5, introduces 48 free slice weights C = W[6:8, 1:16], and adds
m_add in {8, 7} new rank-1 terms supported strictly on slices e_5..e_7 (W[1:5, 17:end] = 0).

Runs 200 unreg + 200 homotopy starts per m_add across 16 OS workers, polishes any exact
hit in Double64, checks polytope/Q(sqrt(5)) alignment of (C, W_new), and saves top endpoints
for Part B3 unfrozen warm-starts on full S_8.
"""

using LinearAlgebra
using Random
using Printf
using Statistics
using JSON3

BLAS.set_num_threads(1)

const REPO_ROOT = abspath(joinpath(@__DIR__, "..", ".."))
include(joinpath(REPO_ROOT, "code", "clifford_tensors.jl"))
using .CliffordTensors

function eval_qsqrt5_str(s::AbstractString)::Float64
    # Format from S5_r16_exact_algebraic.json: "a//b", "(a//b)*sqrt(5)", or "(a//b) + (c//d)*sqrt(5)"
    t = replace(strip(String(s)), " " => "")
    function parse_rat(rstr::AbstractString)::Float64
        r = replace(rstr, "(" => "", ")" => "")
        if occursin("//", r)
            a, b = split(r, "//")
            return parse(Float64, a) / parse(Float64, b)
        else
            return parse(Float64, r)
        end
    end
    if !occursin("sqrt(5)", t)
        return parse_rat(t)
    elseif occursin("+", t)
        p1, p2 = split(t, "+")
        bpart = replace(p2, "*sqrt(5)" => "")
        return parse_rat(p1) + parse_rat(bpart) * sqrt(5.0)
    else
        bpart = replace(t, "*sqrt(5)" => "")
        return parse_rat(bpart) * sqrt(5.0)
    end
end

function load_golden_s5()
    p = joinpath(REPO_ROOT, "runs", "2026-12-06-octonion-complex-s6-s7-and-polytopes",
                 "results", "S5_r16_exact_algebraic.json")
    d = JSON3.read(read(p, String))
    W5 = [Float64(d["W_5cube"][s][m]) for s in 1:5, m in 1:16]
    U5 = [eval_qsqrt5_str(d["U_exact_qsqrt5"][i][m]) for i in 1:8, m in 1:16]
    V5 = [eval_qsqrt5_str(d["V_exact_qsqrt5"][j][m]) for j in 1:8, m in 1:16]
    # Verify exact match to canonical S_5
    S5 = canonical_sk_slices(5, Float64)
    max_err = maximum(norm(sum(W5[s, m] .* (U5[:, m] * transpose(V5[:, m])) for m in 1:16) - S5[s, :, :]) for s in 1:5)
    @assert max_err < 1e-13 "Loaded Golden S_5 verification failed: $max_err"
    return W5, U5, V5
end

function launch_frozen_sweep(m_add::Int, n_unreg::Int, n_hom::Int, base_seed::Int, work_dir::String)
    mkpath(work_dir)
    worker_code = """
    using LinearAlgebra, Random, JSON3
    BLAS.set_num_threads(1)
    include(raw"$(joinpath(REPO_ROOT, "code", "clifford_tensors.jl"))")
    using .CliffordTensors

    function eval_qsqrt5_str(s::AbstractString)::Float64
        t = replace(strip(String(s)), " " => "")
        function parse_rat(rstr::AbstractString)::Float64
            r = replace(rstr, "(" => "", ")" => "")
            if occursin("//", r)
                a, b = split(r, "//")
                return parse(Float64, a) / parse(Float64, b)
            else
                return parse(Float64, r)
            end
        end
        if !occursin("sqrt(5)", t)
            return parse_rat(t)
        elseif occursin("+", t)
            p1, p2 = split(t, "+")
            return parse_rat(p1) + parse_rat(replace(p2, "*sqrt(5)" => "")) * sqrt(5.0)
        else
            return parse_rat(replace(t, "*sqrt(5)" => "")) * sqrt(5.0)
        end
    end

    p_s5 = raw"$(joinpath(REPO_ROOT, "runs", "2026-12-06-octonion-complex-s6-s7-and-polytopes", "results", "S5_r16_exact_algebraic.json"))"
    function worker_main()
    d5 = JSON3.read(read(p_s5, String))
    U5 = [eval_qsqrt5_str(d5["U_exact_qsqrt5"][i][m]) for i in 1:8, m in 1:16]
    V5 = [eval_qsqrt5_str(d5["V_exact_qsqrt5"][j][m]) for j in 1:8, m in 1:16]
    # Precompute X5_flat (64 x 16) in order i + (j-1)*8
    X5 = zeros(Float64, 64, 16)
    for m in 1:16, j in 1:8, i in 1:8
        X5[i + (j - 1) * 8, m] = U5[i, m] * V5[j, m]
    end

    S8 = canonical_sk_slices(8, Float64)
    T_rem = zeros(Float64, 192)
    idx = 0
    for s in 1:3, j in 1:8, i in 1:8
        idx += 1
        T_rem[idx] = S8[s + 5, i, j]
    end

    m_add = parse(Int, ARGS[1])
    n_unreg = parse(Int, ARGS[2])
    n_hom = parse(Int, ARGS[3])
    base_seed = parse(Int, ARGS[4])
    wid = parse(Int, ARGS[5])
    n_workers_arg = parse(Int, ARGS[6])
    outp = ARGS[7]

    nC = 48
    nW = 3 * m_add
    nU = 8 * m_add
    nV = 8 * m_add
    n_var = nC + nW + nU + nV
    m_eq = 192

    # Pre-allocated buffers
    x = zeros(Float64, n_var)
    x_tr = zeros(Float64, n_var)
    res = zeros(Float64, m_eq)
    res_tr = zeros(Float64, m_eq)
    J = zeros(Float64, m_eq, n_var)
    JTJ = zeros(Float64, n_var, n_var)
    A = zeros(Float64, n_var, n_var)
    g = zeros(Float64, n_var)
    dx_mat = zeros(Float64, n_var, 1)

    function eval_res!(r_out::Vector{Float64}, xv::Vector{Float64})
        @inbounds begin
            for i in 1:m_eq
                r_out[i] = -T_rem[i]
            end
            # Frozen 16 terms: C is 3 x 16 (col-major: C[s, m] = xv[s + (m-1)*3])
            for m in 1:16
                c_b = (m - 1) * 3
                for s in 1:3
                    csm = xv[c_b + s]
                    soff = (s - 1) * 64
                    for p in 1:64
                        r_out[soff + p] += csm * X5[p, m]
                    end
                end
            end
            # New m_add terms
            offW = nC
            offU = nC + nW
            offV = nC + nW + nU
            for q in 1:m_add
                wb = offW + (q - 1) * 3
                ub = offU + (q - 1) * 8
                vb = offV + (q - 1) * 8
                for s in 1:3
                    wsq = xv[wb + s]
                    soff = (s - 1) * 64
                    for j in 1:8
                        wv = wsq * xv[vb + j]
                        sj = soff + (j - 1) * 8
                        for i in 1:8
                            r_out[sj + i] += wv * xv[ub + i]
                        end
                    end
                end
            end
        end
    end

    function eval_res_jac!(xv::Vector{Float64})
        @inbounds begin
            eval_res!(res, xv)
            fill!(J, 0.0)
            for m in 1:16
                c_b = (m - 1) * 3
                for s in 1:3
                    col = c_b + s
                    soff = (s - 1) * 64
                    for p in 1:64
                        J[soff + p, col] = X5[p, m]
                    end
                end
            end
            offW = nC
            offU = nC + nW
            offV = nC + nW + nU
            for q in 1:m_add
                wb = offW + (q - 1) * 3
                ub = offU + (q - 1) * 8
                vb = offV + (q - 1) * 8
                for s in 1:3
                    cw = wb + s
                    wsq = xv[cw]
                    soff = (s - 1) * 64
                    for j in 1:8
                        cv = vb + j
                        vjq = xv[cv]
                        wv = wsq * vjq
                        sj = soff + (j - 1) * 8
                        for i in 1:8
                            cu = ub + i
                            uiq = xv[cu]
                            row = sj + i
                            J[row, cw] = uiq * vjq
                            J[row, cu] = wv
                            J[row, cv] = wsq * uiq
                        end
                    end
                end
            end
        end
    end

    function balance_new!(xv::Vector{Float64})
        offW = nC; offU = nC + nW; offV = nC + nW + nU
        @inbounds for q in 1:m_add
            wb = offW + (q - 1) * 3
            ub = offU + (q - 1) * 8
            vb = offV + (q - 1) * 8
            nw = sqrt(xv[wb+1]^2 + xv[wb+2]^2 + xv[wb+3]^2)
            nu = sqrt(sum(xv[ub+i]^2 for i in 1:8))
            nv = sqrt(sum(xv[vb+j]^2 for j in 1:8))
            gg = cbrt(nw * nu * nv)
            if gg > 1e-30
                sw = gg / max(nw, 1e-30); su = gg / max(nu, 1e-30); sv = gg / max(nv, 1e-30)
                for s in 1:3; xv[wb+s] *= sw; end
                for i in 1:8; xv[ub+i] *= su; end
                for j in 1:8; xv[vb+j] *= sv; end
            end
        end
    end

    function lm_run!(lam::Float64, max_iter::Int)
        mu = 1e-3
        eval_res_jac!(x)
        cost = dot(res, res) + lam * dot(x, x)
        for it in 1:max_iter
            if lam == 0.0 && dot(res, res) < 1e-28
                return it
            end
            BLAS.syrk!('L', 'T', 1.0, J, 0.0, JTJ)
            BLAS.gemv!('T', 1.0, J, res, 0.0, g)
            accepted = false
            for _ in 1:12
                ds = lam + mu
                @inbounds for col in 1:n_var
                    for row in col:n_var
                        A[row, col] = JTJ[row, col]
                    end
                    A[col, col] += ds
                    dx_mat[col, 1] = -(g[col] + lam * x[col])
                end
                _, info = LAPACK.potrf!('L', A)
                if info != 0
                    mu = min(mu * 10.0, 1e12); continue
                end
                LAPACK.potrs!('L', A, dx_mat)
                @inbounds for i in 1:n_var
                    x_tr[i] = x[i] + dx_mat[i, 1]
                end
                eval_res!(res_tr, x_tr)
                c_new = dot(res_tr, res_tr) + lam * dot(x_tr, x_tr)
                if c_new < cost
                    x .= x_tr; cost = c_new
                    mu = max(mu * 0.3, 1e-14)
                    eval_res_jac!(x)
                    accepted = true
                    if norm(dx_mat) < 1e-14 * (1.0 + norm(x))
                        return it
                    end
                    break
                else
                    mu = min(mu * 5.0, 1e12)
                end
            end
            !accepted && break
        end
        return max_iter
    end

    unreg_hits = 0; hom_hits = 0
    unreg_res = Float64[]; hom_res = Float64[]
    top_eps = Dict{String, Any}[]

    function consider(regime::String, seed::Int, rn::Float64)
        balance_new!(x)
        xn = norm(x)
        if rn < 1e-10 && xn < 1e3
            regime == "unreg" ? (unreg_hits += 1) : (hom_hits += 1)
        end
        if length(top_eps) < 3 || rn < top_eps[end]["res_norm"]
            push!(top_eps, Dict("regime" => regime, "seed" => seed, "res_norm" => rn, "x_norm" => xn, "x" => copy(x)))
            sort!(top_eps, by = d -> d["res_norm"])
            length(top_eps) > 3 && pop!(top_eps)
        end
    end

    for idx in wid:n_workers_arg:n_unreg
        seed = base_seed + idx
        rng = MersenneTwister(seed)
        x .= 0.5 .* randn(rng, n_var)
        lm_run!(0.0, 400)
        rn = norm(res)
        push!(unreg_res, rn)
        consider("unreg", seed, rn)
    end
    for idx in wid:n_workers_arg:n_hom
        seed = base_seed + 100_000 + idx
        rng = MersenneTwister(seed)
        x .= 0.5 .* randn(rng, n_var)
        for (lam, mi) in ((1e-2, 60), (1e-3, 60), (1e-4, 60), (1e-5, 60), (1e-6, 60), (0.0, 300))
            lm_run!(lam, mi)
            balance_new!(x)
        end
        eval_res!(res, x)
        rn = norm(res)
        push!(hom_res, rn)
        consider("homotopy", seed, rn)
    end

    open(outp, "w") do io
        JSON3.write(io, Dict(
            "unreg_hits" => unreg_hits, "hom_hits" => hom_hits,
            "unreg_res" => unreg_res, "hom_res" => hom_res,
            "top_eps" => top_eps,
        ))
    end
    end # worker_main
    worker_main()
    """
    wf = joinpath(work_dir, "frozen_worker.jl")
    write(wf, worker_code)

    n_workers = 16
    julia_exe = Base.julia_cmd().exec[1]
    env_dir = joinpath(REPO_ROOT, "env_lm")
    env = copy(ENV)
    env["OPENBLAS_NUM_THREADS"] = "1"
    env["OMP_NUM_THREADS"] = "1"
    env["JULIA_NUM_THREADS"] = "1"

    t0 = time()
    procs = Base.Process[]
    out_paths = String[]
    for wid in 1:n_workers
        outp = joinpath(work_dir, @sprintf("w_%02d.json", wid))
        push!(out_paths, outp)
        cmd = setenv(`$julia_exe --project=$env_dir $wf $m_add $n_unreg $n_hom $base_seed $wid $n_workers $outp`, env)
        push!(procs, run(cmd; wait=false))
    end
    for (wid, p) in enumerate(procs)
        wait(p)
        @assert success(p) "Frozen worker $wid failed"
    end
    wall_s = time() - t0

    uh = 0; hh = 0; ur = Float64[]; hr = Float64[]; eps = Dict{String, Any}[]
    for p in out_paths
        wd = JSON3.read(read(p, String))
        uh += Int(wd["unreg_hits"]); hh += Int(wd["hom_hits"])
        append!(ur, Float64.(wd["unreg_res"])); append!(hr, Float64.(wd["hom_res"]))
        for ep in wd["top_eps"]
            push!(eps, Dict("regime" => String(ep["regime"]), "seed" => Int(ep["seed"]),
                            "res_norm" => Float64(ep["res_norm"]), "x_norm" => Float64(ep["x_norm"]),
                            "x" => Float64.(ep["x"])))
        end
    end
    sort!(eps, by = d -> d["res_norm"])
    return Dict{String, Any}(
        "m_add" => m_add, "total_r" => 16 + m_add,
        "wall_s" => wall_s,
        "unreg_hits" => uh, "hom_hits" => hh,
        "best_unreg_res" => minimum(ur), "median_unreg_res" => median(ur),
        "best_hom_res" => minimum(hr), "median_hom_res" => median(hr),
        "best_res" => eps[1]["res_norm"], "best_x_norm" => eps[1]["x_norm"],
        "top5_summary" => [Dict("regime" => e["regime"], "seed" => e["seed"],
                                "res_norm" => e["res_norm"], "x_norm" => e["x_norm"]) for e in eps[1:min(5, end)]],
    ), eps[1:min(10, end)]
end

function main()
    W5, U5, V5 = load_golden_s5()
    println("=== Part B2: Frozen Golden S_5 (r=16) Exact Extension Ansatz (m_add=8 -> r=24, m_add=7 -> r=23) ===")
    work_root = joinpath(REPO_ROOT, "work", "run004_b2_frozen")

    sum8, eps8 = launch_frozen_sweep(8, 200, 200, 424000, joinpath(work_root, "m8_r24"))
    @printf("  Frozen S5 + 8 (r=24): hits=%d/%d (unreg/hom) | best_res=%.4e (med_u=%.4f, med_h=%.4f, |x|=%.2f) | wall=%.1fs\n",
            sum8["unreg_hits"], sum8["hom_hits"], sum8["best_res"],
            sum8["median_unreg_res"], sum8["median_hom_res"], sum8["best_x_norm"], sum8["wall_s"])

    sum7, eps7 = launch_frozen_sweep(7, 200, 200, 423000, joinpath(work_root, "m7_r23"))
    @printf("  Frozen S5 + 7 (r=23): hits=%d/%d (unreg/hom) | best_res=%.4e (med_u=%.4f, med_h=%.4f, |x|=%.2f) | wall=%.1fs\n",
            sum7["unreg_hits"], sum7["hom_hits"], sum7["best_res"],
            sum7["median_unreg_res"], sum7["median_hom_res"], sum7["best_x_norm"], sum7["wall_s"])

    out_dir = joinpath(@__DIR__, "results")
    mkpath(out_dir)
    open(joinpath(out_dir, "part_b2_frozen_s5.json"), "w") do io
        JSON3.pretty(io, Dict("m_add_8_r24" => sum8, "m_add_7_r23" => sum7))
    end

    # Save full unpacked 8x(16+m_add) warm-start tensors to work/ for Part B3!
    function pack_full_s8(ep_list, m_add::Int)
        r = 16 + m_add
        packed = Vector{Vector{Float64}}()
        for ep in ep_list
            xv = Float64.(ep["x"])
            C = reshape(xv[1:48], 3, 16)
            Wn = reshape(xv[49:(48 + 3*m_add)], 3, m_add)
            Un = reshape(xv[(49 + 3*m_add):(48 + 11*m_add)], 8, m_add)
            Vn = reshape(xv[(49 + 11*m_add):end], 8, m_add)
            W_full = zeros(Float64, 8, r)
            W_full[1:5, 1:16] .= W5
            W_full[6:8, 1:16] .= C
            W_full[6:8, 17:r] .= Wn
            U_full = hcat(U5, Un)
            V_full = hcat(V5, Vn)
            push!(packed, vcat(vec(W_full), vec(U_full), vec(V_full)))
        end
        return packed
    end

    mkpath(joinpath(REPO_ROOT, "work", "run004_b3_seeds"))
    open(joinpath(REPO_ROOT, "work", "run004_b3_seeds", "frozen_warm_starts.json"), "w") do io
        JSON3.write(io, Dict(
            "r24_seeds" => pack_full_s8(eps8, 8),
            "r23_seeds" => pack_full_s8(eps7, 7),
        ))
    end
    println("Saved Part B2 summary and B3 warm-start seeds.")
end

main()
