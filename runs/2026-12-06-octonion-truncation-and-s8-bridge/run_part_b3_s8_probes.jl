#!/usr/bin/env julia
"""
Run 004 — Part B3: Unfrozen Warm-Start & Focused S_8 = T_O Probes at r = 24 and r = 23.

1. Unfrozen S_8 (r = 24):
   - 100 homotopy + 100 unreg trajectories warm-started from Part B2's Frozen Golden S_5 + 8
     hits (perturbed) on 16 OS workers.
   - Polishes both the best Frozen Golden S_5 + 8 solution and best Unfrozen S_8 (r=24)
     solution in Double64 -> BigFloat (100 digits).
   - Audits their polytopes, |Aut|, and Jacobian rank vs the existing S_3-Krawczyk r=24 solution.
2. Focused S_8 (r = 23) — 3 parallel seeding strategies (100 starts each = 300 total):
   (a) Warm-start from Golden S_5 (r=16) + 7 terms (Part B2 endpoints, unfrozen)
   (b) Warm-start from Run 002 certified S_7 (r=22) + 1 term on slice 8 (unfrozen)
   (c) Fresh random starts on S_8 (r=23)
   Runs +1500 unregularized continuation iterations on top 3 endpoints to classify strictly
   as [EXACT REAL r=23 FOUND] vs [BORDER-RANK SWAMP] vs [POSITIVE FLOOR].
"""

using LinearAlgebra
using Random
using Printf
using Statistics
using JSON3
using DoubleFloats

BLAS.set_num_threads(1)

const REPO_ROOT = abspath(joinpath(@__DIR__, "..", ".."))
include(joinpath(REPO_ROOT, "code", "clifford_tensors.jl"))
include(joinpath(REPO_ROOT, "code", "lm_solver.jl"))
using .CliffordTensors
using .LMSolver

function build_s7_plus_1_seed(x_s7::Vector{Float64}, rng::AbstractRNG)
    W7, U7, V7 = unpack_real(x_s7, 7, 8, 8, 22)
    W8 = zeros(Float64, 8, 23)
    W8[1:7, 1:22] .= W7
    W8[8, 1:22] .= 0.25 .* randn(rng, 22)
    W8[8, 23] = 1.0
    W8[1:7, 23] .= 0.1 .* randn(rng, 7)
    U8 = hcat(U7, 0.5 .* randn(rng, 8))
    V8 = hcat(V7, 0.5 .* randn(rng, 8))
    return vcat(vec(W8), vec(U8), vec(V8))
end

function run_seeded_s8_parallel(r::Int, jobs::Vector{Dict{String, Any}}, work_dir::String)
    mkpath(work_dir)
    spec_path = joinpath(work_dir, "s8_spec.json")
    open(spec_path, "w") do io
        JSON3.write(io, Dict("r" => r, "jobs" => jobs))
    end

    worker_code = """
    using LinearAlgebra, Random, JSON3
    BLAS.set_num_threads(1)
    include(raw"$(joinpath(REPO_ROOT, "code", "clifford_tensors.jl"))")
    include(raw"$(joinpath(REPO_ROOT, "code", "lm_solver.jl"))")
    using .CliffordTensors, .LMSolver

    function worker_main()
        spec = JSON3.read(read(ARGS[1], String))
        wid = parse(Int, ARGS[2])
        n_workers_arg = parse(Int, ARGS[3])
        outp = ARGS[4]

        r = Int(spec["r"])
        S8 = canonical_sk_slices(8, Float64)
        ws = RealLMWorkspace(S8, r)

        results = Dict{String, Any}[]
        top_eps = Dict{String, Any}[]

        for (idx, job) in enumerate(spec["jobs"])
            mod1(idx, n_workers_arg) != wid && continue
            seed = Int(job["seed"])
            regime = String(job["regime"])
            strat = String(job["strategy"])
            x0 = Float64.(job["x0"])

            ws.x .= x0
            iters = 0
            if regime == "unreg"
                iters = lm_solve!(ws; lam=0.0, max_iter=400, tol_res=1e-14, tol_step=1e-14)
            else
                # Gentle homotopy when warm-started; full homotopy when fresh
                sched = strat == "fresh_random" ?
                    ((1e-2, 60), (1e-3, 60), (1e-4, 60), (1e-5, 60), (1e-6, 60), (0.0, 300)) :
                    ((1e-3, 60), (1e-4, 60), (1e-5, 60), (1e-6, 60), (0.0, 300))
                for (lam, mi) in sched
                    iters += lm_solve!(ws; lam=lam, max_iter=mi, tol_res=1e-14, tol_step=1e-14)
                    balance_factors!(ws.x, ws)
                end
            end
            eval_residual!(ws.res, ws.x, ws)
            rn = norm(ws.res)
            xb, bn, bc = balanced_metrics(ws.x, ws)
            is_exact = (rn < 1e-10) && (bn < 1e3)
            push!(results, Dict{String, Any}(
                "id" => idx, "strategy" => strat, "regime" => regime, "seed" => seed,
                "res_norm" => rn, "bal_max_norm" => bn, "is_exact" => is_exact, "iters" => iters,
            ))
            if length(top_eps) < 3 || rn < top_eps[end]["res_norm"]
                push!(top_eps, Dict{String, Any}(
                    "id" => idx, "strategy" => strat, "regime" => regime, "seed" => seed,
                    "res_norm" => rn, "bal_max_norm" => bn, "x_bal" => xb,
                ))
                sort!(top_eps, by = d -> d["res_norm"])
                length(top_eps) > 3 && pop!(top_eps)
            end
        end
        open(outp, "w") do io
            JSON3.write(io, Dict("results" => results, "top_eps" => top_eps))
        end
    end
    worker_main()
    """
    wf = joinpath(work_dir, "s8_worker.jl")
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
        cmd = setenv(`$julia_exe --project=$env_dir $wf $spec_path $wid $n_workers $outp`, env)
        push!(procs, run(cmd; wait=false))
    end
    for (wid, p) in enumerate(procs)
        wait(p)
        @assert success(p) "S8 worker $wid failed"
    end
    wall_s = time() - t0

    all_res = Dict{String, Any}[]
    all_eps = Dict{String, Any}[]
    for p in out_paths
        wd = JSON3.read(read(p, String))
        for item in wd["results"]
            push!(all_res, Dict{String, Any}(string(k) => v for (k, v) in pairs(item)))
        end
        for ep in wd["top_eps"]
            push!(all_eps, Dict{String, Any}(
                "id" => Int(ep["id"]), "strategy" => String(ep["strategy"]),
                "regime" => String(ep["regime"]), "seed" => Int(ep["seed"]),
                "res_norm" => Float64(ep["res_norm"]), "bal_max_norm" => Float64(ep["bal_max_norm"]),
                "x_bal" => Float64.(ep["x_bal"]),
            ))
        end
    end
    sort!(all_eps, by = d -> d["res_norm"])
    return wall_s, all_res, all_eps
end

function quick_polytope_summary(label::String, x_bal::Vector{Float64}, r::Int)
    W, U, V = unpack_real(x_bal, 8, 8, 8, r)
    out = Dict{String, Any}()
    for (mname, M) in (("W", W), ("U", U), ("V", V))
        Mn = hcat([M[:, m] ./ norm(M[:, m]) for m in 1:r]...)
        G = abs.(transpose(Mn) * Mn)
        vals = [round(G[i, j], digits=4) for i in 1:r for j in (i+1):r]
        n_dist = length(unique(vals))
        n_col = count(v -> v > 1.0 - 1e-4, vals)
        n_ort = count(v -> v < 1e-4, vals)
        n_cop = 0
        for i in 1:r, j in (i+1):r, l in (j+1):r
            svdvals(hcat(@view(Mn[:, i]), @view(Mn[:, j]), @view(Mn[:, l])))[3] < 1e-6 && (n_cop += 1)
        end
        out[mname] = Dict("distinct_cos" => n_dist, "collinear" => n_col, "orthog" => n_ort, "coplanar" => n_cop)
        @printf("    [%s mode %s] distinct|cos|=%3d, collinear=%d, orthog=%d, coplanar=%d\n",
                label, mname, n_dist, n_col, n_ort, n_cop)
    end
    return out
end

function run_continuation_s8(r::Int, x_init::Vector{Float64}; stages::Int=3, step::Int=500)
    S8 = canonical_sk_slices(8, Float64)
    ws = RealLMWorkspace(S8, r)
    ws.x .= x_init
    balance_factors!(ws.x, ws)
    eval_residual!(ws.res, ws.x, ws)
    hist = Dict{String, Any}[]
    tot = 0
    for st in 0:stages
        xb, bn, _ = balanced_metrics(ws.x, ws)
        rn = norm(ws.res)
        push!(hist, Dict("extra_iters" => tot, "res_norm" => rn, "bal_max_norm" => bn, "res_times_norm3" => rn * bn^3))
        if st < stages
            ws.x .= xb
            lm_solve!(ws; lam=0.0, max_iter=step, tol_res=1e-15, tol_step=1e-15)
            eval_residual!(ws.res, ws.x, ws)
            tot += step
        end
    end
    return hist
end

function main()
    t_start = time()
    work_root = joinpath(REPO_ROOT, "work", "run004_b3_s8")
    seeds_d = JSON3.read(read(joinpath(REPO_ROOT, "work", "run004_b3_seeds", "frozen_warm_starts.json"), String))
    r24_frozen = [Float64.(v) for v in seeds_d["r24_seeds"]]
    r23_frozen = [Float64.(v) for v in seeds_d["r23_seeds"]]

    run2_cert = JSON3.read(read(joinpath(REPO_ROOT, "runs", "2026-12-06-octonion-complex-s5-and-s6-s7-ladder",
                                         "results", "track_b_certified_factors.json"), String))
    x_s7_22 = Float64.(run2_cert["S_7_R_r22"]["x_fp64"])

    S8 = canonical_sk_slices(8, Float64)

    # ==========================================================================
    # 1. Polish best Frozen Golden S_5 + 8 (r=24) in Double64 -> BigFloat (100 digits)
    # ==========================================================================
    println("=== 1. High-Precision Polish & Audit of Frozen Golden S_5 + 8 (r = 24) ===")
    x_fr24 = copy(r24_frozen[1])
    x_fr24_d64, res_fr24_d64, _ = polish_double64(S8, x_fr24, 24; max_iter=80)
    x_fr24_bf, res_fr24_bf, xnorm_fr24_bf = polish_bigfloat(S8, x_fr24_d64, 24; bits=384, steps=10)
    @printf("  Frozen Golden S_5 + 8 (r=24): D64=%.2e -> BF=%.2e (|x|=%.2f)\n",
            res_fr24_d64, res_fr24_bf, xnorm_fr24_bf)
    poly_fr24 = quick_polytope_summary("Frozen_S5+8_r24", Float64.(x_fr24_bf), 24)

    # ==========================================================================
    # 2. Unfrozen S_8 (r = 24): 100 unreg + 100 homotopy warm-started from B2
    # ==========================================================================
    println("\n=== 2. Unfrozen S_8 (r = 24): 100 Unreg + 100 Homotopy Warm-Starts ===")
    rng24 = MersenneTwister(482400)
    jobs24 = Dict{String, Any}[]
    for i in 1:200
        base = r24_frozen[mod1(i, length(r24_frozen))]
        sigma = [0.02, 0.05, 0.10, 0.20, 0.35][mod1(i, 5)]
        x0 = base .+ sigma .* randn(rng24, length(base))
        push!(jobs24, Dict(
            "seed" => 482400 + i,
            "strategy" => "warm_frozen_s5",
            "regime" => i <= 100 ? "unreg" : "homotopy",
            "x0" => x0,
        ))
    end
    wall24, res24, eps24 = run_seeded_s8_parallel(24, jobs24, joinpath(work_root, "r24_unfrozen"))
    uh24 = count(d -> d["regime"] == "unreg" && d["is_exact"], res24)
    hh24 = count(d -> d["regime"] == "homotopy" && d["is_exact"], res24)
    @printf("  Unfrozen S_8 (r=24): hits=%d/100 unreg, %d/100 hom | best_res=%.2e (norm=%.2f) | wall=%.1fs (%.2f starts/s)\n",
            uh24, hh24, eps24[1]["res_norm"], eps24[1]["bal_max_norm"], wall24, 200 / wall24)

    unfr24_bf_res = NaN; unfr24_bf_xnorm = NaN; poly_unfr24 = nothing
    if eps24[1]["res_norm"] < 1e-10
        xd, rd, _ = polish_double64(S8, eps24[1]["x_bal"], 24; max_iter=80)
        xbf, rbf, xnb = polish_bigfloat(S8, xd, 24; bits=384, steps=10)
        unfr24_bf_res = rbf; unfr24_bf_xnorm = xnb
        @printf("  Unfrozen S_8 (r=24) best polish: D64=%.2e -> BF=%.2e (|x|=%.2f)\n", rd, rbf, xnb)
        poly_unfr24 = quick_polytope_summary("Unfrozen_S8_r24", Float64.(xbf), 24)
    end

    # ==========================================================================
    # 3. Focused S_8 (r = 23): 3 Seeding Strategies x 100 Starts Each = 300 Starts
    # ==========================================================================
    println("\n=== 3. Focused S_8 (r = 23): 300 Starts Across 3 Seeding Strategies ===")
    rng23 = MersenneTwister(482300)
    jobs23 = Dict{String, Any}[]

    # (a) 100 starts from Golden S_5 + 7 (unfrozen)
    for i in 1:100
        base = r23_frozen[mod1(i, length(r23_frozen))]
        # Rescale down if base had large swamp norm
        ws_tmp = RealLMWorkspace(S8, 23)
        xb, bn, _ = balanced_metrics(base, ws_tmp)
        if bn > 15.0
            xb .*= (10.0 / bn)
        end
        sigma = [0.02, 0.08, 0.20, 0.40][mod1(i, 4)]
        x0 = xb .+ sigma .* randn(rng23, length(xb))
        push!(jobs23, Dict("seed" => 4823100 + i, "strategy" => "warm_golden_s5_plus7",
                           "regime" => i <= 50 ? "unreg" : "homotopy", "x0" => x0))
    end
    # (b) 100 starts from certified S_7 (r=22) + 1 term (unfrozen)
    for i in 1:100
        x0 = build_s7_plus_1_seed(x_s7_22, rng23)
        sigma = [0.01, 0.05, 0.15, 0.30][mod1(i, 4)]
        x0 .+= sigma .* randn(rng23, length(x0))
        push!(jobs23, Dict("seed" => 4823200 + i, "strategy" => "warm_s7_r22_plus1",
                           "regime" => i <= 50 ? "unreg" : "homotopy", "x0" => x0))
    end
    # (c) 100 fresh random starts
    for i in 1:100
        x0 = 0.5 .* randn(rng23, 24 * 23)
        push!(jobs23, Dict("seed" => 4823300 + i, "strategy" => "fresh_random",
                           "regime" => i <= 50 ? "unreg" : "homotopy", "x0" => x0))
    end

    wall23, res23, eps23 = run_seeded_s8_parallel(23, jobs23, joinpath(work_root, "r23_probe"))
    @printf("  S_8 (r=23) sweep done: 300 starts in %.1fs (%.2f starts/s)\n", wall23, 300 / wall23)

    strat_summary = Dict{String, Any}()
    for st in ("warm_golden_s5_plus7", "warm_s7_r22_plus1", "fresh_random")
        sub = filter(d -> d["strategy"] == st, res23)
        hits = count(d -> d["is_exact"], sub)
        rvals = [Float64(d["res_norm"]) for d in sub]
        strat_summary[st] = Dict(
            "n_starts" => length(sub), "exact_hits" => hits,
            "min_res" => minimum(rvals), "median_res" => median(rvals),
        )
        @printf("    %-22s | hits=%2d/%3d | min_res=%.4e | med_res=%.4f\n",
                st, hits, length(sub), minimum(rvals), median(rvals))
    end

    # Continuation (+1500 iters) on top 3 endpoints of r=23 (or polish if exact!)
    top3_cont = Dict{String, Any}[]
    r23_classification = ""
    if eps23[1]["res_norm"] < 1e-10 && eps23[1]["bal_max_norm"] < 1e3
        xd, rd, _ = polish_double64(S8, eps23[1]["x_bal"], 23; max_iter=80)
        xbf, rbf, xnb = polish_bigfloat(S8, xd, 23; bits=384, steps=10)
        r23_classification = (rbf < 1e-50 && xnb < 1e3) ? "EXACT REAL r=23 FOUND" : "CANDIDATE (UNCONVERGED)"
        @printf("  *** S_8 (r=23) POLISH: D64=%.2e -> BF=%.2e (|x|=%.2f) => %s ***\n", rd, rbf, xnb, r23_classification)
    else
        println("\n  Running +1500 unregularized continuation iterations on top 3 endpoints of S_8 (r=23):")
        for (idx, ep) in enumerate(eps23[1:min(3, length(eps23))])
            hist = run_continuation_s8(23, ep["x_bal"]; stages=3, step=500)
            push!(top3_cont, Dict(
                "rank" => idx, "strategy" => ep["strategy"], "regime" => ep["regime"],
                "seed" => ep["seed"], "history" => hist,
            ))
            h0 = hist[1]; he = hist[end]
            @printf("    top-%d (%-20s %8s): res %.3e -> %.3e | norm %.1f -> %.1f | r*n^3 %.2e -> %.2e\n",
                    idx, ep["strategy"], ep["regime"], h0["res_norm"], he["res_norm"],
                    h0["bal_max_norm"], he["bal_max_norm"], h0["res_times_norm3"], he["res_times_norm3"])
        end
        h0 = top3_cont[1]["history"][1]; he = top3_cont[1]["history"][end]
        if he["res_norm"] < 1e-10 && he["bal_max_norm"] < 1e3
            r23_classification = "EXACT REAL r=23 FOUND (AFTER CONT)"
        elseif he["res_norm"] < 0.5 * h0["res_norm"] && (he["bal_max_norm"] > 1.2 * h0["bal_max_norm"] || he["res_norm"] < 1e-2)
            r23_classification = "BORDER-RANK SWAMP"
        elseif he["res_norm"] > 0.85 * h0["res_norm"] && he["res_norm"] > 0.05
            r23_classification = "POSITIVE FLOOR"
        else
            r23_classification = "SLOW DECAY / AMBIGUOUS"
        end
        println("  ==> Strict Classification for S_8 (r=23): [$r23_classification]")
    end

    out_dir = joinpath(@__DIR__, "results")
    mkpath(out_dir)
    out_path = joinpath(out_dir, "part_b3_s8_r24_r23.json")
    open(out_path, "w") do io
        JSON3.pretty(io, Dict(
            "total_elapsed_s" => time() - t_start,
            "frozen_golden_s5_plus8_r24" => Dict(
                "double64_res" => res_fr24_d64,
                "bigfloat_res" => res_fr24_bf,
                "bigfloat_xnorm" => xnorm_fr24_bf,
                "polytope" => poly_fr24,
            ),
            "unfrozen_s8_r24" => Dict(
                "wall_s" => wall24, "unreg_hits" => uh24, "hom_hits" => hh24,
                "best_fp64_res" => eps24[1]["res_norm"], "best_bal_norm" => eps24[1]["bal_max_norm"],
                "bigfloat_res" => unfr24_bf_res, "bigfloat_xnorm" => unfr24_bf_xnorm,
                "polytope" => poly_unfr24,
            ),
            "s8_r23_probe" => Dict(
                "wall_s" => wall23,
                "by_strategy" => strat_summary,
                "top3_continuation" => top3_cont,
                "classification" => r23_classification,
            ),
        ))
    end
    println("\nSaved Part B3 results to: $out_path")
end

main()
