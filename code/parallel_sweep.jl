#!/usr/bin/env julia
"""
Reusable 16-process OS-level sweep coordinator, merger, high-precision polisher
(Double64 -> BigFloat 100-digit), and +2000-iteration swamp/floor continuation runner.
"""
module ParallelSweep

using LinearAlgebra
using Printf
using Statistics
using JSON3
using DoubleFloats

include(joinpath(@__DIR__, "clifford_tensors.jl"))
include(joinpath(@__DIR__, "lm_solver.jl"))
using .CliffordTensors
using .LMSolver

export run_parallel_sweep, run_continuation, classify_and_polish_task

const REPO_ROOT = abspath(joinpath(@__DIR__, ".."))

function make_tensor_f64(tensor_name::String, field::String)
    if tensor_name == "G_5"
        G5, _, _ = build_complex_G5(Float64)
        return G5
    elseif tensor_name == "G_6+"
        G6p, _, _, _, _ = build_complex_G6(Float64)
        return G6p
    elseif tensor_name == "G_6-"
        _, G6m, _, _, _ = build_complex_G6(Float64)
        return G6m
    elseif startswith(tensor_name, "S_")
        k = parse(Int, split(tensor_name, "_")[2])
        Sk = canonical_sk_slices(k, Float64)
        return field == "complex" ? ComplexF64.(Sk) : Sk
    else
        error("Unknown tensor: $tensor_name")
    end
end

function make_tensor_bf(tensor_name::String, field::String, bits::Int)
    return setprecision(BigFloat, bits) do
        if tensor_name == "G_5"
            G5, _, _ = build_complex_G5(BigFloat)
            return G5
        elseif tensor_name == "G_6+"
            G6p, _, _, _, _ = build_complex_G6(BigFloat)
            return G6p
        elseif tensor_name == "G_6-"
            _, G6m, _, _, _ = build_complex_G6(BigFloat)
            return G6m
        elseif startswith(tensor_name, "S_")
            k = parse(Int, split(tensor_name, "_")[2])
            Sk = canonical_sk_slices(k, BigFloat)
            return field == "complex" ? Complex{BigFloat}.(Sk) : Sk
        else
            error("Unknown tensor: $tensor_name")
        end
    end
end

function run_continuation(tensor_name::String, field::String, r::Int, x_init::Vector{Float64};
                          stages::Int=4, iters_per_stage::Int=500)
    T_arr = make_tensor_f64(tensor_name, field)
    ws = field == "complex" ? ComplexLMWorkspace(T_arr, r) : RealLMWorkspace(T_arr, r)
    ws.x .= x_init
    balance_factors!(ws.x, ws)
    eval_residual!(ws.res, ws.x, ws)

    hist = Vector{Dict{String, Any}}()
    total_it = 0
    for st in 0:stages
        xb, bal_norm, bal_col = balanced_metrics(ws.x, ws)
        rn = norm(ws.res)
        push!(hist, Dict{String, Any}(
            "extra_iters" => total_it,
            "res_norm" => rn,
            "bal_max_norm" => bal_norm,
            "bal_max_col" => bal_col,
            "res_times_norm3" => rn * bal_norm^3,
        ))
        if st < stages
            ws.x .= xb
            lm_solve!(ws; lam=0.0, max_iter=iters_per_stage, tol_res=1e-15, tol_step=1e-15)
            eval_residual!(ws.res, ws.x, ws)
            total_it += iters_per_stage
        end
    end
    xb_final, bn_final, _ = balanced_metrics(ws.x, ws)
    return hist, xb_final, norm(ws.res), bn_final
end

function launch_workers(tasks::Vector{Dict{String, Any}}, work_dir::String; n_workers::Int=16)
    mkpath(work_dir)
    spec_path = joinpath(work_dir, "spec.json")
    open(spec_path, "w") do io
        JSON3.write(io, Dict("tasks" => tasks))
    end

    worker_script = joinpath(REPO_ROOT, "code", "lm_worker.jl")
    env_dir = joinpath(REPO_ROOT, "env_lm")
    julia_exe = Base.julia_cmd().exec[1]

    env = copy(ENV)
    env["OPENBLAS_NUM_THREADS"] = "1"
    env["OMP_NUM_THREADS"] = "1"
    env["JULIA_NUM_THREADS"] = "1"

    t0 = time()
    procs = Base.Process[]
    out_paths = String[]
    for wid in 1:n_workers
        out_p = joinpath(work_dir, @sprintf("worker_%02d.json", wid))
        push!(out_paths, out_p)
        cmd = setenv(`$julia_exe --project=$env_dir $worker_script $spec_path $wid $n_workers $out_p`, env)
        push!(procs, run(cmd; wait=false))
    end

    for (wid, p) in enumerate(procs)
        wait(p)
        if !success(p)
            error("Worker $wid failed with exit code $(p.exitcode)")
        end
    end
    wall_s = time() - t0

    worker_data = [JSON3.read(read(p, String)) for p in out_paths]
    rss_vals = [Float64(w["rss_mb"]) for w in worker_data]
    return worker_data, wall_s, rss_vals
end

function run_parallel_sweep(tasks::Vector{Dict{String, Any}}, work_dir::String;
                            n_workers::Int=16,
                            continuation_stages::Int=4,
                            continuation_step::Int=500,
                            polish_exact::Bool=true)
    worker_data, wall_s, rss_vals = launch_workers(tasks, work_dir; n_workers=n_workers)

    merged_results = Dict{String, Any}()
    certified_factors = Dict{String, Any}()
    best_endpoints_out = Dict{String, Any}()

    for (t_idx, task) in enumerate(tasks)
        name = String(task["name"])
        tensor_name = String(task["tensor"])
        field = String(task["field"])
        r = Int(task["r"])

        unreg_hits = 0
        hom_hits = 0
        n_unreg = 0
        n_hom = 0
        all_unreg_res = Float64[]
        all_hom_res = Float64[]
        all_top = Vector{Dict{String, Any}}()
        best_exact = nothing

        for wd in worker_data
            tr = wd["tasks"][t_idx]
            unreg_hits += Int(tr["unreg_hits"])
            hom_hits += Int(tr["hom_hits"])
            n_unreg += Int(tr["n_unreg_done"])
            n_hom += Int(tr["n_hom_done"])
            append!(all_unreg_res, Float64.(tr["unreg_res"]))
            append!(all_hom_res, Float64.(tr["hom_res"]))
            for ep in tr["top_endpoints"]
                push!(all_top, Dict{String, Any}(
                    "regime" => String(ep["regime"]),
                    "seed" => Int(ep["seed"]),
                    "res_norm" => Float64(ep["res_norm"]),
                    "bal_max_norm" => Float64(ep["bal_max_norm"]),
                    "bal_max_col" => Float64(ep["bal_max_col"]),
                    "iters" => Int(ep["iters"]),
                    "x_bal" => Float64.(ep["x_bal"]),
                ))
            end
            be = tr["best_exact"]
            if be !== nothing
                rn = Float64(be["res_norm"])
                if best_exact === nothing || rn < best_exact["res_norm"]
                    best_exact = Dict{String, Any}(
                        "regime" => String(be["regime"]),
                        "seed" => Int(be["seed"]),
                        "res_norm" => rn,
                        "bal_max_norm" => Float64(be["bal_max_norm"]),
                        "bal_max_col" => Float64(be["bal_max_col"]),
                        "iters" => Int(be["iters"]),
                        "x_bal" => Float64.(be["x_bal"]),
                    )
                end
            end
        end

        sort!(all_top, by = d -> d["res_norm"])
        top3 = all_top[1:min(3, length(all_top))]
        best_ep = top3[1]

        rec = Dict{String, Any}(
            "name" => name,
            "tensor" => tensor_name,
            "field" => field,
            "r" => r,
            "n_unreg" => n_unreg,
            "n_hom" => n_hom,
            "unreg_hits" => unreg_hits,
            "hom_hits" => hom_hits,
            "best_unreg_res" => isempty(all_unreg_res) ? NaN : minimum(all_unreg_res),
            "median_unreg_res" => isempty(all_unreg_res) ? NaN : median(all_unreg_res),
            "best_hom_res" => isempty(all_hom_res) ? NaN : minimum(all_hom_res),
            "median_hom_res" => isempty(all_hom_res) ? NaN : median(all_hom_res),
            "best_overall_res" => best_ep["res_norm"],
            "best_overall_bal_norm" => best_ep["bal_max_norm"],
            "best_overall_regime" => best_ep["regime"],
            "best_overall_seed" => best_ep["seed"],
        )

        # Save best endpoint vector for downstream dual-kernel/pencil diagnostics
        best_endpoints_out[name] = Dict{String, Any}(
            "x_bal" => best_ep["x_bal"],
            "res_norm" => best_ep["res_norm"],
            "bal_max_norm" => best_ep["bal_max_norm"],
        )

        if best_exact !== nothing && polish_exact
            T_f64 = make_tensor_f64(tensor_name, field)
            x_d64, res_d64, it_d64 = polish_double64(T_f64, best_exact["x_bal"], r; max_iter=80)
            T_bf = make_tensor_bf(tensor_name, field, 384)
            x_bf, res_bf, xnorm_bf = if field == "complex"
                polish_bigfloat(T_bf, x_d64, r; bits=384, steps=10)
            else
                polish_bigfloat(T_f64, x_d64, r; bits=384, steps=10)
            end
            rec["double64_res"] = res_d64
            rec["double64_iters"] = it_d64
            rec["bigfloat_res"] = res_bf
            rec["bigfloat_xnorm"] = xnorm_bf
            rec["classification"] = (res_bf < 1e-50 && xnorm_bf < 1e3) ?
                (field == "complex" ? "COMPLEX EXACT SOLUTION" : "REAL EXACT SOLUTION") :
                "EXACT CANDIDATE (UNCONVERGED POLISH)"
            certified_factors[name] = Dict{String, Any}(
                "tensor" => tensor_name,
                "field" => field,
                "r" => r,
                "seed" => best_exact["seed"],
                "regime" => best_exact["regime"],
                "fp64_res" => best_exact["res_norm"],
                "double64_res" => res_d64,
                "bigfloat_res" => res_bf,
                "bigfloat_xnorm" => xnorm_bf,
                "x_fp64" => Float64.(x_bf),
                "x_100digits" => [string(v) for v in x_bf],
            )
            @printf("  %-14s | hits=%3d/%3d (unreg/hom) | fp64=%.2e | D64=%.2e | BF=%.2e (|x|=%.2f) -> %s\n",
                    name, unreg_hits, hom_hits, best_exact["res_norm"], res_d64, res_bf, xnorm_bf, rec["classification"])
        else
            # Run +2000 unregularized continuation on top 3 endpoints
            cont_list = Vector{Dict{String, Any}}()
            best_after_res = Inf
            best_after_x = best_ep["x_bal"]
            for (ep_idx, ep) in enumerate(top3)
                hist, xb_end, rn_end, bn_end = run_continuation(
                    tensor_name, field, r, ep["x_bal"];
                    stages=continuation_stages, iters_per_stage=continuation_step
                )
                push!(cont_list, Dict{String, Any}(
                    "rank_idx" => ep_idx,
                    "regime" => ep["regime"],
                    "seed" => ep["seed"],
                    "history" => hist,
                ))
                if rn_end < best_after_res
                    best_after_res = rn_end
                    best_after_x = xb_end
                end
            end
            rec["continuation_top3"] = cont_list
            best_endpoints_out[name]["x_bal_after_cont"] = best_after_x
            best_endpoints_out[name]["res_after_cont"] = best_after_res

            # Classify strictly using the best continuation trajectory
            h0 = cont_list[1]["history"][1]
            h_end = cont_list[1]["history"][end]
            r0 = h0["res_norm"]
            r_end = h_end["res_norm"]
            n0 = h0["bal_max_norm"]
            n_end = h_end["bal_max_norm"]
            prod0 = h0["res_times_norm3"]
            prod_end = h_end["res_times_norm3"]

            prefix = field == "complex" ? "COMPLEX" : "REAL"
            if r_end < 1e-10 && n_end < 1e3
                T_f64 = make_tensor_f64(tensor_name, field)
                x_d64, res_d64, it_d64 = polish_double64(T_f64, best_after_x, r; max_iter=80)
                T_bf = make_tensor_bf(tensor_name, field, 384)
                x_bf, res_bf, xnorm_bf = if field == "complex"
                    polish_bigfloat(T_bf, x_d64, r; bits=384, steps=10)
                else
                    polish_bigfloat(T_f64, x_d64, r; bits=384, steps=10)
                end
                rec["double64_res"] = res_d64
                rec["bigfloat_res"] = res_bf
                rec["bigfloat_xnorm"] = xnorm_bf
                rec["classification"] = (res_bf < 1e-50 && xnorm_bf < 1e3) ?
                    "$prefix EXACT SOLUTION (AFTER CONT)" : "$prefix BORDER-RANK SWAMP"
                if res_bf < 1e-50 && xnorm_bf < 1e3
                    certified_factors[name] = Dict{String, Any}(
                        "tensor" => tensor_name,
                        "field" => field,
                        "r" => r,
                        "fp64_res" => r_end,
                        "double64_res" => res_d64,
                        "bigfloat_res" => res_bf,
                        "bigfloat_xnorm" => xnorm_bf,
                        "x_fp64" => Float64.(x_bf),
                        "x_100digits" => [string(v) for v in x_bf],
                    )
                end
            elseif r_end < 0.5 * r0 && (n_end > 1.2 * n0 || r_end < 1e-2)
                rec["classification"] = "$prefix BORDER-RANK SWAMP"
            elseif r_end > 0.85 * r0 && r_end > 0.05
                rec["classification"] = "$prefix HARD POSITIVE FLOOR"
            else
                rec["classification"] = "$prefix AMBIGUOUS / SLOW DECAY"
            end
            @printf("  %-14s | hits=  0/  0 | res: %.3e -> %.3e | norm: %.1f -> %.1f | r*n^3: %.2e -> %.2e -> %s\n",
                    name, r0, r_end, n0, n_end, prod0, prod_end, rec["classification"])
        end

        merged_results[name] = rec
    end

    total_starts = sum(Int(t["n_unreg"]) + Int(t["n_hom"]) for t in tasks)
    meta = Dict{String, Any}(
        "n_workers" => n_workers,
        "sweep_wall_s" => wall_s,
        "total_starts" => total_starts,
        "agg_starts_per_sec" => total_starts / wall_s,
        "worker_rss_mb_min" => minimum(rss_vals),
        "worker_rss_mb_max" => maximum(rss_vals),
        "worker_rss_mb_mean" => mean(rss_vals),
    )
    return meta, merged_results, certified_factors, best_endpoints_out
end

end # module ParallelSweep
