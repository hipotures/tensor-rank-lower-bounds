#!/usr/bin/env julia
"""
Reusable persistent OS worker for multi-process Julia FP64 LM sweeps.
Enforces BLAS.set_num_threads(1) and writes a single compact JSON file per worker.

Usage:
  OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 JULIA_NUM_THREADS=1 \
    julia --project=env_lm code/lm_worker.jl <spec.json> <worker_id> <n_workers> <out.json>
"""

using LinearAlgebra
using Random
using JSON3

BLAS.set_num_threads(1)

include(joinpath(@__DIR__, "clifford_tensors.jl"))
include(joinpath(@__DIR__, "lm_solver.jl"))
using .CliffordTensors
using .LMSolver

function build_tensor_workspace(tensor_name::String, field::String, r::Int)
    if tensor_name == "G_5"
        @assert field == "complex"
        G5, _, _ = build_complex_G5(Float64)
        return ComplexLMWorkspace(G5, r)
    elseif tensor_name == "G_6+"
        @assert field == "complex"
        G6p, _, _, _, _ = build_complex_G6(Float64)
        return ComplexLMWorkspace(G6p, r)
    elseif tensor_name == "G_6-"
        @assert field == "complex"
        _, G6m, _, _, _ = build_complex_G6(Float64)
        return ComplexLMWorkspace(G6m, r)
    elseif startswith(tensor_name, "S_")
        k = parse(Int, split(tensor_name, "_")[2])
        Sk = canonical_sk_slices(k, Float64)
        if field == "real"
            return RealLMWorkspace(Sk, r)
        elseif field == "complex"
            return ComplexLMWorkspace(ComplexF64.(Sk), r)
        else
            error("Unknown field: $field")
        end
    else
        error("Unknown tensor: $tensor_name")
    end
end

function run_task_slice(task, worker_id::Int, n_workers::Int)
    name = String(task["name"])
    tensor_name = String(task["tensor"])
    field = String(task["field"])
    r = Int(task["r"])
    n_unreg = Int(task["n_unreg"])
    n_hom = Int(task["n_hom"])
    base_seed = Int(task["base_seed"])
    max_iter_unreg = Int(get(task, "max_iter_unreg", 350))
    top_k = Int(get(task, "top_k", 3))

    ws = build_tensor_workspace(tensor_name, field, r)

    # Disjoint seed indices assigned to this worker (1-based striding)
    unreg_indices = [i for i in worker_id:n_workers:n_unreg]
    hom_indices = [i for i in worker_id:n_workers:n_hom]

    t0 = time()
    unreg_hits = 0
    hom_hits = 0
    unreg_res = Float64[]
    hom_res = Float64[]

    # Maintain top_k smallest-residual endpoints across both regimes (plus best bounded exact hit)
    top_endpoints = Vector{Dict{String, Any}}()
    best_exact = nothing

    function consider_endpoint(regime::String, seed::Int, rn::Float64, iters::Int)
        xb, bal_norm, bal_col = balanced_metrics(ws.x, ws)
        is_exact = (rn < 1e-10) && (bal_norm < 1e3)
        if is_exact
            if regime == "unreg"
                unreg_hits += 1
            else
                hom_hits += 1
            end
            if best_exact === nothing || rn < best_exact["res_norm"]
                best_exact = Dict{String, Any}(
                    "regime" => regime,
                    "seed" => seed,
                    "res_norm" => rn,
                    "bal_max_norm" => bal_norm,
                    "bal_max_col" => bal_col,
                    "iters" => iters,
                    "x_bal" => xb,
                )
            end
        end
        # Keep top_k overall lowest residual (preferring bounded if tied)
        if length(top_endpoints) < top_k || rn < top_endpoints[end]["res_norm"]
            entry = Dict{String, Any}(
                "regime" => regime,
                "seed" => seed,
                "res_norm" => rn,
                "bal_max_norm" => bal_norm,
                "bal_max_col" => bal_col,
                "iters" => iters,
                "x_bal" => xb,
            )
            push!(top_endpoints, entry)
            sort!(top_endpoints, by = d -> d["res_norm"])
            if length(top_endpoints) > top_k
                pop!(top_endpoints)
            end
        end
    end

    for idx in unreg_indices
        seed = base_seed + idx
        rng = MersenneTwister(seed)
        rn, iters = run_unreg_lm!(ws, rng; max_iter=max_iter_unreg)
        push!(unreg_res, rn)
        consider_endpoint("unreg", seed, rn, iters)
    end

    for idx in hom_indices
        seed = base_seed + 100_000 + idx
        rng = MersenneTwister(seed)
        rn, iters = run_homotopy_lm!(ws, rng)
        push!(hom_res, rn)
        consider_endpoint("homotopy", seed, rn, iters)
    end

    elapsed = time() - t0
    return Dict{String, Any}(
        "name" => name,
        "tensor" => tensor_name,
        "field" => field,
        "r" => r,
        "n_unreg_done" => length(unreg_indices),
        "n_hom_done" => length(hom_indices),
        "unreg_hits" => unreg_hits,
        "hom_hits" => hom_hits,
        "unreg_res" => unreg_res,
        "hom_res" => hom_res,
        "top_endpoints" => top_endpoints,
        "best_exact" => best_exact,
        "elapsed_s" => elapsed,
    )
end

function get_rss_mb()
    try
        for line in eachline("/proc/self/status")
            if startswith(line, "VmRSS:")
                kb = parse(Float64, split(line)[2])
                return kb / 1024.0
            end
        end
    catch
    end
    return -1.0
end

function main()
    @assert length(ARGS) == 4 "Usage: lm_worker.jl <spec.json> <worker_id> <n_workers> <out.json>"
    spec_path = ARGS[1]
    worker_id = parse(Int, ARGS[2])
    n_workers = parse(Int, ARGS[3])
    out_path = ARGS[4]

    spec = JSON3.read(read(spec_path, String))
    t_total = time()
    task_results = Dict{String, Any}[]
    for task in spec["tasks"]
        push!(task_results, run_task_slice(task, worker_id, n_workers))
    end
    out = Dict{String, Any}(
        "worker_id" => worker_id,
        "n_workers" => n_workers,
        "total_elapsed_s" => time() - t_total,
        "rss_mb" => get_rss_mb(),
        "tasks" => task_results,
    )
    mkpath(dirname(out_path))
    open(out_path, "w") do io
        JSON3.write(io, out)
    end
end

main()
