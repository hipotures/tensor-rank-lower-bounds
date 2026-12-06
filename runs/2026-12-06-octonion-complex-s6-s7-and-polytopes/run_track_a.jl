#!/usr/bin/env julia
"""
Run 003 — Track A (Highest Priority): Complex Discriminator for G_6^+, S_7, and S_6.

1. G_6^+ (6x4x4 over C): r = 8, 9, 10 (100 unreg + 100 homotopy each).
2. S_7 (7x8x8 over C): smart bracket search in r in 18..21 starting at r = 19
   (200 unreg + 200 homotopy each).
3. S_6 (6x8x8 over C): smart bracket search in r in 16..19 starting at r = 17
   (200 unreg + 200 homotopy each).

Every exact hit is polished in Double64 -> BigFloat (100 digits).
Every surviving target gets +2000 unregularized continuation iterations on its top 3 endpoints.
"""

using LinearAlgebra
using Printf
using JSON3

BLAS.set_num_threads(1)

const REPO_ROOT = abspath(joinpath(@__DIR__, "..", ".."))
include(joinpath(REPO_ROOT, "code", "parallel_sweep.jl"))
using .ParallelSweep

function run_one_target(tensor_name::String, r::Int, n_unreg::Int, n_hom::Int,
                        base_seed::Int, work_root::String)
    tag = replace(tensor_name, "+" => "p", "-" => "m")
    name = "$(tag)_C_r$(r)"
    tasks = Dict{String, Any}[
        Dict("name" => name, "tensor" => tensor_name, "field" => "complex", "r" => r,
             "n_unreg" => n_unreg, "n_hom" => n_hom, "base_seed" => base_seed)
    ]
    wdir = joinpath(work_root, name)
    meta, merged, cert, _ = run_parallel_sweep(
        tasks, wdir;
        n_workers=16,
        continuation_stages=4,
        continuation_step=500,
        polish_exact=true,
    )
    rec = merged[name]
    @printf("    [%s wall=%.1fs | %.2f starts/s | RSS=%.0f..%.0f MB]\n",
            name, meta["sweep_wall_s"], meta["agg_starts_per_sec"],
            meta["worker_rss_mb_min"], meta["worker_rss_mb_max"])
    flush(stdout)
    return meta, rec, get(cert, name, nothing)
end

function smart_complex_search(tensor_name::String, r_min::Int, r_start::Int, r_max::Int,
                              seed_offset::Int, work_root::String;
                              n_unreg::Int=200, n_hom::Int=200)
    println("\n=== Smart Complex Search: $tensor_name (range $r_min..$r_max, start r=$r_start) ===")
    flush(stdout)
    results = Dict{String, Any}()
    metas = Dict{String, Any}()
    certified = Dict{String, Any}()
    tested = Set{Int}()

    function test_r(r::Int)
        if r in tested || r < r_min || r > r_max
            return nothing
        end
        push!(tested, r)
        meta, rec, cert = run_one_target(tensor_name, r, n_unreg, n_hom, seed_offset + r * 1000, work_root)
        nm = rec["name"]
        results[nm] = rec
        metas[nm] = meta
        if cert !== nothing
            certified[nm] = cert
        end
        return rec
    end

    is_exact(rec) = startswith(rec["classification"], "COMPLEX EXACT SOLUTION")
    is_hard_floor(rec) = rec["classification"] == "COMPLEX HARD POSITIVE FLOOR"

    rec0 = test_r(r_start)
    if is_exact(rec0)
        # Skip r > r_start; search downward to find exact/border transition
        r_dn = r_start - 1
        while r_dn >= r_min
            rec = test_r(r_dn)
            if !is_exact(rec)
                if is_hard_floor(rec)
                    break
                end
                # If swamp, check one more down if within range
                r_dn -= 1
                continue
            end
            r_dn -= 1
        end
    else
        # Search upward to find smallest exact complex rank
        r_up = r_start + 1
        while r_up <= r_max
            rec = test_r(r_up)
            if is_exact(rec)
                break
            end
            r_up += 1
        end
        # If r_start was a swamp (not hard floor), probe downward to locate the floor
        if !is_hard_floor(rec0)
            r_dn = r_start - 1
            while r_dn >= r_min
                rec = test_r(r_dn)
                if is_hard_floor(rec)
                    break
                end
                r_dn -= 1
            end
        end
    end

    return Dict{String, Any}("targets" => results, "metas" => metas), certified
end

function main()
    t0 = time()
    work_root = joinpath(REPO_ROOT, "work", "run003_track_a")
    all_cert = Dict{String, Any}()

    # 1. G_6^+ (6x4x4 over C): r = 8, 9, 10 (100 unreg + 100 homotopy)
    println("=== 1. Complex Irreducible Half G_6^+ (6x4x4 over C): r = 8, 9, 10 ===")
    flush(stdout)
    g6_tasks = Dict{String, Any}[
        Dict("name" => "G6p_C_r8",  "tensor" => "G_6+", "field" => "complex", "r" => 8,  "n_unreg" => 100, "n_hom" => 100, "base_seed" => 810000),
        Dict("name" => "G6p_C_r9",  "tensor" => "G_6+", "field" => "complex", "r" => 9,  "n_unreg" => 100, "n_hom" => 100, "base_seed" => 820000),
        Dict("name" => "G6p_C_r10", "tensor" => "G_6+", "field" => "complex", "r" => 10, "n_unreg" => 100, "n_hom" => 100, "base_seed" => 830000),
    ]
    g6_meta, g6_res, g6_cert, _ = run_parallel_sweep(
        g6_tasks, joinpath(work_root, "G6p");
        n_workers=16, continuation_stages=4, continuation_step=500, polish_exact=true,
    )
    merge!(all_cert, g6_cert)
    @printf("    [G6p batch wall=%.1fs | %.2f starts/s | RSS=%.0f..%.0f MB]\n",
            g6_meta["sweep_wall_s"], g6_meta["agg_starts_per_sec"],
            g6_meta["worker_rss_mb_min"], g6_meta["worker_rss_mb_max"])
    flush(stdout)

    # 2. S_7 (7x8x8 over C): start at r = 19, range 18..21
    s7_out, s7_cert = smart_complex_search("S_7", 18, 19, 21, 900_000, work_root; n_unreg=200, n_hom=200)
    merge!(all_cert, s7_cert)

    # 3. S_6 (6x8x8 over C): start at r = 17, range 16..19
    s6_out, s6_cert = smart_complex_search("S_6", 16, 17, 19, 850_000, work_root; n_unreg=200, n_hom=200)
    merge!(all_cert, s6_cert)

    total_s = time() - t0
    @printf("\nTrack A completed in %.1fs (%.2f min).\n", total_s, total_s / 60.0)

    out_dir = joinpath(@__DIR__, "results")
    mkpath(out_dir)
    out_summary = joinpath(out_dir, "track_a_complex_g6_s6_s7.json")
    open(out_summary, "w") do io
        JSON3.pretty(io, Dict(
            "total_elapsed_s" => total_s,
            "G_6+" => Dict("meta" => g6_meta, "targets" => g6_res),
            "S_7" => s7_out,
            "S_6" => s6_out,
        ))
    end
    println("Saved Track A summary to: $out_summary")

    if !isempty(all_cert)
        out_cert = joinpath(out_dir, "track_a_certified_factors.json")
        open(out_cert, "w") do io
            JSON3.write(io, all_cert)
        end
        println("Saved Track A certified factors ($(length(all_cert)) target(s)) to: $out_cert")
    end
end

main()
