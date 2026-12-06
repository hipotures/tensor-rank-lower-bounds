#!/usr/bin/env julia
"""
Phase 3 (Track A): Complex Discriminator for G_5 (4x4x5 over C) and S_5 (8x8x5 over C).

Runs 16 independent OS worker processes (200 unreg + 200 homotopy starts per target):
  - G_5 (complex): r = 7, 8, 9
  - S_5 (complex): r = 14, 15, 16

Polishes any exact hit in Double64 -> BigFloat (100 digits).
Runs +2000 unregularized continuation iterations on the top 3 endpoints of every surviving target.
"""

using LinearAlgebra
using Printf
using JSON3

BLAS.set_num_threads(1)

const REPO_ROOT = abspath(joinpath(@__DIR__, "..", ".."))
include(joinpath(REPO_ROOT, "code", "parallel_sweep.jl"))
using .ParallelSweep

function main()
    tasks = Dict{String, Any}[
        Dict("name" => "G5_C_r7",  "tensor" => "G_5", "field" => "complex", "r" => 7,  "n_unreg" => 200, "n_hom" => 200, "base_seed" => 10000),
        Dict("name" => "G5_C_r8",  "tensor" => "G_5", "field" => "complex", "r" => 8,  "n_unreg" => 200, "n_hom" => 200, "base_seed" => 20000),
        Dict("name" => "G5_C_r9",  "tensor" => "G_5", "field" => "complex", "r" => 9,  "n_unreg" => 200, "n_hom" => 200, "base_seed" => 30000),
        Dict("name" => "S5_C_r14", "tensor" => "S_5", "field" => "complex", "r" => 14, "n_unreg" => 200, "n_hom" => 200, "base_seed" => 40000),
        Dict("name" => "S5_C_r15", "tensor" => "S_5", "field" => "complex", "r" => 15, "n_unreg" => 200, "n_hom" => 200, "base_seed" => 50000),
        Dict("name" => "S5_C_r16", "tensor" => "S_5", "field" => "complex", "r" => 16, "n_unreg" => 200, "n_hom" => 200, "base_seed" => 60000),
    ]

    work_dir = joinpath(REPO_ROOT, "work", "run002_track_a")
    println("=== Track A: Complex G_5 (r=7,8,9) & S_5 (r=14,15,16) on 16 OS workers ===")
    meta, merged, certified, _ = run_parallel_sweep(
        tasks, work_dir;
        n_workers=16,
        continuation_stages=4,
        continuation_step=500,
        polish_exact=true,
    )

    @printf("\nTrack A Sweep Meta: %d starts across %d workers in %.2fs (%.2f starts/s agg) | worker RSS: %.1f..%.1f MB\n",
            meta["total_starts"], meta["n_workers"], meta["sweep_wall_s"],
            meta["agg_starts_per_sec"], meta["worker_rss_mb_min"], meta["worker_rss_mb_max"])

    out_dir = joinpath(@__DIR__, "results")
    mkpath(out_dir)
    out_summary = joinpath(out_dir, "track_a_complex_s5_g5.json")
    open(out_summary, "w") do io
        JSON3.pretty(io, Dict("meta" => meta, "targets" => merged))
    end
    println("Saved Track A summary to: $out_summary")

    if !isempty(certified)
        out_cert = joinpath(out_dir, "track_a_certified_factors.json")
        open(out_cert, "w") do io
            JSON3.write(io, certified)
        end
        println("Saved Track A certified factors ($(length(certified)) target(s)) to: $out_cert")
    end
end

main()
