#!/usr/bin/env julia
"""
Phase 4 (Track B): Complete the Real Clifford Peeling Ladder for S_6 (8x8x6) and S_7 (8x8x7).

Uses smart bracket pruning starting from middle ranks:
  - S_6: range r in 16..20, starting at r = 18
  - S_7: range r in 18..22, starting at r = 20
If r_0 is certified exact (< 1e-50 in BigFloat), skips r > r_0 and searches downward.
If r_0 hits a hard floor, checks r_0 + 1 upward and skips deeper ranks below r_0.

For the sharpest surviving target on S_6 and S_7, computes dual-kernel sigma_{d+1}(E)
and sphere-pencil diagnostics (D_+(y) / multi-point [D_+(y_1), D_+(y_2)]).
"""

using LinearAlgebra
using Random
using Printf
using JSON3

BLAS.set_num_threads(1)

const REPO_ROOT = abspath(joinpath(@__DIR__, "..", ".."))
include(joinpath(REPO_ROOT, "code", "parallel_sweep.jl"))
using .ParallelSweep
using .ParallelSweep.CliffordTensors
using .ParallelSweep.LMSolver

function dual_kernel_and_pencil_diagnostics(k::Int, r::Int, x_bal::Vector{Float64}; n_samples::Int=2000)
    Sk = canonical_sk_slices(k, Float64)
    W, U, V = unpack_real(x_bal, k, 8, 8, r)
    d = r - 8

    # Build A_a = diag(W[a, :]) * V^T (shape r x 8) so U * A_a ≈ Sk[a, :, :]
    A_list = [Diagonal(W[a, :]) * transpose(V) for a in 1:k]
    E = hcat([A_list[a] - A_list[1] * Sk[a, :, :] for a in 2:k]...)  # r x 8(k-1)

    sA0 = svdvals(A_list[1])
    sE = svdvals(E)

    # Sphere-pencil D_+(y) = A_1 + (sum y_a A_{a+1}) * (sum y_a J_a)
    rng = MersenneTwister(9991 + 100 * k + r)
    dim_s = k - 1

    function eval_Dplus(y::Vector{Float64})
        Jy = zeros(Float64, 8, 8)
        Ay = zeros(Float64, r, 8)
        for a in 1:dim_s
            Jy .+= y[a] .* @view(Sk[a + 1, :, :])
            Ay .+= y[a] .* A_list[a + 1]
        end
        return A_list[1] + Ay * Jy
    end

    # Single-point D_+(y) has shape r x 8, so sigma_{d+1} exists only if d < 8.
    # For d >= 8, m-point pencil [D_+(y_1), ..., D_+(y_m)] has 8*m columns and still satisfies
    # U * [D_+(y_1), ..., D_+(y_m)] = 0 => rank <= d for any exact decomposition!
    m_pts = cld(d + 1, 8)
    max_s_dplus1 = 0.0
    max_s_dplus1_rel = 0.0
    for s_idx in 1:n_samples
        blocks = Matrix{Float64}[]
        for p in 1:m_pts
            y = randn(rng, dim_s)
            if s_idx <= dim_s && p == 1
                fill!(y, 0.0)
                y[s_idx] = 1.0
            else
                y ./= norm(y)
            end
            push!(blocks, eval_Dplus(y))
        end
        D_mat = m_pts == 1 ? blocks[1] : hcat(blocks...)
        sv = svdvals(D_mat)
        if d + 1 <= length(sv)
            val = sv[d + 1]
            rel = val / max(sv[1], 1e-15)
            val > max_s_dplus1 && (max_s_dplus1 = val)
            rel > max_s_dplus1_rel && (max_s_dplus1_rel = rel)
        end
    end

    return Dict{String, Any}(
        "k" => k,
        "r" => r,
        "d" => d,
        "E_shape" => [size(E, 1), size(E, 2)],
        "sigma_min_A0" => sA0[end],
        "cond_A0" => sA0[1] / max(sA0[end], 1e-15),
        "sigma_d_E" => sE[d],
        "sigma_dplus1_E" => d + 1 <= length(sE) ? sE[d + 1] : 0.0,
        "ratio_s_dplus1_to_s1_E" => d + 1 <= length(sE) ? sE[d + 1] / sE[1] : 0.0,
        "err_UA0" => norm(U * A_list[1] - Matrix{Float64}(I, 8, 8)),
        "err_UE" => norm(U * E),
        "pencil_m_points" => m_pts,
        "pencil_n_samples" => n_samples,
        "max_sphere_sigma_dplus1_Dplus" => max_s_dplus1,
        "max_sphere_sigma_dplus1_rel" => max_s_dplus1_rel,
    )
end

function run_single_rank(tensor_name::String, r::Int, base_seed::Int, work_root::String;
                         n_unreg::Int=200, n_hom::Int=200)
    name = "$(tensor_name)_R_r$(r)"
    tasks = Dict{String, Any}[
        Dict("name" => name, "tensor" => tensor_name, "field" => "real", "r" => r,
             "n_unreg" => n_unreg, "n_hom" => n_hom, "base_seed" => base_seed)
    ]
    wdir = joinpath(work_root, name)
    meta, merged, cert, best_eps = run_parallel_sweep(
        tasks, wdir;
        n_workers=16,
        continuation_stages=4,
        continuation_step=500,
        polish_exact=true,
    )
    return meta, merged[name], get(cert, name, nothing), best_eps[name]
end

function search_tensor_ladder(tensor_name::String, k::Int, r_min::Int, r_mid::Int, r_max::Int,
                              seed_offset::Int, work_root::String)
    println("\n=== Smart Ladder Search for $tensor_name (k=$k, range $r_min..$r_max, start r=$r_mid) ===")
    results = Dict{String, Any}()
    certified = Dict{String, Any}()
    metas = Dict{String, Any}()
    endpoints = Dict{Int, Any}()
    tested = Set{Int}()

    function test_r(r::Int)
        if r in tested || r < r_min || r > r_max
            return nothing
        end
        push!(tested, r)
        meta, rec, cert, ep = run_single_rank(tensor_name, r, seed_offset + r * 1000, work_root)
        name = rec["name"]
        results[name] = rec
        metas[name] = meta
        endpoints[r] = ep
        if cert !== nothing
            certified[name] = cert
        end
        @printf("    [%s wall=%.1fs | %.1f starts/s | RSS=%.0f..%.0f MB]\n",
                name, meta["sweep_wall_s"], meta["agg_starts_per_sec"],
                meta["worker_rss_mb_min"], meta["worker_rss_mb_max"])
        return rec
    end

    is_exact(rec) = startswith(rec["classification"], "REAL EXACT SOLUTION")
    is_hard_floor(rec) = rec["classification"] == "REAL HARD POSITIVE FLOOR"

    rec_mid = test_r(r_mid)
    if is_exact(rec_mid)
        # Skip r > r_mid, descend downward until non-exact
        r_cur = r_mid - 1
        while r_cur >= r_min
            rec = test_r(r_cur)
            if !is_exact(rec)
                # If it's a border-rank swamp, optionally check one more down only if desired;
                # if it's a hard floor, stop descending.
                if is_hard_floor(rec)
                    break
                end
                break
            end
            r_cur -= 1
        end
    else
        # Search upward to find first exact rank
        r_cur = r_mid + 1
        while r_cur <= r_max
            rec = test_r(r_cur)
            if is_exact(rec)
                break
            end
            r_cur += 1
        end
        # If r_mid was NOT a hard floor (e.g. swamp), probe downward until hitting a hard floor or r_min
        if !is_hard_floor(rec_mid)
            r_dn = r_mid - 1
            while r_dn >= r_min
                rec_dn = test_r(r_dn)
                if is_hard_floor(rec_dn)
                    break
                end
                r_dn -= 1
            end
        end
    end

    # Identify sharpest surviving target (highest r that is NOT exact)
    surviving_rs = sort([parse(Int, split(nm, "_r")[2]) for (nm, rec) in results if !is_exact(rec)])
    diag = nothing
    if !isempty(surviving_rs)
        r_sharp = surviving_rs[end]
        ep = endpoints[r_sharp]
        x_use = haskey(ep, "x_bal_after_cont") ? Float64.(ep["x_bal_after_cont"]) : Float64.(ep["x_bal"])
        diag = dual_kernel_and_pencil_diagnostics(k, r_sharp, x_use)
        @printf("  Sharpest surviving (%s, r=%d, d=%d): sigma_{d+1}(E)=%.4e (rel=%.3e), %d-pt max_S sigma_{d+1}(D_+)=%.4e\n",
                tensor_name, r_sharp, diag["d"], diag["sigma_dplus1_E"], diag["ratio_s_dplus1_to_s1_E"],
                diag["pencil_m_points"], diag["max_sphere_sigma_dplus1_Dplus"])
    end

    return Dict{String, Any}(
        "targets" => results,
        "metas" => metas,
        "sharpest_surviving_diag" => diag,
    ), certified
end

function main()
    t_start = time()
    work_root = joinpath(REPO_ROOT, "work", "run002_track_b")

    s6_out, s6_cert = search_tensor_ladder("S_6", 6, 16, 18, 21, 600_000, work_root)
    s7_out, s7_cert = search_tensor_ladder("S_7", 7, 18, 20, 23, 700_000, work_root)

    all_cert = merge(s6_cert, s7_cert)
    total_s = time() - t_start
    @printf("\nTrack B completed in %.1fs (%.2f min).\n", total_s, total_s / 60.0)

    out_dir = joinpath(@__DIR__, "results")
    mkpath(out_dir)
    out_summary = joinpath(out_dir, "track_b_real_s6_s7.json")
    open(out_summary, "w") do io
        JSON3.pretty(io, Dict(
            "total_elapsed_s" => total_s,
            "S_6" => s6_out,
            "S_7" => s7_out,
        ))
    end
    println("Saved Track B summary to: $out_summary")

    if !isempty(all_cert)
        out_cert = joinpath(out_dir, "track_b_certified_factors.json")
        open(out_cert, "w") do io
            JSON3.write(io, all_cert)
        end
        println("Saved Track B certified factors ($(length(all_cert)) target(s)) to: $out_cert")
    end
end

main()
