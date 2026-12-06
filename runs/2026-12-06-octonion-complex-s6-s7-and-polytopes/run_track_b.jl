#!/usr/bin/env julia
"""
Run 003 — Track B: Rigorous Audit of the `res ≈ sqrt(2)` Floor on Real S_6 (r=17) & S_7 (r=19).

1. Extracts best Run 002 endpoints for S_6 (r=17, r=18) and S_7 (r=19, r=20) from the
   archived Run 002 worker shards, plus exact S_6 (r=20) and S_7 (r=22).
2. Audits the residual tensor R = T_hat - S_k at the best sqrt(2) endpoints of
   S_6 (r=17) and S_7 (r=19): ||R||_F^2 vs 2.0, mode-1/2/3 unfolding singular values,
   per-slice Frobenius norms, ranks, and symmetry/skew-symmetry decomposition.
3. Anti-trap warm-start pruning test:
   Constructs 50 warm-started initializations at r=17 (for S_6) and r=19 (for S_7) by
   pruning/merging terms from (r+1) swamp endpoints and exact (r+3) solutions + small
   perturbations, and runs 50 long LM/homotopy trajectories (max_iter = 2000) across
   16 OS workers to test if ANY trajectory breaks strictly below res < 1.3.
"""

using LinearAlgebra
using Random
using Printf
using Statistics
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
    @assert !isempty(files) "No archive found matching $prefix in $arch_dir"
    sort!(files)
    return joinpath(arch_dir, files[end])
end

function extract_best_endpoint_from_workers(wdir::String)
    best_rn = Inf
    best_x = Float64[]
    for wid in 1:16
        p = joinpath(wdir, @sprintf("worker_%02d.json", wid))
        !isfile(p) && continue
        wd = JSON3.read(read(p, String))
        for ep in wd["tasks"][1]["top_endpoints"]
            rn = Float64(ep["res_norm"])
            if rn < best_rn
                best_rn = rn
                best_x = Float64.(ep["x_bal"])
            end
        end
    end
    @assert isfinite(best_rn) "No endpoints found in $wdir"
    return best_rn, best_x
end

function audit_residual_tensor(k::Int, r::Int, x_init::Vector{Float64})
    Sk = canonical_sk_slices(k, Float64)
    ws = RealLMWorkspace(Sk, r)
    ws.x .= x_init
    balance_factors!(ws.x, ws)
    # Polish 500 unregularized steps to sit cleanly on the floor
    lm_solve!(ws; lam=0.0, max_iter=500, tol_res=1e-15, tol_step=1e-15)
    eval_residual!(ws.res, ws.x, ws)

    W, U, V = unpack_real(ws.x, k, 8, 8, r)
    T_hat = zeros(Float64, k, 8, 8)
    for m in 1:r, s in 1:k, j in 1:8, i in 1:8
        T_hat[s, i, j] += W[s, m] * U[i, m] * V[j, m]
    end
    R = T_hat .- Sk
    res_norm = norm(R)
    res_sq = res_norm^2

    # Mode unfoldings
    M1 = reshape(R, k, 64)
    M2 = reshape(permutedims(R, (2, 1, 3)), 8, 8 * k)
    M3 = reshape(permutedims(R, (3, 1, 2)), 8, 8 * k)
    sv1 = svdvals(M1)
    sv2 = svdvals(M2)
    sv3 = svdvals(M3)

    # Per-slice analysis
    slices_info = Vector{Dict{String, Any}}()
    for s in 1:k
        Rs = R[s, :, :]
        svs = svdvals(Rs)
        sym_norm = norm(0.5 .* (Rs .+ transpose(Rs)))
        skew_norm = norm(0.5 .* (Rs .- transpose(Rs)))
        push!(slices_info, Dict{String, Any}(
            "slice" => s,
            "frob_norm" => norm(Rs),
            "frob_sq" => norm(Rs)^2,
            "sym_norm" => sym_norm,
            "skew_norm" => skew_norm,
            "top4_sv" => svs[1:4],
            "num_sv_gt_1e-2" => count(x -> x > 1e-2, svs),
        ))
    end

    # Also check Frobenius inner product with each basis slice S_k[s] and orthogonality
    # Check if R is supported on a single 2D subspace of rows/cols
    return Dict{String, Any}(
        "k" => k,
        "r" => r,
        "res_norm" => res_norm,
        "res_sq" => res_sq,
        "diff_from_2" => abs(res_sq - 2.0),
        "mode1_sv" => sv1,
        "mode2_sv" => sv2,
        "mode3_sv" => sv3,
        "slices" => slices_info,
    )
end

function prune_factors_to_rank(W::Matrix{Float64}, U::Matrix{Float64}, V::Matrix{Float64},
                               target_r::Int, mode::String, rng::AbstractRNG)
    k, r_cur = size(W)
    Wc, Uc, Vc = copy(W), copy(U), copy(V)
    while size(Wc, 2) > target_r
        r_now = size(Wc, 2)
        if mode == "drop_smallest"
            norms = [norm(@view Wc[:, m]) * norm(@view Uc[:, m]) * norm(@view Vc[:, m]) for m in 1:r_now]
            idx = argmin(norms)
            keep = [m for m in 1:r_now if m != idx]
            Wc, Uc, Vc = Wc[:, keep], Uc[:, keep], Vc[:, keep]
        elseif mode == "merge_collinear"
            # Find pair (i, j) with largest |cos(w_i, w_j)| and merge them into 1 term
            best_c = -1.0; bi = 1; bj = 2
            for i in 1:r_now, j in (i+1):r_now
                c = abs(dot(@view(Wc[:, i]), @view(Wc[:, j]))) /
                    max(norm(@view Wc[:, i]) * norm(@view Wc[:, j]), 1e-15)
                if c > best_c
                    best_c = c; bi = i; bj = j
                end
            end
            sgn = dot(@view(Wc[:, bi]), @view(Wc[:, bj])) >= 0 ? 1.0 : -1.0
            # Rank-1 best approx of u_i v_i^T + sgn * u_j v_j^T
            M = Wc[:, bi] * transpose(Uc[:, bi]) # dummy; merge on U*V^T directly
            UV_sum = Uc[:, bi] * transpose(Vc[:, bi]) .+ sgn .* (Uc[:, bj] * transpose(Vc[:, bj]))
            F = svd(UV_sum)
            w_avg = 0.5 .* (Wc[:, bi] .+ sgn .* Wc[:, bj])
            Wc[:, bi] = w_avg
            Uc[:, bi] = sqrt(F.S[1]) .* F.U[:, 1]
            Vc[:, bi] = sqrt(F.S[1]) .* F.V[:, 1]
            keep = [m for m in 1:r_now if m != bj]
            Wc, Uc, Vc = Wc[:, keep], Uc[:, keep], Vc[:, keep]
        else
            # Drop random term
            idx = rand(rng, 1:r_now)
            keep = [m for m in 1:r_now if m != idx]
            Wc, Uc, Vc = Wc[:, keep], Uc[:, keep], Vc[:, keep]
        end
    end
    return vcat(vec(Wc), vec(Uc), vec(Vc))
end

function build_warm_starts(k::Int, target_r::Int, x_swamp::Vector{Float64}, r_swamp::Int,
                           x_exact::Vector{Float64}, r_exact::Int, n_starts::Int, seed::Int)
    rng = MersenneTwister(seed)
    Ws, Us, Vs = unpack_real(x_swamp, k, 8, 8, r_swamp)
    We, Ue, Ve = unpack_real(x_exact, k, 8, 8, r_exact)

    starts = Vector{Dict{String, Any}}()
    modes = ["drop_smallest", "merge_collinear", "drop_random"]
    sigmas = [0.005, 0.02, 0.05, 0.15, 0.35]

    for i in 1:n_starts
        use_swamp = (i <= div(n_starts, 2))
        mode = modes[mod1(i, length(modes))]
        sigma = sigmas[mod1(div(i - 1, length(modes)) + 1, length(sigmas))]
        regime = isodd(i) ? "unreg_2000" : "gentle_hom_2000"

        x0 = if use_swamp
            prune_factors_to_rank(Ws, Us, Vs, target_r, mode, rng)
        else
            prune_factors_to_rank(We, Ue, Ve, target_r, mode, rng)
        end
        # Rescale large swamp vectors slightly if norm is huge so perturbations are meaningful
        x0 .+= sigma .* (max(1.0, norm(x0) / sqrt(length(x0))) .* randn(rng, length(x0)))
        push!(starts, Dict{String, Any}(
            "id" => i,
            "source" => use_swamp ? "r+1_swamp" : "exact_r+3",
            "prune_mode" => mode,
            "sigma" => sigma,
            "regime" => regime,
            "x0" => x0,
        ))
    end
    return starts
end

function run_warm_audit_parallel(k::Int, target_r::Int, starts::Vector{Dict{String, Any}}, work_dir::String)
    mkpath(work_dir)
    spec_path = joinpath(work_dir, "warm_spec.json")
    open(spec_path, "w") do io
        JSON3.write(io, Dict("k" => k, "r" => target_r, "starts" => starts))
    end

    worker_code = """
    using LinearAlgebra, JSON3
    BLAS.set_num_threads(1)
    include(raw"$(joinpath(REPO_ROOT, "code", "clifford_tensors.jl"))")
    include(raw"$(joinpath(REPO_ROOT, "code", "lm_solver.jl"))")
    using .CliffordTensors, .LMSolver

    spec = JSON3.read(read(ARGS[1], String))
    wid = parse(Int, ARGS[2])
    nw = parse(Int, ARGS[3])
    outp = ARGS[4]

    k = Int(spec["k"])
    r = Int(spec["r"])
    Sk = canonical_sk_slices(k, Float64)
    ws = RealLMWorkspace(Sk, r)

    res_list = Dict{String, Any}[]
    for (idx, st) in enumerate(spec["starts"])
        mod1(idx, nw) != wid && continue
        ws.x .= Float64.(st["x0"])
        balance_factors!(ws.x, ws)
        regime = String(st["regime"])
        iters = 0
        if regime == "unreg_2000"
            iters = lm_solve!(ws; lam=0.0, max_iter=2000, tol_res=1e-14, tol_step=1e-14)
        else
            for (lam, mi) in ((1e-4, 150), (1e-6, 150), (0.0, 2000))
                iters += lm_solve!(ws; lam=lam, max_iter=mi, tol_res=1e-14, tol_step=1e-14)
                balance_factors!(ws.x, ws)
            end
        end
        eval_residual!(ws.res, ws.x, ws)
        rn = norm(ws.res)
        _, bn, _ = balanced_metrics(ws.x, ws)
        push!(res_list, Dict{String, Any}(
            "id" => Int(st["id"]),
            "source" => String(st["source"]),
            "prune_mode" => String(st["prune_mode"]),
            "sigma" => Float64(st["sigma"]),
            "regime" => regime,
            "res_norm" => rn,
            "bal_max_norm" => bn,
            "iters" => iters,
        ))
    end
    open(outp, "w") do io
        JSON3.write(io, res_list)
    end
    """
    worker_file = joinpath(work_dir, "warm_worker.jl")
    write(worker_file, worker_code)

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
        cmd = setenv(`$julia_exe --project=$env_dir $worker_file $spec_path $wid $n_workers $outp`, env)
        push!(procs, run(cmd; wait=false))
    end
    for (wid, p) in enumerate(procs)
        wait(p)
        @assert success(p) "Warm worker $wid failed"
    end
    wall_s = time() - t0

    all_res = Dict{String, Any}[]
    for p in out_paths
        arr = JSON3.read(read(p, String))
        for item in arr
            push!(all_res, Dict{String, Any}(string(k) => v for (k, v) in pairs(item)))
        end
    end
    sort!(all_res, by = d -> Float64(d["res_norm"]))
    rvals = [Float64(d["res_norm"]) for d in all_res]
    n_below_1p3 = count(x -> x < 1.3, rvals)
    n_near_sqrt2 = count(x -> abs(x - sqrt(2.0)) < 0.05, rvals)

    return Dict{String, Any}(
        "k" => k,
        "target_r" => target_r,
        "n_trajectories" => length(all_res),
        "wall_s" => wall_s,
        "min_res" => minimum(rvals),
        "median_res" => median(rvals),
        "max_res" => maximum(rvals),
        "n_below_1_3" => n_below_1p3,
        "n_near_sqrt2" => n_near_sqrt2,
        "top5" => all_res[1:min(5, length(all_res))],
    )
end

function main()
    t0 = time()
    work_root = joinpath(REPO_ROOT, "work", "run003_track_b")
    mkpath(work_root)

    # Extract Run 002 Track B archive into work_root/run002_tb
    arch = find_latest_archive("run002_track_b_")
    ext_dir = joinpath(work_root, "run002_tb")
    mkpath(ext_dir)
    run(`tar -xzf $arch -C $ext_dir`)
    tb_root = joinpath(ext_dir, "run002_track_b")

    # Load best endpoints
    _, x_s6_17 = extract_best_endpoint_from_workers(joinpath(tb_root, "S_6_R_r17"))
    _, x_s6_18 = extract_best_endpoint_from_workers(joinpath(tb_root, "S_6_R_r18"))
    _, x_s7_19 = extract_best_endpoint_from_workers(joinpath(tb_root, "S_7_R_r19"))
    _, x_s7_20 = extract_best_endpoint_from_workers(joinpath(tb_root, "S_7_R_r20"))

    cert_p = joinpath(REPO_ROOT, "runs", "2026-12-06-octonion-complex-s5-and-s6-s7-ladder",
                      "results", "track_b_certified_factors.json")
    cert = JSON3.read(read(cert_p, String))
    x_s6_20 = Float64.(cert["S_6_R_r20"]["x_fp64"])
    x_s7_22 = Float64.(cert["S_7_R_r22"]["x_fp64"])

    println("=== 1. Residual Tensor Audit at sqrt(2) Floor Endpoints ===")
    aud_s6 = audit_residual_tensor(6, 17, x_s6_17)
    aud_s7 = audit_residual_tensor(7, 19, x_s7_19)
    for (lbl, aud) in [("S_6 (r=17)", aud_s6), ("S_7 (r=19)", aud_s7)]
        @printf("  %s: ||R||_F = %.8f, ||R||_F^2 = %.8f (|res^2 - 2| = %.3e)\n",
                lbl, aud["res_norm"], aud["res_sq"], aud["diff_from_2"])
        @printf("    mode-1 sv: %s\n", string(round.(aud["mode1_sv"]; digits=4)))
        @printf("    mode-2 sv: %s\n", string(round.(aud["mode2_sv"]; digits=4)))
        @printf("    mode-3 sv: %s\n", string(round.(aud["mode3_sv"]; digits=4)))
        for sl in aud["slices"]
            @printf("    slice %d: ||R_s||=%.4f (sq=%.4f, sym=%.4f, skew=%.4f) top4_sv=%s\n",
                    sl["slice"], sl["frob_norm"], sl["frob_sq"], sl["sym_norm"], sl["skew_norm"],
                    string(round.(sl["top4_sv"]; digits=4)))
        end
    end

    println("\n=== 2. Anti-Trap Warm-Start Pruning Test (50 trajectories x max_iter=2000 each) ===")
    starts_s6 = build_warm_starts(6, 17, x_s6_18, 18, x_s6_20, 20, 50, 3001)
    warm_s6 = run_warm_audit_parallel(6, 17, starts_s6, joinpath(work_root, "warm_s6_17"))
    @printf("  S_6 (r=17) warm-start: min=%.6f, med=%.6f, below_1.3=%d/50, near_sqrt2=%d/50 (wall=%.1fs)\n",
            warm_s6["min_res"], warm_s6["median_res"], warm_s6["n_below_1_3"],
            warm_s6["n_near_sqrt2"], warm_s6["wall_s"])

    starts_s7 = build_warm_starts(7, 19, x_s7_20, 20, x_s7_22, 22, 50, 3002)
    warm_s7 = run_warm_audit_parallel(7, 19, starts_s7, joinpath(work_root, "warm_s7_19"))
    @printf("  S_7 (r=19) warm-start: min=%.6f, med=%.6f, below_1.3=%d/50, near_sqrt2=%d/50 (wall=%.1fs)\n",
            warm_s7["min_res"], warm_s7["median_res"], warm_s7["n_below_1_3"],
            warm_s7["n_near_sqrt2"], warm_s7["wall_s"])

    out_dir = joinpath(@__DIR__, "results")
    mkpath(out_dir)
    out_path = joinpath(out_dir, "track_b_sqrt2_audit.json")
    open(out_path, "w") do io
        JSON3.pretty(io, Dict(
            "total_elapsed_s" => time() - t0,
            "residual_audit" => Dict("S_6_r17" => aud_s6, "S_7_r19" => aud_s7),
            "warm_start_audit" => Dict("S_6_r17" => warm_s6, "S_7_r19" => warm_s7),
        ))
    end
    println("Saved Track B audit to: $out_path")
end

main()
