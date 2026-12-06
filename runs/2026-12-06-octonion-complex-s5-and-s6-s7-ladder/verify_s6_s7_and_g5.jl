#!/usr/bin/env julia
"""
Phase 2: Zero-Trust Algebraic Sanity Check for k = 6, 7, G_5, and All-Mode Koszul Bounds.

Verifies:
  1. Over 100 random orthonormal k-frames (k=6, 7) in O, Clifford relations
     ||J_a^2 + I_8||_F < 1e-14 and ||J_a J_b + J_b J_a||_F < 1e-14.
  2. Over 20 random k-frames (k=6, 7), solving P J_a^{rand} = J_a^{can} P (a=1..k-1)
     yields an invertible real intertwiner P (nullity 2 for k=6 [Cent = C],
     nullity 1 for k=7 [Cent = R]) confirming unconditional peeling.
  3. Complex irreducible half G_5 (5 x 4 x 4) satisfies all Clifford & invariance checks.
  4. All-mode Koszul flattening border-rank lower bounds K_p for G_5, S_2..S_7, and T_O.
"""

using LinearAlgebra
using Random
using Printf
using JSON3

BLAS.set_num_threads(1)

const REPO_ROOT = abspath(joinpath(@__DIR__, "..", ".."))
include(joinpath(REPO_ROOT, "code", "clifford_tensors.jl"))
using .CliffordTensors

function check_clifford_frames(k::Int, n_frames::Int, rng::AbstractRNG)
    I8 = Matrix{Float64}(I, 8, 8)
    max_sq_err = 0.0
    max_anti_err = 0.0
    max_id_err = 0.0
    for _ in 1:n_frames
        U = random_orthonormal_frame(rng, k)
        S = frame_clifford_slices(U)
        id_err = norm(S[1, :, :] - I8)
        id_err > max_id_err && (max_id_err = id_err)
        for a in 2:k
            Ja = S[a, :, :]
            sq_err = norm(Ja * Ja + I8)
            sq_err > max_sq_err && (max_sq_err = sq_err)
            for b in (a+1):k
                Jb = S[b, :, :]
                anti_err = norm(Ja * Jb + Jb * Ja)
                anti_err > max_anti_err && (max_anti_err = anti_err)
            end
        end
    end
    return Dict{String, Any}(
        "k" => k,
        "n_frames" => n_frames,
        "max_id_err" => max_id_err,
        "max_sq_err" => max_sq_err,
        "max_anti_err" => max_anti_err,
        "pass" => (max_id_err < 1e-14 && max_sq_err < 1e-14 && max_anti_err < 1e-14),
    )
end

function check_intertwiners(k::Int, n_frames::Int, expected_nullity::Int, rng::AbstractRNG)
    S_can = canonical_sk_slices(k, Float64)
    I8 = Matrix{Float64}(I, 8, 8)
    nullities = Int[]
    max_cond = 0.0
    max_intertwine_err = 0.0
    min_abs_det = Inf

    for _ in 1:n_frames
        U = random_orthonormal_frame(rng, k)
        S_rnd = frame_clifford_slices(U)

        # Solve P J_a^{rand} - J_a^{can} P = 0 for a = 2..k
        # vec(P J_a^{rand} - J_a^{can} P) = (kron((J_a^{rand})', I8) - kron(I8, J_a^{can})) vec(P)
        M = zeros(Float64, (k - 1) * 64, 64)
        for idx in 1:(k - 1)
            J_rnd = S_rnd[idx + 1, :, :]
            J_can = S_can[idx + 1, :, :]
            M[(idx-1)*64+1 : idx*64, :] = kron(transpose(J_rnd), I8) .- kron(I8, J_can)
        end
        F = svd(M; full=true)
        null_idx = findall(s -> s < 1e-10, F.S)
        push!(nullities, length(null_idx))
        @assert length(null_idx) == expected_nullity "k=$k expected nullity $expected_nullity, got $(length(null_idx))"

        # Take first null vector, normalize by Frobenius norm / sqrt(8) so orthogonal -> det = +-1
        P = reshape(F.V[:, null_idx[1]], 8, 8)
        P .*= sqrt(8.0) / norm(P)
        cP = cond(P)
        dP = abs(det(P))
        cP > max_cond && (max_cond = cP)
        dP < min_abs_det && (min_abs_det = dP)

        Pinv = inv(P)
        for a in 2:k
            err = norm(P * S_rnd[a, :, :] * Pinv - S_can[a, :, :])
            err > max_intertwine_err && (max_intertwine_err = err)
        end
    end

    return Dict{String, Any}(
        "k" => k,
        "n_frames" => n_frames,
        "expected_nullity" => expected_nullity,
        "observed_nullities_unique" => unique(nullities),
        "max_cond_P" => max_cond,
        "min_abs_det_P" => min_abs_det,
        "max_intertwine_err" => max_intertwine_err,
        "pass" => (unique(nullities) == [expected_nullity] && max_cond < 1.0 + 1e-10 && max_intertwine_err < 1e-13),
    )
end

function verify_g5_details()
    S5 = canonical_sk_slices(5, Float64)
    G5, Vplus, K = build_complex_G5()
    I4 = Matrix{ComplexF64}(I, 4, 4)
    I8 = Matrix{Float64}(I, 8, 8)

    max_k_comm = maximum(norm(K * S5[a, :, :] - S5[a, :, :] * K) for a in 2:5)
    max_inv_err = maximum(norm(ComplexF64.(S5[a, :, :]) * Vplus - Vplus * G5[a, :, :]) for a in 1:5)
    max_sq_err = maximum(norm(G5[a, :, :]^2 + I4) for a in 2:5)
    max_anti_err = maximum(norm(G5[a, :, :] * G5[b, :, :] + G5[b, :, :] * G5[a, :, :])
                           for a in 2:5 for b in (a+1):5)
    id_err = norm(G5[1, :, :] - I4)

    return G5, Dict{String, Any}(
        "K_sq_plus_I_err" => norm(K * K + I8),
        "K_comm_err" => max_k_comm,
        "Vplus_orthonorm_err" => norm(Vplus' * Vplus - I4),
        "invariance_err" => max_inv_err,
        "G5_id_err" => id_err,
        "G5_sq_err" => max_sq_err,
        "G5_anti_err" => max_anti_err,
        "pass" => (max_inv_err < 1e-14 && max_sq_err < 1e-14 && max_anti_err < 1e-14 && id_err < 1e-14),
    )
end

function main()
    rng = MersenneTwister(20261206)
    results = Dict{String, Any}()

    println("=== 1. Clifford Relations Over 100 Random Orthonormal Frames (k = 6, 7) ===")
    c6 = check_clifford_frames(6, 100, rng)
    c7 = check_clifford_frames(7, 100, rng)
    results["clifford_k6"] = c6
    results["clifford_k7"] = c7
    @printf("  k=6: max_id=%.2e, max_sq=%.2e, max_anti=%.2e -> %s\n",
            c6["max_id_err"], c6["max_sq_err"], c6["max_anti_err"], c6["pass"] ? "PASS" : "FAIL")
    @printf("  k=7: max_id=%.2e, max_sq=%.2e, max_anti=%.2e -> %s\n",
            c7["max_id_err"], c7["max_sq_err"], c7["max_anti_err"], c7["pass"] ? "PASS" : "FAIL")
    @assert c6["pass"] && c7["pass"]

    println("\n=== 2. Module Isomorphism Intertwiners Over 20 Random Frames (k = 6, 7) ===")
    # Cl_{0,5} = M_4(C) => Cent = C (dim 2); Cl_{0,6} = M_8(R) => Cent = R (dim 1)
    i6 = check_intertwiners(6, 20, 2, rng)
    i7 = check_intertwiners(7, 20, 1, rng)
    results["intertwiner_k6"] = i6
    results["intertwiner_k7"] = i7
    @printf("  k=6: nullity=%s (exp 2), max_cond=%.6f, min|det|=%.6f, max_err=%.2e -> %s\n",
            string(i6["observed_nullities_unique"]), i6["max_cond_P"], i6["min_abs_det_P"],
            i6["max_intertwine_err"], i6["pass"] ? "PASS" : "FAIL")
    @printf("  k=7: nullity=%s (exp 1), max_cond=%.6f, min|det|=%.6f, max_err=%.2e -> %s\n",
            string(i7["observed_nullities_unique"]), i7["max_cond_P"], i7["min_abs_det_P"],
            i7["max_intertwine_err"], i7["pass"] ? "PASS" : "FAIL")
    @assert i6["pass"] && i7["pass"]

    println("\n=== 3. Complex Irreducible Half G_5 (5 x 4 x 4) Verification ===")
    G5, g5_info = verify_g5_details()
    results["G5_verify"] = g5_info
    @printf("  G5: inv_err=%.2e, sq_err=%.2e, anti_err=%.2e, id_err=%.2e -> %s\n",
            g5_info["invariance_err"], g5_info["G5_sq_err"], g5_info["G5_anti_err"],
            g5_info["G5_id_err"], g5_info["pass"] ? "PASS" : "FAIL")
    @assert g5_info["pass"]

    println("\n=== 4. All-Mode Koszul Flattening Border-Rank Lower Bounds ===")
    koszul = Dict{String, Any}()
    targets = [
        ("G_5", G5),
        ("S_2", canonical_sk_slices(2, Float64)),
        ("S_3", canonical_sk_slices(3, Float64)),
        ("S_4", canonical_sk_slices(4, Float64)),
        ("S_5", canonical_sk_slices(5, Float64)),
        ("S_6", canonical_sk_slices(6, Float64)),
        ("S_7", canonical_sk_slices(7, Float64)),
        ("T_O", canonical_sk_slices(8, Float64)),
    ]
    for (name, T_arr) in targets
        kb = all_mode_koszul_bounds(T_arr)
        koszul[name] = kb
        @printf("  %-4s (shape %-10s) | max Koszul border-rank LB = %2d  [%s]\n",
                name, string(size(T_arr)), kb["max_border_rank_lb"], kb["best_config"])
    end
    results["koszul_bounds"] = koszul

    out_dir = joinpath(@__DIR__, "results")
    mkpath(out_dir)
    out_path = joinpath(out_dir, "phase2_verify_and_koszul.json")
    open(out_path, "w") do io
        JSON3.pretty(io, results)
    end
    println("\nSaved Phase 2 results to: $out_path")
end

main()
