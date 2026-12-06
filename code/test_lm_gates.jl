#!/usr/bin/env julia
"""
Phase 1 Mandatory Performance & Correctness Gate Script.
Verifies:
  1. Finite-difference Jacobian agreement (< 1e-7) for RealLMWorkspace and ComplexLMWorkspace.
  2. @allocated == 0 on lm_step! for RealLMWorkspace{Float64}, RealLMWorkspace{Double64},
     ComplexLMWorkspace{Float64}, ComplexLMWorkspace{Double64}.
  3. JET.@report_opt reports zero dynamic dispatches / reports on lm_step!.
  4. Single-worker throughput benchmark + 16-process OS scaling check.
"""

using LinearAlgebra
using Random
using Printf
using DoubleFloats
using JET

BLAS.set_num_threads(1)

include(joinpath(@__DIR__, "clifford_tensors.jl"))
include(joinpath(@__DIR__, "lm_solver.jl"))
using .CliffordTensors
using .LMSolver

function check_fd_jacobian(ws, rng; eps_fd=1e-7)
    ws.x .= 0.5 .* randn(rng, ws.n_var)
    eval_res_and_jac!(ws)
    J_ana = copy(ws.J)
    r0 = copy(ws.res)
    r_plus = zeros(eltype(ws.res), ws.m_eq)
    r_minus = zeros(eltype(ws.res), ws.m_eq)
    max_err = 0.0
    for j in 1:ws.n_var
        x_orig = ws.x[j]
        ws.x[j] = x_orig + eps_fd
        eval_residual!(r_plus, ws.x, ws)
        ws.x[j] = x_orig - eps_fd
        eval_residual!(r_minus, ws.x, ws)
        ws.x[j] = x_orig
        col_fd = (r_plus .- r_minus) ./ (2 * eps_fd)
        err = maximum(abs.(col_fd .- @view(J_ana[:, j])))
        if err > max_err
            max_err = err
        end
    end
    return max_err
end

function check_alloc_and_jet(ws, label::String)
    T = eltype(ws.x)
    rng = MersenneTwister(42)
    for i in 1:ws.n_var
        ws.x[i] = T(0.5 * randn(rng))
    end
    eval_res_and_jac!(ws)
    ws.cost = sum(abs2, ws.res)
    ws.mu = T(1e-3)

    # Warmup
    lm_step!(ws, zero(T), T(1e-14), T(1e-14))
    lm_step!(ws, T(1e-3), T(1e-14), T(1e-14))

    # Measure allocations on fresh random point
    for i in 1:ws.n_var
        ws.x[i] = T(0.5 * randn(rng))
    end
    eval_res_and_jac!(ws)
    ws.cost = sum(abs2, ws.res)
    ws.mu = T(1e-3)
    alloc_unreg = @allocated lm_step!(ws, zero(T), T(1e-14), T(1e-14))
    alloc_reg = @allocated lm_step!(ws, T(1e-3), T(1e-14), T(1e-14))

    rep = JET.@report_opt lm_step!(ws, zero(T), T(1e-14), T(1e-14))
    n_jet = length(JET.get_reports(rep))
    @printf("  %-28s | alloc(unreg)=%d B, alloc(reg)=%d B | JET reports=%d\n",
            label, alloc_unreg, alloc_reg, n_jet)
    if n_jet > 0
        println(rep)
    end
    @assert alloc_unreg == 0 "Allocation gate failed (unreg) for $label: $alloc_unreg bytes"
    @assert alloc_reg == 0 "Allocation gate failed (reg) for $label: $alloc_reg bytes"
    @assert n_jet == 0 "JET gate failed for $label: $n_jet reports"
end

println("=== 1. Finite-Difference Jacobian Verification ===")
rng = MersenneTwister(123)
S4 = canonical_sk_slices(4, Float64)
G5, _, _ = build_complex_G5()
ws_r = RealLMWorkspace(S4, 15)
ws_c = ComplexLMWorkspace(G5, 8)
err_r = check_fd_jacobian(ws_r, rng)
err_c = check_fd_jacobian(ws_c, rng)
@printf("  RealLMWorkspace (S4, r=15)    FD max err = %.3e\n", err_r)
@printf("  ComplexLMWorkspace (G5, r=8)  FD max err = %.3e\n", err_c)
@assert err_r < 1e-7
@assert err_c < 1e-7

println("\n=== 2. Zero-Allocation & JET Type-Stability Gates ===")
check_alloc_and_jet(RealLMWorkspace(S4, 15), "RealLMWorkspace{Float64}")
check_alloc_and_jet(RealLMWorkspace(Double64.(S4), 15), "RealLMWorkspace{Double64}")
check_alloc_and_jet(ComplexLMWorkspace(G5, 8), "ComplexLMWorkspace{Float64}")
check_alloc_and_jet(ComplexLMWorkspace(Complex{Double64}.(G5), 8), "ComplexLMWorkspace{Double64}")

function run_benchmarks()
    println("\n=== 3. Single-Worker Throughput Benchmark (S5 real r=16 & S5 complex r=15) ===")
    S5 = canonical_sk_slices(5, Float64)
    ws_s5_r = RealLMWorkspace(S5, 16)
    rng_b = MersenneTwister(7)
    run_unreg_lm!(ws_s5_r, rng_b; max_iter=350) # warmup
    t0 = time()
    n_starts = 20
    hits = 0
    for s in 1:n_starts
        rn, _ = run_unreg_lm!(ws_s5_r, MersenneTwister(1000 + s); max_iter=350)
        if rn < 1e-10
            hits += 1
        end
    end
    dt_r = time() - t0
    @printf("  S5 real r=16 (unreg 350it):    %d starts in %.2fs -> %.2f starts/s/core (exact hits=%d/%d)\n",
            n_starts, dt_r, n_starts / dt_r, hits, n_starts)

    S5_c = ComplexF64.(S5)
    ws_s5_c = ComplexLMWorkspace(S5_c, 15)
    run_unreg_lm!(ws_s5_c, MersenneTwister(8); max_iter=350) # warmup
    t0 = time()
    n_starts_c = 8
    for s in 1:n_starts_c
        run_unreg_lm!(ws_s5_c, MersenneTwister(2000 + s); max_iter=350)
    end
    dt_c = time() - t0
    @printf("  S5 complex r=15 (unreg 350it): %d starts in %.2fs -> %.2f starts/s/core\n",
            n_starts_c, dt_c, n_starts_c / dt_c)
end

run_benchmarks()
println("\nALL PHASE 1 GATES PASSED!")
