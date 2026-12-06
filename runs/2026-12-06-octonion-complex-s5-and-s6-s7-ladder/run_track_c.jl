#!/usr/bin/env julia
"""
Phase 5 (Track C): Structural Check, Rigorous Arblib Krawczyk Certification,
and Projective Slice Geometry on Certified Real Decompositions:
  - S_4 (r=15) [from Run 001]
  - S_5 (r=16) [from Run 001]
  - S_6 (r=20) [newly discovered in Run 002 Track B]
  - S_7 (r=22) [newly discovered in Run 002 Track B]

For each decomposition:
  1. Computes exact dim(Aut_eff(S_k)), Jacobian rank, nullity, and compares against
     n_var = (k+16)r, m_eq = 64k, and gauge orbit dim (2r + dim(Aut_eff)).
  2. Performs rigorous machine-checked Krawczyk box certification in 256-bit Arblib
     ball arithmetic after fixing (n_var - m_eq) gauge/redundant coordinates via
     column-pivoted QR to exact zero-radius Arb midpoints.
  3. Analyzes projective geometry of w_1..w_r in RP^{k-1} (collinearities,
     orthogonality, coplanar triples, hyperplane incidences, rational angle alignment).
"""

using LinearAlgebra
using Printf
using JSON3
using DoubleFloats
using Arblib

BLAS.set_num_threads(1)

const REPO_ROOT = abspath(joinpath(@__DIR__, "..", ".."))
include(joinpath(REPO_ROOT, "code", "clifford_tensors.jl"))
include(joinpath(REPO_ROOT, "code", "lm_solver.jl"))
using .CliffordTensors
using .LMSolver

function pack_real(W::Matrix{Float64}, U::Matrix{Float64}, V::Matrix{Float64})
    return vcat(vec(W), vec(U), vec(V))
end

function load_run001_factor(path::String)
    d = JSON3.read(read(path, String))
    k = Int(d["k"])
    r = Int(d["r"])
    W = zeros(Float64, k, r)
    U = zeros(Float64, 8, r)
    V = zeros(Float64, 8, r)
    for s in 1:k, m in 1:r
        W[s, m] = Float64(d["W"][s][m])
    end
    for i in 1:8, m in 1:r
        U[i, m] = Float64(d["U"][i][m])
    end
    for j in 1:8, m in 1:r
        V[j, m] = Float64(d["V"][j][m])
    end
    return k, r, pack_real(W, U, V)
end

function compute_aut_dim(Sk::Array{Float64, 3})
    k, n, _ = size(Sk)
    n_vars = 2 * n * n + k * k
    I_n = Matrix{Float64}(I, n, n)
    M = zeros(Float64, k * n * n, n_vars)
    # Column-major vec: vec(X J_a) = (J_a^T (x) I) vec(X), vec(J_a Y) = (I (x) J_a) vec(Y)
    for a in 1:k
        Ja = Sk[a, :, :]
        rows = ((a - 1) * n * n + 1):(a * n * n)
        M[rows, 1:(n*n)] = kron(transpose(Ja), I_n)
        M[rows, (n*n + 1):(2*n*n)] = kron(I_n, Ja)
        for b in 1:k
            # C_{a, b} in column 2*n*n + (a-1)*k + b
            M[rows, 2 * n * n + (a - 1) * k + b] = vec(Sk[b, :, :])
        end
    end
    sv = svdvals(M)
    dim_raw = n_vars - count(x -> x > 1e-10, sv)
    return dim_raw - 2  # modulo 2D trivial global scaling (I, -I, 0) and (I, 0, -I)
end

"""
Evaluate residual G(x_arb) and full Jacobian J(x_arb) (only on free_cols) in Arblib ball arithmetic.
"""
function eval_arb_res_and_free_jac(Sk_int::Array{Int, 3}, k::Int, r::Int,
                                   x_arb::Vector{Arb}, free_cols::Vector{Int};
                                   prec::Int=256)
    m_eq = 64 * k
    n_free = length(free_cols)
    offU = k * r
    offV = (k + 8) * r

    # Map full variable index -> free column index (0 if fixed)
    col_map = zeros(Int, (k + 16) * r)
    for (idx, c) in enumerate(free_cols)
        col_map[c] = idx
    end

    res = ArbMatrix(m_eq, 1; prec=prec)
    J_free = ArbMatrix(m_eq, n_free; prec=prec)

    # Initialize res = -Sk
    idx = 0
    for s in 1:k, j in 1:8, i in 1:8
        idx += 1
        res[idx, 1] = Arb(-Sk_int[s, i, j]; prec=prec)
    end

    # Accumulate sum_m W[s,m] U[i,m] V[j,m] and fill J_free entries
    for m in 1:r
        w_base = (m - 1) * k
        u_base = offU + (m - 1) * 8
        v_base = offV + (m - 1) * 8
        for s in 1:k
            col_w = w_base + s
            fw = col_map[col_w]
            ws_m = x_arb[col_w]
            s_off = (s - 1) * 64
            for j in 1:8
                col_v = v_base + j
                fv = col_map[col_v]
                vj_m = x_arb[col_v]
                wv = ws_m * vj_m
                sj_off = s_off + (j - 1) * 8
                for i in 1:8
                    col_u = u_base + i
                    fu = col_map[col_u]
                    ui_m = x_arb[col_u]
                    row = sj_off + i
                    res[row, 1] = res[row, 1] + wv * ui_m
                    if fw != 0
                        J_free[row, fw] = ui_m * vj_m
                    end
                    if fu != 0
                        J_free[row, fu] = wv
                    end
                    if fv != 0
                        J_free[row, fv] = ws_m * ui_m
                    end
                end
            end
        end
    end
    return res, J_free
end

function krawczyk_certify_arblib(k::Int, r::Int, x_bf::Vector{BigFloat}, free_cols::Vector{Int};
                                 prec::Int=256, delta_exp::Int=-25)
    L_int = build_octonion_basis_matrices(Int)
    Sk_int = zeros(Int, k, 8, 8)
    for s in 1:k
        Sk_int[s, :, :] = L_int[s]
    end
    m_eq = 64 * k
    @assert length(free_cols) == m_eq

    # Exact zero-radius Arb midpoints for all variables (fixed coordinates stay exact!)
    x_mid = [Arblib.midpoint(Arb, Arb(string(v); prec=prec)) for v in x_bf]
    @assert all(Arblib.isexact, x_mid)

    # Evaluate residual G(y_0) and midpoint Jacobian J_free(y_0)
    G_mid, J_mid = eval_arb_res_and_free_jac(Sk_int, k, r, x_mid, free_cols; prec=prec)

    # Build exact approximate inverse Y (Float64 inverse converted to zero-radius ArbMatrix)
    J_mid_f64 = [Float64(J_mid[i, j]) for i in 1:m_eq, j in 1:m_eq]
    cond_Jfree = cond(J_mid_f64)
    Y_f64 = inv(J_mid_f64)
    Y_arb = ArbMatrix(m_eq, m_eq; prec=prec)
    for j in 1:m_eq, i in 1:m_eq
        Y_arb[i, j] = Arb(Y_f64[i, j]; prec=prec)
    end

    # Compute eps_norm = ||Y * G(y_0)||_inf (rigorous upper bound)
    YG = Y_arb * G_mid
    eps_norm = 0.0
    for i in 1:m_eq
        u = Float64(Arblib.abs_ubound(Arblib.Arf, YG[i, 1]))
        u > eps_norm && (eps_norm = u)
    end

    # Construct ball box y_box = y_0 + [-delta, delta] on free coordinates only
    delta = Arb("1e$(delta_exp)"; prec=prec)
    delta_f64 = 10.0^delta_exp
    x_box = copy(x_mid)
    for c in free_cols
        b = copy(x_mid[c])
        Arblib.add_error!(b, delta)
        x_box[c] = b
    end

    # Evaluate interval Jacobian J_free(y_box) over entire box
    _, J_box = eval_arb_res_and_free_jac(Sk_int, k, r, x_box, free_cols; prec=prec)

    # Compute M = I - Y * J_free(y_box) and rigorous infinity norm kappa = ||M||_inf
    YJ = Y_arb * J_box
    one_arb = Arb(1; prec=prec)
    kappa = 0.0
    for i in 1:m_eq
        row_sum = 0.0
        for j in 1:m_eq
            val = (i == j) ? (one_arb - YJ[i, j]) : (-YJ[i, j])
            row_sum += Float64(Arblib.abs_ubound(Arblib.Arf, val))
        end
        row_sum > kappa && (kappa = row_sum)
    end

    # Rigorous Krawczyk contraction check: eps_norm + kappa * delta < delta
    # Use upper bound safety margin in Float64 (1 + 1e-12)
    lhs = eps_norm + kappa * delta_f64
    contraction_ratio = lhs / delta_f64
    certified = (kappa < 1.0) && (lhs < delta_f64 * (1.0 - 1e-6))

    return Dict{String, Any}(
        "prec_bits" => prec,
        "delta" => delta_f64,
        "cond_J_free" => cond_Jfree,
        "eps_norm_YG_inf" => eps_norm,
        "kappa_I_minus_YJbox_inf" => kappa,
        "krawczyk_ratio_lhs_over_delta" => contraction_ratio,
        "rigorously_certified" => certified,
    )
end

function analyze_projective_slice_geometry(W::Matrix{Float64})
    k, r = size(W)
    Wn = zeros(Float64, k, r)
    for m in 1:r
        nrm = norm(@view W[:, m])
        Wn[:, m] = nrm > 1e-14 ? W[:, m] ./ nrm : W[:, m]
    end
    G = abs.(transpose(Wn) * Wn)

    n_collinear_pairs = 0
    n_orthog_pairs = 0
    max_offdiag_cos = 0.0
    min_offdiag_cos = 1.0
    for i in 1:r, j in (i+1):r
        c = G[i, j]
        c > max_offdiag_cos && (max_offdiag_cos = c)
        c < min_offdiag_cos && (min_offdiag_cos = c)
        c > 1.0 - 1e-6 && (n_collinear_pairs += 1)
        c < 1e-6 && (n_orthog_pairs += 1)
    end

    # Coplanar triples (rank <= 2 among any 3 slice vectors)
    n_coplanar_triples = 0
    min_triple_s3 = Inf
    if k >= 3
        for i in 1:r, j in (i+1):r, l in (j+1):r
            sv = svdvals(hcat(@view(Wn[:, i]), @view(Wn[:, j]), @view(Wn[:, l])))
            sv[3] < min_triple_s3 && (min_triple_s3 = sv[3])
            sv[3] < 1e-6 && (n_coplanar_triples += 1)
        end
    end

    # Check if any subset of k vectors is linearly dependent (hyperplane incidence >= k)
    # Sample/check via k-tuples for small r (C(15,4)=1365, C(16,5)=4368; cap for k>=6)
    min_ktuple_sk = Inf
    n_dep_ktuples = 0
    checked_ktuples = 0
    if k <= 5
        function comb_rec(start::Int, chosen::Vector{Int})
            if length(chosen) == k
                checked_ktuples += 1
                sv = svdvals(Wn[:, chosen])
                sv[k] < min_ktuple_sk && (min_ktuple_sk = sv[k])
                sv[k] < 1e-6 && (n_dep_ktuples += 1)
                return
            end
            for nxt in start:(r - (k - length(chosen)) + 1)
                push!(chosen, nxt)
                comb_rec(nxt + 1, chosen)
                pop!(chosen)
            end
        end
        comb_rec(1, Int[])
    end

    # Check rational alignment of pairwise squared cosines cos^2(theta_ij) against small denominators <= 16
    best_rat_hits = 0
    total_pairs = r * (r - 1) ÷ 2
    for i in 1:r, j in (i+1):r
        c2 = G[i, j]^2
        hit = false
        for denom in 1:16
            if abs(c2 * denom - round(c2 * denom)) < 1e-5
                hit = true
                break
            end
        end
        hit && (best_rat_hits += 1)
    end

    # Gram matrix spectrum (shows isotropy / frame uniformity)
    gram_eigs = sort(eigvals(Symmetric(Wn * transpose(Wn))); rev=true)

    return Dict{String, Any}(
        "k" => k,
        "r" => r,
        "max_offdiag_abs_cos" => max_offdiag_cos,
        "min_offdiag_abs_cos" => min_offdiag_cos,
        "n_collinear_pairs" => n_collinear_pairs,
        "n_orthog_pairs" => n_orthog_pairs,
        "n_coplanar_triples" => n_coplanar_triples,
        "min_triple_sigma3" => min_triple_s3,
        "checked_ktuples" => checked_ktuples,
        "n_dependent_ktuples" => n_dep_ktuples,
        "min_ktuple_sigmak" => isfinite(min_ktuple_sk) ? min_ktuple_sk : nothing,
        "frac_pairs_cos2_near_small_rational_d16" => best_rat_hits / total_pairs,
        "frame_operator_WWT_eigs" => gram_eigs,
    )
end

function analyze_solution(label::String, k::Int, r::Int, x_f64::Vector{Float64}, x_bf_opt::Union{Nothing, Vector{BigFloat}})
    println("\n--- Track C Analysis: $label (k=$k, r=$r) ---")
    Sk = canonical_sk_slices(k, Float64)
    ws = RealLMWorkspace(Sk, r)
    ws.x .= x_f64
    balance_factors!(ws.x, ws)
    eval_res_and_jac!(ws)

    m_eq = ws.m_eq
    n_var = ws.n_var
    dim_aut = compute_aut_dim(Sk)
    sv = svdvals(ws.J)
    jac_rank = count(x -> x > 1e-9, sv)
    jac_nullity = n_var - jac_rank
    min_nonzero_sv = sv[jac_rank]
    max_zero_sv = jac_rank < length(sv) ? sv[jac_rank + 1] : 0.0
    gauge_expected = 2 * r + dim_aut  # 2r per-term scaling + Aut_eff(S_k)

    @printf("  m_eq=%d, n_var=%d | rank(J)=%d, nullity=%d | dim(Aut_eff)=%d, 2r+Aut=%d, n_var-Aut=%d\n",
            m_eq, n_var, jac_rank, jac_nullity, dim_aut, gauge_expected, n_var - dim_aut)
    @printf("  sigma_%d(J)=%.3e, sigma_%d(J)=%.3e | full_row_rank=%s\n",
            jac_rank, min_nonzero_sv, min(jac_rank + 1, length(sv)), max_zero_sv,
            string(jac_rank == m_eq))

    # Polish to 100 digits in BigFloat if not already provided
    x_bf = if x_bf_opt !== nothing
        x_bf_opt
    else
        x_d64, res_d64, _ = polish_double64(Sk, ws.x, r; max_iter=80)
        xb, res_bf, _ = polish_bigfloat(Sk, x_d64, r; bits=384, steps=12)
        @printf("  BigFloat polish: D64=%.2e -> BF=%.2e\n", res_d64, res_bf)
        xb
    end

    # Rigorous Arblib Krawczyk certification (if full row rank)
    krawczyk_res = nothing
    if jac_rank == m_eq
        # Select m_eq well-conditioned free columns via column-pivoted QR on J
        F_qr = qr(ws.J, ColumnNorm())
        free_cols = sort(F_qr.p[1:m_eq])
        krawczyk_res = krawczyk_certify_arblib(k, r, x_bf, free_cols; prec=256, delta_exp=-25)
        @printf("  Arblib Krawczyk (256-bit, delta=1e-25, %d fixed coords): cond(J_free)=%.2e, ||YG||=%.2e, kappa=%.2e, ratio=%.2e -> %s\n",
                n_var - m_eq, krawczyk_res["cond_J_free"], krawczyk_res["eps_norm_YG_inf"],
                krawczyk_res["kappa_I_minus_YJbox_inf"], krawczyk_res["krawczyk_ratio_lhs_over_delta"],
                krawczyk_res["rigorously_certified"] ? "CERTIFIED!" : "FAILED")
    else
        println("  Skipping standard square Krawczyk: J is not full row rank (rank=$jac_rank < m_eq=$m_eq)")
    end

    W, _, _ = unpack_real(ws.x, k, 8, 8, r)
    geom = analyze_projective_slice_geometry(W)
    @printf("  RP^{%d} slice geometry: max|cos|=%.4f, collinear=%d, orthog=%d, coplanar_triples=%d (min_s3=%.3e), rat_d16=%.1f%%\n",
            k - 1, geom["max_offdiag_abs_cos"], geom["n_collinear_pairs"], geom["n_orthog_pairs"],
            geom["n_coplanar_triples"], geom["min_triple_sigma3"],
            100.0 * geom["frac_pairs_cos2_near_small_rational_d16"])

    return Dict{String, Any}(
        "label" => label,
        "k" => k,
        "r" => r,
        "m_eq" => m_eq,
        "n_var" => n_var,
        "dim_aut_eff" => dim_aut,
        "expected_gauge_2r_plus_aut" => gauge_expected,
        "n_var_minus_aut" => n_var - dim_aut,
        "jac_rank" => jac_rank,
        "jac_nullity" => jac_nullity,
        "full_row_rank" => (jac_rank == m_eq),
        "sigma_rank_J" => min_nonzero_sv,
        "sigma_rank_plus_1_J" => max_zero_sv,
        "krawczyk_arblib" => krawczyk_res,
        "projective_geometry" => geom,
    )
end

function main()
    run1_dir = joinpath(REPO_ROOT, "runs", "2026-12-06-octonion-clifford-lb-prototype", "results")
    run2_dir = joinpath(@__DIR__, "results")

    out = Dict{String, Any}()

    # 1. S4_r15 and S5_r16 from Run 001
    k4, r4, x4 = load_run001_factor(joinpath(run1_dir, "S4_r15_factors.json"))
    out["S_4_r15"] = analyze_solution("S_4_r15", k4, r4, x4, nothing)

    k5, r5, x5 = load_run001_factor(joinpath(run1_dir, "S5_r16_factors.json"))
    out["S_5_r16"] = analyze_solution("S_5_r16", k5, r5, x5, nothing)

    # 2. Newly discovered S6/S7 winners from Run 002 Track B
    tb_cert_path = joinpath(run2_dir, "track_b_certified_factors.json")
    if isfile(tb_cert_path)
        tb = JSON3.read(read(tb_cert_path, String))
        for (nm_sym, rec) in pairs(tb)
            nm = String(nm_sym)
            k = parse(Int, split(String(rec["tensor"]), "_")[2])
            r = Int(rec["r"])
            x_f64 = Float64.(rec["x_fp64"])
            x_bf = setprecision(BigFloat, 384) do
                [parse(BigFloat, String(s)) for s in rec["x_100digits"]]
            end
            out[nm] = analyze_solution(nm, k, r, x_f64, x_bf)
        end
    end

    out_path = joinpath(run2_dir, "track_c_krawczyk_and_geometry.json")
    open(out_path, "w") do io
        JSON3.pretty(io, out)
    end
    println("\nSaved Track C results to: $out_path")
end

main()
