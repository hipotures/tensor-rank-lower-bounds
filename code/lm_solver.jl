"""
Zero-allocation, type-stable Levenberg-Marquardt tensor rank solver over R and C.

Follows JULIA_PERFORMANCE_RULES.md:
  - Concretely typed workspaces RealLMWorkspace{T} and ComplexLMWorkspace{T}.
  - Hard zero-allocation gate (@allocated == 0) and JET type-stability gate on lm_step!.
  - Supports Float64 (BLAS/LAPACK fast path), Double64 (generic zero-alloc path),
    and BigFloat high-precision polishing.
"""
module LMSolver

using LinearAlgebra
using Random
using DoubleFloats

export RealLMWorkspace, ComplexLMWorkspace,
       eval_residual!, eval_res_and_jac!, lm_step!, lm_solve!,
       balance_factors!, balanced_metrics, unpack_real, unpack_complex,
       run_homotopy_lm!, run_unreg_lm!, polish_double64, polish_bigfloat

# ==============================================================================
# Workspaces (concretely typed, all buffers pre-allocated)
# ==============================================================================

mutable struct RealLMWorkspace{T<:AbstractFloat}
    k::Int
    n1::Int
    n2::Int
    r::Int
    m_eq::Int
    n_var::Int
    T_flat::Vector{T}
    x::Vector{T}
    x_trial::Vector{T}
    res::Vector{T}
    res_trial::Vector{T}
    J::Matrix{T}
    JTJ::Matrix{T}
    A::Matrix{T}
    g::Vector{T}
    dx_mat::Matrix{T}
    mu::T
    cost::T
end

function RealLMWorkspace(T_arr::Array{T, 3}, r::Int) where {T<:AbstractFloat}
    k, n1, n2 = size(T_arr)
    m_eq = k * n1 * n2
    n_var = (k + n1 + n2) * r
    T_flat = Vector{T}(undef, m_eq)
    idx = 0
    @inbounds for s in 1:k, j in 1:n2, i in 1:n1
        idx += 1
        T_flat[idx] = T_arr[s, i, j]
    end
    return RealLMWorkspace{T}(
        k, n1, n2, r, m_eq, n_var,
        T_flat,
        zeros(T, n_var),
        zeros(T, n_var),
        zeros(T, m_eq),
        zeros(T, m_eq),
        zeros(T, m_eq, n_var),
        zeros(T, n_var, n_var),
        zeros(T, n_var, n_var),
        zeros(T, n_var),
        zeros(T, n_var, 1),
        T(1e-3),
        zero(T),
    )
end

mutable struct ComplexLMWorkspace{T<:AbstractFloat}
    k::Int
    n1::Int
    n2::Int
    r::Int
    m_half::Int
    m_eq::Int
    n_var::Int
    T_flat::Vector{T}   # [Re(T); Im(T)]
    x::Vector{T}        # [Wr; Wi; Ur; Ui; Vr; Vi]
    x_trial::Vector{T}
    res::Vector{T}
    res_trial::Vector{T}
    J::Matrix{T}
    JTJ::Matrix{T}
    A::Matrix{T}
    g::Vector{T}
    dx_mat::Matrix{T}
    mu::T
    cost::T
end

function ComplexLMWorkspace(T_arr::Array{Complex{T}, 3}, r::Int) where {T<:AbstractFloat}
    k, n1, n2 = size(T_arr)
    m_half = k * n1 * n2
    m_eq = 2 * m_half
    n_var = 2 * (k + n1 + n2) * r
    T_flat = Vector{T}(undef, m_eq)
    idx = 0
    @inbounds for s in 1:k, j in 1:n2, i in 1:n1
        idx += 1
        val = T_arr[s, i, j]
        T_flat[idx] = real(val)
        T_flat[m_half + idx] = imag(val)
    end
    return ComplexLMWorkspace{T}(
        k, n1, n2, r, m_half, m_eq, n_var,
        T_flat,
        zeros(T, n_var),
        zeros(T, n_var),
        zeros(T, m_eq),
        zeros(T, m_eq),
        zeros(T, m_eq, n_var),
        zeros(T, n_var, n_var),
        zeros(T, n_var, n_var),
        zeros(T, n_var),
        zeros(T, n_var, 1),
        T(1e-3),
        zero(T),
    )
end

# ==============================================================================
# Residual & Analytic Jacobian: Real
# ==============================================================================

function eval_residual!(res::Vector{T}, x::Vector{T}, ws::RealLMWorkspace{T}) where {T<:AbstractFloat}
    k = ws.k
    n1 = ws.n1
    n2 = ws.n2
    r = ws.r
    offU = k * r
    offV = (k + n1) * r
    T_flat = ws.T_flat

    @inbounds begin
        for idx in 1:ws.m_eq
            res[idx] = -T_flat[idx]
        end
        for m in 1:r
            w_base = (m - 1) * k
            u_base = offU + (m - 1) * n1
            v_base = offV + (m - 1) * n2
            for s in 1:k
                ws_m = x[w_base + s]
                s_off = (s - 1) * (n1 * n2)
                for j in 1:n2
                    wv = ws_m * x[v_base + j]
                    sj_off = s_off + (j - 1) * n1
                    for i in 1:n1
                        res[sj_off + i] += wv * x[u_base + i]
                    end
                end
            end
        end
    end
    return nothing
end

function eval_res_and_jac!(ws::RealLMWorkspace{T}) where {T<:AbstractFloat}
    k = ws.k
    n1 = ws.n1
    n2 = ws.n2
    r = ws.r
    offU = k * r
    offV = (k + n1) * r
    x = ws.x
    res = ws.res
    J = ws.J
    T_flat = ws.T_flat

    @inbounds begin
        for idx in 1:ws.m_eq
            res[idx] = -T_flat[idx]
        end
        fill!(J, zero(T))

        for m in 1:r
            w_base = (m - 1) * k
            u_base = offU + (m - 1) * n1
            v_base = offV + (m - 1) * n2
            for s in 1:k
                col_w = w_base + s
                ws_m = x[col_w]
                s_off = (s - 1) * (n1 * n2)
                for j in 1:n2
                    col_v = v_base + j
                    vj_m = x[col_v]
                    wv = ws_m * vj_m
                    sj_off = s_off + (j - 1) * n1
                    for i in 1:n1
                        col_u = u_base + i
                        ui_m = x[col_u]
                        row = sj_off + i
                        res[row] += wv * ui_m
                        J[row, col_w] = ui_m * vj_m
                        J[row, col_u] = wv
                        J[row, col_v] = ws_m * ui_m
                    end
                end
            end
        end
    end
    return nothing
end

# ==============================================================================
# Residual & Analytic Jacobian: Complex (real/imag split)
# ==============================================================================

function eval_residual!(res::Vector{T}, x::Vector{T}, ws::ComplexLMWorkspace{T}) where {T<:AbstractFloat}
    k = ws.k
    n1 = ws.n1
    n2 = ws.n2
    r = ws.r
    m_half = ws.m_half
    T_flat = ws.T_flat

    offWr = 0
    offWi = k * r
    offUr = 2 * k * r
    offUi = (2 * k + n1) * r
    offVr = 2 * (k + n1) * r
    offVi = (2 * k + 2 * n1 + n2) * r

    @inbounds begin
        for idx in 1:ws.m_eq
            res[idx] = -T_flat[idx]
        end
        for m in 1:r
            wr_base = offWr + (m - 1) * k
            wi_base = offWi + (m - 1) * k
            ur_base = offUr + (m - 1) * n1
            ui_base = offUi + (m - 1) * n1
            vr_base = offVr + (m - 1) * n2
            vi_base = offVi + (m - 1) * n2
            for s in 1:k
                wr = x[wr_base + s]
                wi = x[wi_base + s]
                s_off = (s - 1) * (n1 * n2)
                for j in 1:n2
                    vr = x[vr_base + j]
                    vi = x[vi_base + j]
                    wvr = wr * vr - wi * vi
                    wvi = wr * vi + wi * vr
                    sj_off = s_off + (j - 1) * n1
                    for i in 1:n1
                        ur = x[ur_base + i]
                        ui = x[ui_base + i]
                        row = sj_off + i
                        res[row] += wvr * ur - wvi * ui
                        res[m_half + row] += wvr * ui + wvi * ur
                    end
                end
            end
        end
    end
    return nothing
end

function eval_res_and_jac!(ws::ComplexLMWorkspace{T}) where {T<:AbstractFloat}
    k = ws.k
    n1 = ws.n1
    n2 = ws.n2
    r = ws.r
    m_half = ws.m_half
    x = ws.x
    res = ws.res
    J = ws.J
    T_flat = ws.T_flat

    offWr = 0
    offWi = k * r
    offUr = 2 * k * r
    offUi = (2 * k + n1) * r
    offVr = 2 * (k + n1) * r
    offVi = (2 * k + 2 * n1 + n2) * r

    @inbounds begin
        for idx in 1:ws.m_eq
            res[idx] = -T_flat[idx]
        end
        fill!(J, zero(T))

        for m in 1:r
            wr_base = offWr + (m - 1) * k
            wi_base = offWi + (m - 1) * k
            ur_base = offUr + (m - 1) * n1
            ui_base = offUi + (m - 1) * n1
            vr_base = offVr + (m - 1) * n2
            vi_base = offVi + (m - 1) * n2
            for s in 1:k
                col_wr = wr_base + s
                col_wi = wi_base + s
                wr = x[col_wr]
                wi = x[col_wi]
                s_off = (s - 1) * (n1 * n2)
                for j in 1:n2
                    col_vr = vr_base + j
                    col_vi = vi_base + j
                    vr = x[col_vr]
                    vi = x[col_vi]
                    wvr = wr * vr - wi * vi
                    wvi = wr * vi + wi * vr
                    sj_off = s_off + (j - 1) * n1
                    for i in 1:n1
                        col_ur = ur_base + i
                        col_ui = ui_base + i
                        ur = x[col_ur]
                        ui = x[col_ui]

                        row_r = sj_off + i
                        row_i = m_half + row_r

                        # T_hat += (w*v)*u
                        res[row_r] += wvr * ur - wvi * ui
                        res[row_i] += wvr * ui + wvi * ur

                        # d/dw = u*v
                        uvr = ur * vr - ui * vi
                        uvi = ur * vi + ui * vr
                        J[row_r, col_wr] = uvr
                        J[row_i, col_wr] = uvi
                        J[row_r, col_wi] = -uvi
                        J[row_i, col_wi] = uvr

                        # d/du = w*v
                        J[row_r, col_ur] = wvr
                        J[row_i, col_ur] = wvi
                        J[row_r, col_ui] = -wvi
                        J[row_i, col_ui] = wvr

                        # d/dv = w*u
                        wur = wr * ur - wi * ui
                        wui = wr * ui + wi * ur
                        J[row_r, col_vr] = wur
                        J[row_i, col_vr] = wui
                        J[row_r, col_vi] = -wui
                        J[row_i, col_vi] = wur
                    end
                end
            end
        end
    end
    return nothing
end

# ==============================================================================
# Zero-allocation Normal Equations & Lower-Triangular Cholesky Solve
# ==============================================================================

const AnyWorkspace{T} = Union{RealLMWorkspace{T}, ComplexLMWorkspace{T}}

@inline function compute_normal_eq!(ws::AnyWorkspace{Float64})
    BLAS.syrk!('L', 'T', 1.0, ws.J, 0.0, ws.JTJ)
    BLAS.gemv!('T', 1.0, ws.J, ws.res, 0.0, ws.g)
    return nothing
end

@inline function compute_normal_eq!(ws::AnyWorkspace{T}) where {T<:AbstractFloat}
    J = ws.J
    JTJ = ws.JTJ
    g = ws.g
    res = ws.res
    m_eq = ws.m_eq
    n_var = ws.n_var
    @inbounds for col in 1:n_var
        s_g = zero(T)
        for row in 1:m_eq
            s_g += J[row, col] * res[row]
        end
        g[col] = s_g
        for row_j in col:n_var
            acc = zero(T)
            for row in 1:m_eq
                acc += J[row, row_j] * J[row, col]
            end
            JTJ[row_j, col] = acc
        end
    end
    return nothing
end

@inline function cholesky_lower_solve!(A::Matrix{Float64}, b::Matrix{Float64})::Bool
    _, info = LAPACK.potrf!('L', A)
    if info != 0
        return false
    end
    LAPACK.potrs!('L', A, b)
    return true
end

function cholesky_lower_solve!(A::Matrix{T}, b::Matrix{T})::Bool where {T<:AbstractFloat}
    n = size(A, 1)
    @inbounds for j in 1:n
        s = A[j, j]
        for k in 1:(j - 1)
            ljk = A[j, k]
            s -= ljk * ljk
        end
        if s <= zero(T) || !isfinite(s)
            return false
        end
        ljj = sqrt(s)
        A[j, j] = ljj
        inv_ljj = one(T) / ljj
        for i in (j + 1):n
            si = A[i, j]
            for k in 1:(j - 1)
                si -= A[i, k] * A[j, k]
            end
            A[i, j] = si * inv_ljj
        end
    end
    # Forward substitution L y = b
    @inbounds for i in 1:n
        s = b[i, 1]
        for k in 1:(i - 1)
            s -= A[i, k] * b[k, 1]
        end
        b[i, 1] = s / A[i, i]
    end
    # Back substitution L^T x = y
    @inbounds for i in n:-1:1
        s = b[i, 1]
        for k in (i + 1):n
            s -= A[k, i] * b[k, 1]
        end
        b[i, 1] = s / A[i, i]
    end
    return true
end

@inline function dot_sq(v::Vector{T})::T where {T<:AbstractFloat}
    s = zero(T)
    @inbounds @simd for i in eachindex(v)
        s += v[i] * v[i]
    end
    return s
end

# ==============================================================================
# Core Zero-Allocation LM Step
# Returns status::Int:
#   0 = accepted step (continue)
#   1 = converged (residual/gradient/step small)
#   2 = stalled (no damping step decreased cost)
# ==============================================================================

function lm_step!(ws::AnyWorkspace{T}, lam::T, tol_res::T, tol_step::T)::Int where {T<:AbstractFloat}
    n = ws.n_var
    x = ws.x
    x_trial = ws.x_trial
    res = ws.res
    res_trial = ws.res_trial
    JTJ = ws.JTJ
    A = ws.A
    g = ws.g
    dx_mat = ws.dx_mat

    res_sq = dot_sq(res)
    if lam == zero(T) && res_sq < tol_res * tol_res
        return 1
    end

    compute_normal_eq!(ws)

    # Regularized gradient norm check
    g_sq = zero(T)
    @inbounds for i in 1:n
        gi = g[i] + lam * x[i]
        g_sq += gi * gi
    end
    tol_g = tol_res * T(10.0)
    if g_sq < tol_g * tol_g && (lam > zero(T) || res_sq < (tol_res * T(100.0))^2)
        return 1
    end

    mu = ws.mu
    cost = ws.cost
    mu_max = T(1e12)
    mu_min = T(1e-14)

    for _ in 1:12
        # Copy lower triangle of JTJ into A and add (lam + mu) on diagonal
        diag_shift = lam + mu
        @inbounds for col in 1:n
            for row in col:n
                A[row, col] = JTJ[row, col]
            end
            A[col, col] += diag_shift
            dx_mat[col, 1] = -(g[col] + lam * x[col])
        end

        ok = cholesky_lower_solve!(A, dx_mat)
        if !ok
            mu = min(mu * T(10.0), mu_max)
            continue
        end

        dx_sq = zero(T)
        x_sq = zero(T)
        @inbounds for i in 1:n
            xi = x[i]
            dxi = dx_mat[i, 1]
            x_trial[i] = xi + dxi
            dx_sq += dxi * dxi
            x_sq += xi * xi
        end

        eval_residual!(res_trial, x_trial, ws)
        res_new_sq = dot_sq(res_trial)
        x_new_sq = dot_sq(x_trial)
        cost_new = res_new_sq + lam * x_new_sq

        if cost_new < cost
            @inbounds for i in 1:n
                x[i] = x_trial[i]
            end
            ws.cost = cost_new
            ws.mu = max(mu * T(0.3), mu_min)
            eval_res_and_jac!(ws)
            if sqrt(dx_sq) < tol_step * (one(T) + sqrt(x_sq))
                return 1
            end
            return 0
        else
            mu = min(mu * T(5.0), mu_max)
        end
    end

    ws.mu = mu
    return 2
end

function lm_solve!(ws::AnyWorkspace{T};
                   lam::T=zero(T),
                   max_iter::Int=350,
                   tol_res::T=T(1e-14),
                   tol_step::T=T(1e-14)) where {T<:AbstractFloat}
    ws.mu = T(1e-3)
    eval_res_and_jac!(ws)
    ws.cost = dot_sq(ws.res) + lam * dot_sq(ws.x)
    iters = 0
    for it in 1:max_iter
        iters = it
        status = lm_step!(ws, lam, tol_res, tol_step)
        if status != 0
            return iters
        end
    end
    return iters
end

# ==============================================================================
# Gauge Balancing & Factor Unpacking
# ==============================================================================

function balance_factors!(x::Vector{T}, ws::RealLMWorkspace{T}) where {T<:AbstractFloat}
    k = ws.k
    n1 = ws.n1
    n2 = ws.n2
    r = ws.r
    offU = k * r
    offV = (k + n1) * r
    eps_v = T(1e-30)

    @inbounds for m in 1:r
        w_base = (m - 1) * k
        u_base = offU + (m - 1) * n1
        v_base = offV + (m - 1) * n2

        nw2 = zero(T)
        for s in 1:k
            v = x[w_base + s]
            nw2 += v * v
        end
        nu2 = zero(T)
        for i in 1:n1
            v = x[u_base + i]
            nu2 += v * v
        end
        nv2 = zero(T)
        for j in 1:n2
            v = x[v_base + j]
            nv2 += v * v
        end

        nw = sqrt(nw2)
        nu = sqrt(nu2)
        nv = sqrt(nv2)
        g = cbrt(nw * nu * nv)
        if g > eps_v
            sw = g / max(nw, eps_v)
            su = g / max(nu, eps_v)
            sv = g / max(nv, eps_v)
            for s in 1:k
                x[w_base + s] *= sw
            end
            for i in 1:n1
                x[u_base + i] *= su
            end
            for j in 1:n2
                x[v_base + j] *= sv
            end
        end
    end
    return nothing
end

function balance_factors!(x::Vector{T}, ws::ComplexLMWorkspace{T}) where {T<:AbstractFloat}
    k = ws.k
    n1 = ws.n1
    n2 = ws.n2
    r = ws.r
    offWr = 0
    offWi = k * r
    offUr = 2 * k * r
    offUi = (2 * k + n1) * r
    offVr = 2 * (k + n1) * r
    offVi = (2 * k + 2 * n1 + n2) * r
    eps_v = T(1e-30)

    @inbounds for m in 1:r
        wr_b = offWr + (m - 1) * k
        wi_b = offWi + (m - 1) * k
        ur_b = offUr + (m - 1) * n1
        ui_b = offUi + (m - 1) * n1
        vr_b = offVr + (m - 1) * n2
        vi_b = offVi + (m - 1) * n2

        nw2 = zero(T)
        for s in 1:k
            nw2 += x[wr_b + s]^2 + x[wi_b + s]^2
        end
        nu2 = zero(T)
        for i in 1:n1
            nu2 += x[ur_b + i]^2 + x[ui_b + i]^2
        end
        nv2 = zero(T)
        for j in 1:n2
            nv2 += x[vr_b + j]^2 + x[vi_b + j]^2
        end

        nw = sqrt(nw2)
        nu = sqrt(nu2)
        nv = sqrt(nv2)
        g = cbrt(nw * nu * nv)
        if g > eps_v
            sw = g / max(nw, eps_v)
            su = g / max(nu, eps_v)
            sv = g / max(nv, eps_v)
            for s in 1:k
                x[wr_b + s] *= sw
                x[wi_b + s] *= sw
            end
            for i in 1:n1
                x[ur_b + i] *= su
                x[ui_b + i] *= su
            end
            for j in 1:n2
                x[vr_b + j] *= sv
                x[vi_b + j] *= sv
            end
        end
    end
    return nothing
end

function balanced_metrics(x::Vector{T}, ws::RealLMWorkspace{T}) where {T<:AbstractFloat}
    xb = copy(x)
    balance_factors!(xb, ws)
    k, n1, n2, r = ws.k, ws.n1, ws.n2, ws.r
    offU = k * r
    offV = (k + n1) * r
    W = reshape(@view(xb[1:offU]), k, r)
    U = reshape(@view(xb[offU+1:offV]), n1, r)
    V = reshape(@view(xb[offV+1:end]), n2, r)
    bal_max_norm = max(norm(W), norm(U), norm(V))
    bal_max_col = zero(T)
    for m in 1:r
        c = max(norm(@view W[:, m]), norm(@view U[:, m]), norm(@view V[:, m]))
        if c > bal_max_col
            bal_max_col = c
        end
    end
    return xb, bal_max_norm, bal_max_col
end

function balanced_metrics(x::Vector{T}, ws::ComplexLMWorkspace{T}) where {T<:AbstractFloat}
    xb = copy(x)
    balance_factors!(xb, ws)
    W, U, V = unpack_complex(xb, ws.k, ws.n1, ws.n2, ws.r)
    bal_max_norm = max(norm(W), norm(U), norm(V))
    bal_max_col = zero(T)
    for m in 1:ws.r
        c = max(norm(@view W[:, m]), norm(@view U[:, m]), norm(@view V[:, m]))
        if c > bal_max_col
            bal_max_col = c
        end
    end
    return xb, bal_max_norm, bal_max_col
end

function unpack_real(x::AbstractVector{T}, k::Int, n1::Int, n2::Int, r::Int) where {T}
    offU = k * r
    offV = (k + n1) * r
    W = reshape(collect(x[1:offU]), k, r)
    U = reshape(collect(x[offU+1:offV]), n1, r)
    V = reshape(collect(x[offV+1:end]), n2, r)
    return W, U, V
end

function unpack_complex(x::AbstractVector{T}, k::Int, n1::Int, n2::Int, r::Int) where {T}
    offWi = k * r
    offUr = 2 * k * r
    offUi = (2 * k + n1) * r
    offVr = 2 * (k + n1) * r
    offVi = (2 * k + 2 * n1 + n2) * r
    W = Complex.(reshape(collect(x[1:offWi]), k, r), reshape(collect(x[offWi+1:offUr]), k, r))
    U = Complex.(reshape(collect(x[offUr+1:offUi]), n1, r), reshape(collect(x[offUi+1:offVr]), n1, r))
    V = Complex.(reshape(collect(x[offVr+1:offVi]), n2, r), reshape(collect(x[offVi+1:end]), n2, r))
    return W, U, V
end

# ==============================================================================
# Standard Unregularized & Homotopy Runners (matching Run 001 schedule)
# ==============================================================================

const HOMOTOPY_SCHEDULE = (
    (1e-2, 60),
    (1e-3, 60),
    (1e-4, 60),
    (1e-5, 60),
    (1e-6, 60),
    (0.0, 250),
)

function run_unreg_lm!(ws::AnyWorkspace{T}, rng::AbstractRNG;
                       max_iter::Int=350, init_std::Float64=0.5) where {T<:AbstractFloat}
    @inbounds for i in 1:ws.n_var
        ws.x[i] = T(init_std * randn(rng))
    end
    iters = lm_solve!(ws; lam=zero(T), max_iter=max_iter, tol_res=T(1e-14), tol_step=T(1e-14))
    res_norm = sqrt(dot_sq(ws.res))
    return res_norm, iters
end

function run_homotopy_lm!(ws::AnyWorkspace{T}, rng::AbstractRNG;
                          init_std::Float64=0.5) where {T<:AbstractFloat}
    @inbounds for i in 1:ws.n_var
        ws.x[i] = T(init_std * randn(rng))
    end
    total_iters = 0
    for (lam_f, mi) in HOMOTOPY_SCHEDULE
        total_iters += lm_solve!(ws; lam=T(lam_f), max_iter=mi, tol_res=T(1e-14), tol_step=T(1e-14))
        balance_factors!(ws.x, ws)
    end
    eval_residual!(ws.res, ws.x, ws)
    res_norm = sqrt(dot_sq(ws.res))
    return res_norm, total_iters
end

# ==============================================================================
# Tier 2 (Double64) & Tier 3 (BigFloat 100-digit) Polishing
# ==============================================================================

function polish_double64(T_arr::Array{Float64, 3}, x_init::Vector{Float64}, r::Int;
                         max_iter::Int=80)
    T_d = Double64.(T_arr)
    ws = RealLMWorkspace(T_d, r)
    ws.x .= Double64.(x_init)
    balance_factors!(ws.x, ws)
    iters = lm_solve!(ws; lam=Double64(0.0), max_iter=max_iter,
                      tol_res=Double64(1e-30), tol_step=Double64(1e-30))
    eval_residual!(ws.res, ws.x, ws)
    return copy(ws.x), Float64(sqrt(dot_sq(ws.res))), iters
end

function polish_double64(T_arr::Array{ComplexF64, 3}, x_init::Vector{Float64}, r::Int;
                         max_iter::Int=80)
    T_d = Complex{Double64}.(T_arr)
    ws = ComplexLMWorkspace(T_d, r)
    ws.x .= Double64.(x_init)
    balance_factors!(ws.x, ws)
    iters = lm_solve!(ws; lam=Double64(0.0), max_iter=max_iter,
                      tol_res=Double64(1e-30), tol_step=Double64(1e-30))
    eval_residual!(ws.res, ws.x, ws)
    return copy(ws.x), Float64(sqrt(dot_sq(ws.res))), iters
end

function polish_bigfloat(T_arr::Array{Float64, 3}, x_init::AbstractVector, r::Int;
                         bits::Int=384, steps::Int=10)
    return setprecision(BigFloat, bits) do
        T_bf = BigFloat.(T_arr)
        ws = RealLMWorkspace(T_bf, r)
        ws.x .= BigFloat.(x_init)
        balance_factors!(ws.x, ws)
        eval_res_and_jac!(ws)
        res_norm = sqrt(dot_sq(ws.res))
        for _ in 1:steps
            if res_norm < BigFloat("1e-105")
                break
            end
            # Damped normal equations with tiny adaptive damping (minimum-norm GN limit)
            compute_normal_eq!(ws)
            n = ws.n_var
            mu = max(res_norm * res_norm * BigFloat("1e-6"), BigFloat("1e-220"))
            accepted = false
            for _ in 1:15
                @inbounds for col in 1:n
                    for row in col:n
                        ws.A[row, col] = ws.JTJ[row, col]
                    end
                    ws.A[col, col] += mu
                    ws.dx_mat[col, 1] = -ws.g[col]
                end
                if cholesky_lower_solve!(ws.A, ws.dx_mat)
                    ws.x_trial .= ws.x .+ @view(ws.dx_mat[:, 1])
                    eval_residual!(ws.res_trial, ws.x_trial, ws)
                    rn_new = sqrt(dot_sq(ws.res_trial))
                    if rn_new < res_norm
                        ws.x .= ws.x_trial
                        res_norm = rn_new
                        eval_res_and_jac!(ws)
                        accepted = true
                        break
                    end
                end
                mu *= BigFloat(100)
            end
            !accepted && break
        end
        return copy(ws.x), Float64(res_norm), Float64(norm(ws.x))
    end
end

function polish_bigfloat(T_arr::Array{Complex{BigFloat}, 3}, x_init::AbstractVector, r::Int;
                         bits::Int=384, steps::Int=10)
    return setprecision(BigFloat, bits) do
        ws = ComplexLMWorkspace(T_arr, r)
        ws.x .= BigFloat.(x_init)
        balance_factors!(ws.x, ws)
        eval_res_and_jac!(ws)
        res_norm = sqrt(dot_sq(ws.res))
        for _ in 1:steps
            if res_norm < BigFloat("1e-105")
                break
            end
            compute_normal_eq!(ws)
            n = ws.n_var
            mu = max(res_norm * res_norm * BigFloat("1e-6"), BigFloat("1e-220"))
            accepted = false
            for _ in 1:15
                @inbounds for col in 1:n
                    for row in col:n
                        ws.A[row, col] = ws.JTJ[row, col]
                    end
                    ws.A[col, col] += mu
                    ws.dx_mat[col, 1] = -ws.g[col]
                end
                if cholesky_lower_solve!(ws.A, ws.dx_mat)
                    ws.x_trial .= ws.x .+ @view(ws.dx_mat[:, 1])
                    eval_residual!(ws.res_trial, ws.x_trial, ws)
                    rn_new = sqrt(dot_sq(ws.res_trial))
                    if rn_new < res_norm
                        ws.x .= ws.x_trial
                        res_norm = rn_new
                        eval_res_and_jac!(ws)
                        accepted = true
                        break
                    end
                end
                mu *= BigFloat(100)
            end
            !accepted && break
        end
        return copy(ws.x), Float64(res_norm), Float64(norm(ws.x))
    end
end

end # module LMSolver
