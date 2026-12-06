"""
Clifford tensor generators, octonion multiplication, complex irreducible half G_5,
and multi-mode Koszul flattening lower bounds.

Conventions match Run 001 (runs/2026-12-06-octonion-clifford-lb-prototype/):
  - Cayley-Dickson octonion multiplication: (a, b)(c, d) = (ac - d* b, d a + b c*).
  - Left multiplication matrices L_{e_0}..L_{e_7} satisfy L_x * y = x * y.
  - Canonical slice tensor S_k has shape (k, 8, 8) with S_k[s, i, j] = (L_{e_{s-1}})_{i, j}
    for s = 1..k (1-indexed in Julia).
"""
module CliffordTensors

using LinearAlgebra

export quat_mul, quat_conj, oct_mul, oct_conj,
       oct_left_matrix, build_octonion_basis_matrices,
       canonical_sk_slices, build_complex_G5, build_complex_G6,
       koszul_flattening_bounds, all_mode_koszul_bounds,
       random_orthonormal_frame, frame_clifford_slices

function quat_mul(a::AbstractVector{T}, b::AbstractVector{T}) where {T}
    a0, a1, a2, a3 = a[1], a[2], a[3], a[4]
    b0, b1, b2, b3 = b[1], b[2], b[3], b[4]
    return T[
        a0*b0 - a1*b1 - a2*b2 - a3*b3,
        a0*b1 + a1*b0 + a2*b3 - a3*b2,
        a0*b2 - a1*b3 + a2*b0 + a3*b1,
        a0*b3 + a1*b2 - a2*b1 + a3*b0,
    ]
end

function quat_conj(a::AbstractVector{T}) where {T}
    return T[a[1], -a[2], -a[3], -a[4]]
end

function oct_mul(x::AbstractVector{T}, y::AbstractVector{T}) where {T}
    a = @view x[1:4]
    b = @view x[5:8]
    c = @view y[1:4]
    d = @view y[5:8]
    r0 = quat_mul(a, c) .- quat_mul(quat_conj(d), b)
    r1 = quat_mul(d, a) .+ quat_mul(b, quat_conj(c))
    out = Vector{T}(undef, 8)
    @inbounds for i in 1:4
        out[i] = r0[i]
        out[i + 4] = r1[i]
    end
    return out
end

function oct_conj(x::AbstractVector{T}) where {T}
    out = Vector{T}(undef, 8)
    out[1] = x[1]
    @inbounds for i in 2:8
        out[i] = -x[i]
    end
    return out
end

function oct_left_matrix(x::AbstractVector{T}) where {T}
    M = zeros(T, 8, 8)
    ej = zeros(T, 8)
    for j in 1:8
        fill!(ej, zero(T))
        ej[j] = one(T)
        M[:, j] = oct_mul(x, ej)
    end
    return M
end

function build_octonion_basis_matrices(::Type{T}=Float64) where {T}
    mats = Vector{Matrix{T}}(undef, 8)
    ei = zeros(T, 8)
    for i in 1:8
        fill!(ei, zero(T))
        ei[i] = one(T)
        mats[i] = oct_left_matrix(ei)
    end
    return mats
end

"""
    canonical_sk_slices(k::Int, ::Type{T}=Float64) -> Array{T, 3}

Return canonical k-slice tensor S_k of shape (k, 8, 8) using basis units e_0..e_{k-1}.
Slice 1 is I_8 and slices 2..k are J_1..J_{k-1} satisfying J_a^2 = -I_8, J_a J_b + J_b J_a = 0.
"""
function canonical_sk_slices(k::Int, ::Type{T}=Float64) where {T}
    @assert 1 <= k <= 8 "k must be in 1..8"
    L = build_octonion_basis_matrices(T)
    S = zeros(T, k, 8, 8)
    for s in 1:k
        S[s, :, :] = L[s]
    end
    return S
end

"""
    random_orthonormal_frame(rng, k::Int) -> Matrix{Float64}

Return an 8 x k matrix whose columns form a Haar-random orthonormal k-frame in R^8.
"""
function random_orthonormal_frame(rng, k::Int)
    A = randn(rng, 8, k)
    F = qr(A)
    Q = Matrix(F.Q)
    # Adjust column signs using diag(R) for Haar measure
    for j in 1:k
        if F.R[j, j] < 0
            Q[:, j] .*= -1.0
        end
    end
    return Q
end

"""
    frame_clifford_slices(U::AbstractMatrix{Float64}) -> Array{Float64, 3}

Given an 8 x k orthonormal frame U = [u_0, u_1, ..., u_{k-1}], return the normalized
Clifford slices J_a = L_{conj(u_0)} * L_{u_a} for a = 0..k-1 (shape (k, 8, 8), J_0 = I_8).
"""
function frame_clifford_slices(U::AbstractMatrix{Float64})
    k = size(U, 2)
    @assert size(U, 1) == 8
    L_u0_conj = oct_left_matrix(oct_conj(@view U[:, 1]))
    S = zeros(Float64, k, 8, 8)
    for a in 1:k
        S[a, :, :] = L_u0_conj * oct_left_matrix(@view U[:, a])
    end
    return S
end

"""
    build_complex_G5(::Type{T}=Float64) -> (G5::Array{Complex{T},3}, Vplus::Matrix{Complex{T}}, K::Matrix{T})

Construct the 4D complex irreducible Clifford module G_5 (shape 5 x 4 x 4) from canonical S_5
using the exact orthogonal centralizer element K = L_{e_5} * L_{e_6} in Cent(Cl_{0,4}) = H
(K^2 = -I_8, K J_a = J_a K for a=1..4) and restricting S_5 to the (+i)-eigenspace V_+ of K.
The resulting G_5 slices have exact entries in {0, +-1, +-i}, valid to arbitrary precision T.
"""
function build_complex_G5(::Type{T}=Float64) where {T<:AbstractFloat}
    L_int = build_octonion_basis_matrices(Int)
    I8_int = Matrix{Int}(I, 8, 8)
    K_int = L_int[6] * L_int[7]  # L_{e_5} * L_{e_6}

    @assert K_int * K_int == -I8_int "K^2 != -I_8"
    @assert transpose(K_int) * K_int == I8_int "K not orthogonal"
    for a in 2:5
        @assert K_int * L_int[a] == L_int[a] * K_int "K does not commute with J_$(a-1)"
    end

    # Exact (+i)-eigenspace basis: v = (e_p - i K e_p) / sqrt(2) satisfies K v = i v
    used = falses(8)
    cols = Vector{Vector{Complex{Int}}}()
    for p in 1:8
        used[p] && continue
        ep = zeros(Int, 8)
        ep[p] = 1
        Kep = K_int * ep
        q = findfirst(!iszero, Kep)
        used[p] = true
        used[q] = true
        push!(cols, Complex{Int}.(ep) .- im .* Complex{Int}.(Kep))
    end
    @assert length(cols) == 4
    V_unnorm = hcat(cols...)  # 8 x 4, V_unnorm^H V_unnorm = 2 I_4

    inv_sqrt2 = one(T) / sqrt(T(2))
    Vplus = Matrix{Complex{T}}(undef, 8, 4)
    for j in 1:4, i in 1:8
        Vplus[i, j] = Complex{T}(T(real(V_unnorm[i, j])) * inv_sqrt2,
                                 T(imag(V_unnorm[i, j])) * inv_sqrt2)
    end
    K = T.(K_int)

    G5 = Array{Complex{T}, 3}(undef, 5, 4, 4)
    I4 = Matrix{Complex{T}}(I, 4, 4)
    for a in 1:5
        M2 = V_unnorm' * L_int[a] * V_unnorm
        @assert all(z -> iseven(real(z)) && iseven(imag(z)), M2)
        for j in 1:4, i in 1:4
            z = M2[i, j]
            G5[a, i, j] = Complex{T}(T(div(real(z), 2)), T(div(imag(z), 2)))
        end
    end

    # Verify floating-point invariance and Clifford relations
    tol = T == Float64 ? 1e-14 : T(1e-25)
    @assert norm(Vplus' * Vplus - I4) < tol
    @assert norm(Complex{T}.(K) * Vplus - Complex{T}(zero(T), one(T)) .* Vplus) < tol
    for a in 1:5
        Sa = Complex{T}.(T.(L_int[a]))
        @assert norm(Sa * Vplus - Vplus * G5[a, :, :]) < tol
    end
    @assert norm(G5[1, :, :] - I4) < tol
    for a in 2:5
        Ga = G5[a, :, :]
        @assert norm(Ga * Ga + I4) < tol
        for b in (a+1):5
            Gb = G5[b, :, :]
            @assert norm(Ga * Gb + Gb * Ga) < tol
        end
    end

    return G5, Vplus, K
end

"""
    build_complex_G6(::Type{T}=Float64) -> (G6_plus, G6_minus, Vplus, Vminus, Z)

Construct the two 4D complex irreducible Clifford modules G_6^+ and G_6^- (shape 6 x 4 x 4)
of Cl_{0,5} (x) C = M_4(C) (+) M_4(C) via the exact central volume element
Z = J_1 J_2 J_3 J_4 J_5 = L_{e_1} L_{e_2} L_{e_3} L_{e_4} L_{e_5} (Z^2 = -I_8, Z J_a = J_a Z).
Both G_6^+ and G_6^- have exact entries in {0, +-1, +-i}, valid to arbitrary precision T.
"""
function build_complex_G6(::Type{T}=Float64) where {T<:AbstractFloat}
    L_int = build_octonion_basis_matrices(Int)
    I8_int = Matrix{Int}(I, 8, 8)
    Z_int = L_int[2] * L_int[3] * L_int[4] * L_int[5] * L_int[6]

    @assert Z_int * Z_int == -I8_int "Z^2 != -I_8"
    @assert transpose(Z_int) * Z_int == I8_int "Z not orthogonal"
    for a in 2:6
        @assert Z_int * L_int[a] == L_int[a] * Z_int "Z does not commute with J_$(a-1)"
    end

    # Exact (+i) and (-i) eigenspaces:
    # v_+ = (e_p - i Z e_p)/sqrt(2) => Z v_+ = +i v_+
    # v_- = (e_p + i Z e_p)/sqrt(2) => Z v_- = -i v_-
    used = falses(8)
    cols_plus = Vector{Vector{Complex{Int}}}()
    cols_minus = Vector{Vector{Complex{Int}}}()
    for p in 1:8
        used[p] && continue
        ep = zeros(Int, 8)
        ep[p] = 1
        Zep = Z_int * ep
        q = findfirst(!iszero, Zep)
        used[p] = true
        used[q] = true
        push!(cols_plus, Complex{Int}.(ep) .- im .* Complex{Int}.(Zep))
        push!(cols_minus, Complex{Int}.(ep) .+ im .* Complex{Int}.(Zep))
    end
    @assert length(cols_plus) == 4 && length(cols_minus) == 4
    Vp_un = hcat(cols_plus...)
    Vm_un = hcat(cols_minus...)

    inv_sqrt2 = one(T) / sqrt(T(2))
    Vplus = Matrix{Complex{T}}(undef, 8, 4)
    Vminus = Matrix{Complex{T}}(undef, 8, 4)
    for j in 1:4, i in 1:8
        Vplus[i, j] = Complex{T}(T(real(Vp_un[i, j])) * inv_sqrt2,
                                 T(imag(Vp_un[i, j])) * inv_sqrt2)
        Vminus[i, j] = Complex{T}(T(real(Vm_un[i, j])) * inv_sqrt2,
                                  T(imag(Vm_un[i, j])) * inv_sqrt2)
    end
    Z = T.(Z_int)

    G6p = Array{Complex{T}, 3}(undef, 6, 4, 4)
    G6m = Array{Complex{T}, 3}(undef, 6, 4, 4)
    I4 = Matrix{Complex{T}}(I, 4, 4)
    for a in 1:6
        Mp = Vp_un' * L_int[a] * Vp_un
        Mm = Vm_un' * L_int[a] * Vm_un
        @assert all(z -> iseven(real(z)) && iseven(imag(z)), Mp)
        @assert all(z -> iseven(real(z)) && iseven(imag(z)), Mm)
        for j in 1:4, i in 1:4
            zp = Mp[i, j]
            zm = Mm[i, j]
            G6p[a, i, j] = Complex{T}(T(div(real(zp), 2)), T(div(imag(zp), 2)))
            G6m[a, i, j] = Complex{T}(T(div(real(zm), 2)), T(div(imag(zm), 2)))
        end
    end

    tol = T == Float64 ? 1e-14 : T(1e-25)
    @assert norm(Vplus' * Vplus - I4) < tol
    @assert norm(Vminus' * Vminus - I4) < tol
    @assert norm(Vplus' * Vminus) < tol
    @assert norm(Complex{T}.(Z) * Vplus - Complex{T}(zero(T), one(T)) .* Vplus) < tol
    @assert norm(Complex{T}.(Z) * Vminus + Complex{T}(zero(T), one(T)) .* Vminus) < tol
    for a in 1:6
        Sa = Complex{T}.(T.(L_int[a]))
        @assert norm(Sa * Vplus - Vplus * G6p[a, :, :]) < tol
        @assert norm(Sa * Vminus - Vminus * G6m[a, :, :]) < tol
    end
    for G in (G6p, G6m)
        @assert norm(G[1, :, :] - I4) < tol
        for a in 2:6
            Ga = G[a, :, :]
            @assert norm(Ga * Ga + I4) < tol
            for b in (a+1):6
                Gb = G[b, :, :]
                @assert norm(Ga * Gb + Gb * Ga) < tol
            end
        end
    end

    return G6p, G6m, Vplus, Vminus, Z
end

# Helper to generate sorted p-element subsets of 1:n
function combinations_indices(n::Int, p::Int)
    res = Vector{Vector{Int}}()
    if p == 0
        push!(res, Int[])
        return res
    end
    buf = Vector{Int}(undef, p)
    function rec(start::Int, depth::Int)
        if depth > p
            push!(res, copy(buf))
            return
        end
        for i in start:(n - p + depth)
            buf[depth] = i
            rec(i + 1, depth + 1)
        end
    end
    rec(1, 1)
    return res
end

"""
    koszul_flattening_bounds(slices::AbstractArray{T, 3}; tol=1e-10) -> Dict

Compute Koszul flattening border-rank lower bounds K_p for a 3-tensor given as
slices of shape (a, b, c), using mode 1 (dim a) as the exterior algebra Lambda^p -> Lambda^{p+1}
and mapping mode 3 (dim c) -> mode 2 (dim b).
For every 1 <= p <= a - 2:
  border_rank >= ceil(rank(K_p) / binomial(a - 1, p)).
"""
function koszul_flattening_bounds(slices::AbstractArray{T, 3}; tol::Float64=1e-10) where {T<:Number}
    a, b, c = size(slices)
    bounds = Dict{String, Any}()
    for p in 1:(a - 2)
        dom_basis = combinations_indices(a, p)
        cod_basis = combinations_indices(a, p + 1)
        cod_map = Dict{Vector{Int}, Int}(cb => idx for (idx, cb) in enumerate(cod_basis))

        n_rows = length(cod_basis) * b
        n_cols = length(dom_basis) * c
        M = zeros(T, n_rows, n_cols)

        for (j_idx, Iset) in enumerate(dom_basis)
            col_rng = ((j_idx - 1) * c + 1):(j_idx * c)
            for s in 1:a
                if s in Iset
                    continue
                end
                pos = count(x -> x < s, Iset)
                sgn = isodd(pos) ? -one(T) : one(T)
                Jset = sort(vcat(Iset, s))
                i_idx = cod_map[Jset]
                row_rng = ((i_idx - 1) * b + 1):(i_idx * b)
                M[row_rng, col_rng] .+= sgn .* @view slices[s, :, :]
            end
        end

        sv = svdvals(M)
        rk = count(x -> x > tol, sv)
        denom = binomial(a - 1, p)
        lb = cld(rk, denom)
        bounds["p=$p"] = Dict{String, Any}(
            "matrix_shape" => [n_rows, n_cols],
            "rank" => rk,
            "denom_binom" => denom,
            "border_rank_lb" => lb,
        )
    end
    return bounds
end

"""
    all_mode_koszul_bounds(T_arr::AbstractArray{T, 3}; mode_names=("W","U","V")) -> Dict

Compute Koszul flattening border-rank lower bounds over ALL 3 exterior modes and both
target/domain orientations for asymmetric modes, returning per-mode details and overall max LB.
"""
function all_mode_koszul_bounds(T_arr::AbstractArray{T, 3};
                                mode_names::NTuple{3,String}=("W", "U", "V"),
                                tol::Float64=1e-10) where {T<:Number}
    # Orientations: (perm, label) where perm[1] is exterior mode
    configs = [
        ((1, 2, 3), "$(mode_names[1])_ext:$(mode_names[3])->$(mode_names[2])"),
        ((1, 3, 2), "$(mode_names[1])_ext:$(mode_names[2])->$(mode_names[3])"),
        ((2, 1, 3), "$(mode_names[2])_ext:$(mode_names[3])->$(mode_names[1])"),
        ((2, 3, 1), "$(mode_names[2])_ext:$(mode_names[1])->$(mode_names[3])"),
        ((3, 1, 2), "$(mode_names[3])_ext:$(mode_names[2])->$(mode_names[1])"),
        ((3, 2, 1), "$(mode_names[3])_ext:$(mode_names[1])->$(mode_names[2])"),
    ]
    results = Dict{String, Any}()
    best_lb = 0
    best_cfg = ""
    for (perm, label) in configs
        Tp = permutedims(T_arr, perm)
        b = koszul_flattening_bounds(Tp; tol=tol)
        results[label] = b
        for (pk, info) in b
            if info["border_rank_lb"] > best_lb
                best_lb = info["border_rank_lb"]
                best_cfg = "$label ($pk)"
            end
        end
    end
    return Dict{String, Any}(
        "max_border_rank_lb" => best_lb,
        "best_config" => best_cfg,
        "modes" => results,
    )
end

end # module CliffordTensors
