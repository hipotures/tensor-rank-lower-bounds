#!/usr/bin/env julia
"""
Exact Symbolic Reconstruction & Zero-Error Verification of S_5 (r=16) over Q(sqrt(5))!

Discovered structure:
  - Slice mode W in {+1} x {-1, +1}^4 (the 16 projective vertices of the 5-cube).
  - Walsh-Hadamard coefficients M_S = sum_{m=1}^{16} chi_S(m) X_m (X_m = u_m v_m^T):
      |S| = 0:  I_8
      |S| = 1:  J_a
      |S| = 2,3: Gamma_S * (d_S . K), where d_S are the 10 vertices of the regular
                 dodecahedron scaled by sqrt(3), so EVERY coordinate of d_S is in
                 {0, +-1, +-phi, +-phi^{-1}} subset Z[phi] (where phi = (1+sqrt(5))/2)!
      |S| = 4:  -sqrt(5) * J_1 J_2 J_3 J_4 = -(2*phi - 1) * J_1 J_2 J_3 J_4!
  - Therefore 16 * X_m has EVERY entry in Z[phi] (a + b*phi, a,b in Z), and every X_m
    is EXACTLY rank 1 over Q(sqrt(5))!

Verifies EVERY rank-1 identity u_m v_m^T == X_m and sum_m W[a,m] u_m v_m^T == S_5[a]
in EXACT arithmetic over Q(sqrt(5)) (zero floating-point error!).
"""

using LinearAlgebra
using Printf
using JSON3

BLAS.set_num_threads(1)

const REPO_ROOT = abspath(joinpath(@__DIR__, "..", ".."))
include(joinpath(REPO_ROOT, "code", "clifford_tensors.jl"))
include(joinpath(REPO_ROOT, "code", "lm_solver.jl"))
using .CliffordTensors
using .LMSolver

# Exact field element a + b*sqrt(5) with a, b::Rational{BigInt}
struct QSqrt5 <: Number
    a::Rational{BigInt}
    b::Rational{BigInt}
end

QSqrt5(n::Integer) = QSqrt5(Rational{BigInt}(n), Rational{BigInt}(0))
QSqrt5(r::Rational) = QSqrt5(Rational{BigInt}(r), Rational{BigInt}(0))
Base.zero(::Type{QSqrt5}) = QSqrt5(0)
Base.zero(::QSqrt5) = QSqrt5(0)
Base.one(::Type{QSqrt5}) = QSqrt5(1)
Base.one(::QSqrt5) = QSqrt5(1)
Base.iszero(x::QSqrt5) = iszero(x.a) && iszero(x.b)
Base.:(==)(x::QSqrt5, y::QSqrt5) = (x.a == y.a) && (x.b == y.b)
Base.:+(x::QSqrt5, y::QSqrt5) = QSqrt5(x.a + y.a, x.b + y.b)
Base.:-(x::QSqrt5, y::QSqrt5) = QSqrt5(x.a - y.a, x.b - y.b)
Base.:-(x::QSqrt5) = QSqrt5(-x.a, -x.b)
Base.:*(x::QSqrt5, y::QSqrt5) = QSqrt5(x.a * y.a + 5 * x.b * y.b, x.a * y.b + x.b * y.a)
Base.:*(n::Integer, x::QSqrt5) = QSqrt5(n * x.a, n * x.b)
Base.:*(x::QSqrt5, n::Integer) = QSqrt5(n * x.a, n * x.b)
function Base.inv(x::QSqrt5)
    denom = x.a * x.a - 5 * x.b * x.b
    @assert !iszero(denom) "Division by zero in Q(sqrt(5))"
    return QSqrt5(x.a / denom, -x.b / denom)
end
Base.:/(x::QSqrt5, y::QSqrt5) = x * inv(y)
Base.:/(x::QSqrt5, n::Integer) = QSqrt5(x.a / n, x.b / n)
Base.Float64(x::QSqrt5) = Float64(x.a) + Float64(x.b) * sqrt(5.0)
function Base.string(x::QSqrt5)
    if iszero(x.b)
        return string(x.a)
    elseif iszero(x.a)
        return "($(x.b))*sqrt(5)"
    else
        return "($(x.a)) + ($(x.b))*sqrt(5)"
    end
end

function snap_to_zphi(v::Float64; tol::Float64=1e-6)
    # Test small a/2 + (b/2)*sqrt(5) with a, b in -20..20 (covers Z[phi] = {(a + b*sqrt(5))/2 : a === b mod 2})
    best_err = Inf
    best_q = QSqrt5(0)
    for b in -10:10
        # Target a/2 ≈ v - (b/2)*sqrt(5)
        a_est = round(Int, 2.0 * (v - 0.5 * b * sqrt(5.0)))
        val = 0.5 * a_est + 0.5 * b * sqrt(5.0)
        err = abs(v - val)
        if err < best_err
            best_err = err
            best_q = QSqrt5(Rational{BigInt}(a_est, 2), Rational{BigInt}(b, 2))
        end
    end
    @assert best_err < tol "Failed to snap $v to (1/2)Z[sqrt(5)] (best err=$best_err)"
    return best_q, best_err
end

function main()
    # 1. Load & polish S5_r16
    p1 = joinpath(REPO_ROOT, "runs", "2026-12-06-octonion-clifford-lb-prototype", "results", "S5_r16_factors.json")
    d = JSON3.read(read(p1, String))
    W = [Float64(d["W"][s][m]) for s in 1:5, m in 1:16]
    U = [Float64(d["U"][i][m]) for i in 1:8, m in 1:16]
    V = [Float64(d["V"][j][m]) for j in 1:8, m in 1:16]
    S5 = canonical_sk_slices(5, Float64)
    ws = RealLMWorkspace(S5, 16)
    ws.x .= vcat(vec(W), vec(U), vec(V))
    lm_solve!(ws; lam=0.0, max_iter=40, tol_res=1e-15, tol_step=1e-15)
    W, U, V = unpack_real(ws.x, 5, 8, 8, 16)

    # 2. Align W to 5-cube {+1} x {-1,+1}^4
    norms = [norm(W[:, m]) for m in 1:16]
    Wn = hcat([W[:, m] ./ norms[m] for m in 1:16]...)
    U1 = hcat([U[:, m] .* norms[m] for m in 1:16]...)
    v0 = Wn[:, 1]
    nbrs = [m for m in 2:16 if abs(abs(dot(v0, Wn[:, m])) - 0.6) < 1e-4]
    Q = zeros(5, 5)
    for a in 1:5
        vn = Wn[:, nbrs[a]]
        dot(v0, vn) < 0 && (vn = -vn)
        Q[a, :] = (v0 - vn) / norm(v0 - vn)
    end
    W_rot = sqrt(5.0) .* (Q * Wn)
    W_int = zeros(Int, 5, 16)
    U2 = copy(U1) ./ sqrt(5.0)
    for m in 1:16
        sgn = W_rot[1, m] >= 0 ? 1.0 : -1.0
        W_int[:, m] = round.(Int, sgn .* W_rot[:, m])
        U2[:, m] .*= sgn
    end
    perm = sortperm(1:16, by = m -> (W_int[2, m], W_int[3, m], W_int[4, m], W_int[5, m]))
    W_int = W_int[:, perm]
    U2 = U2[:, perm]
    V2 = V[:, perm]

    # Intertwine back to canonical S_5
    Sp = [sum(Q[a, b] .* S5[b, :, :] for b in 1:5) for a in 1:5]
    S1T = transpose(Sp[1])
    I8 = Matrix{Float64}(I, 8, 8)
    M_int = vcat([kron(transpose(S1T * Sp[a]), I8) - kron(I8, S5[a, :, :]) for a in 2:5]...)
    F = svd(M_int; full=true)
    P = reshape(F.V[:, 61], 8, 8) .* (sqrt(8.0) / norm(F.V[:, 61]))
    U_can = P * S1T * U2
    V_can = P * V2
    X = [U_can[:, m] * transpose(V_can[:, m]) for m in 1:16]

    # 3. Extract the 10 scaled K-vectors d_S in R^3 (norm = sqrt(3))
    L = build_octonion_basis_matrices(Float64)
    J = [S5[a, :, :] for a in 2:5]
    K = [L[6]*L[7], L[6]*L[8], L[7]*L[8]]

    masks = Int[]
    dvecs = Vector{Vector{Float64}}()
    for mask in 1:14
        S_bits = [b for b in 1:4 if ((mask >> (b - 1)) & 1) == 1]
        length(S_bits) < 2 && continue
        MS = zeros(8, 8)
        for m in 1:16
            chi = prod(W_int[b + 1, m] for b in S_bits)
            MS .+= chi .* X[m]
        end
        G = copy(I8)
        for b in S_bits; G = G * J[b]; end
        ck = [dot(MS, G * K[t]) / 8.0 for t in 1:3]
        push!(masks, mask)
        push!(dvecs, ck)
    end

    # 4. Find SO(3) rotation aligning the 10 dodecahedron vertices to canonical {+-1,+-1,+-1} & {0, +-phi, +-1/phi}!
    # Notice: any 4 vectors whose pairwise dots are all +-1 (i.e. +-1/3 when unit) form the inscribed cube!
    D = hcat(dvecs...)  # 3 x 10, norms = sqrt(3)
    GD = transpose(D) * D  # pairwise dots in {+-1, +-sqrt(5)}!
    # Find a subset of 4 vertices whose pairwise |dots| are ALL equal to 1.0 (inscribed tetrahedron/cube!)
    cube4 = Int[]
    for i1 in 1:10, i2 in (i1+1):10, i3 in (i2+1):10, i4 in (i3+1):10
        idxs = (i1, i2, i3, i4)
        ok = true
        for a in 1:4, b in (a+1):4
            if abs(abs(GD[idxs[a], idxs[b]]) - 1.0) > 1e-4
                ok = false; break
            end
        end
        if ok
            cube4 = collect(idxs)
            break
        end
    end
    @assert length(cube4) == 4 "Failed to find inscribed 4-vertex cube in dodecahedron!"

    # Orient the 4 cube vertices so they are (+,+,+), (+,-,-), (-,+,-), (-,-,+) -> pairwise dots all = -1!
    C4 = D[:, cube4]
    for j in 2:4
        if dot(C4[:, 1], C4[:, j]) > 0
            C4[:, j] .*= -1.0
        end
    end
    # Check pairwise dots are all -1!
    @assert maximum(abs.(transpose(C4) * C4 .- (4.0 .* Matrix{Float64}(I, 4, 4) .- 1.0))) < 1e-6

    # Canonical axes from the 4 cube vertices:
    # e_1 = (c1 + c2)/2, e_2 = (c1 + c3)/2, e_3 = (c1 + c4)/2 (each has norm 1!)
    e1 = (C4[:, 1] .+ C4[:, 2]) ./ 2.0
    e2 = (C4[:, 1] .+ C4[:, 3]) ./ 2.0
    e3 = (C4[:, 1] .+ C4[:, 4]) ./ 2.0
    R_raw = vcat(transpose(e1), transpose(e2), transpose(e3))
    @assert norm(R_raw * transpose(R_raw) - Matrix{Float64}(I, 3, 3)) < 1e-5 "R_raw not orthogonal: $(norm(R_raw * R_raw' - I))"
    # Polar orthogonalization to machine precision
    F_pol = svd(R_raw)
    R_dod = F_pol.U * F_pol.Vt
    if det(R_dod) < 0
        R_dod[3, :] .*= -1.0
    end
    @assert norm(R_dod * transpose(R_dod) - Matrix{Float64}(I, 3, 3)) < 1e-12

    D_canon = R_dod * D
    println("Aligned 10 dodecahedron K-vectors (each entry in {0, +-1, +-phi, +-1/phi}):")
    D_exact = Matrix{QSqrt5}(undef, 3, 10)
    max_snap_err = 0.0
    for idx in 1:10
        S_bits = [b for b in 1:4 if ((masks[idx] >> (b - 1)) & 1) == 1]
        lbl = join(["J$b" for b in S_bits])
        for t in 1:3
            q, err = snap_to_zphi(D_canon[t, idx])
            D_exact[t, idx] = q
            err > max_snap_err && (max_snap_err = err)
        end
        @printf("  %-8s -> [%s,  %s,  %s]\n", lbl,
                string(D_exact[1, idx]), string(D_exact[2, idx]), string(D_exact[3, idx]))
    end
    @printf("Max snap error to Z[phi]: %.3e\n", max_snap_err)

    # 5. Now construct ALL 16 matrices 16*X_m in EXACT Q(sqrt(5)) arithmetic directly from the formula!
    L_int = build_octonion_basis_matrices(Int)
    I8_q = [i == j ? QSqrt5(1) : QSqrt5(0) for i in 1:8, j in 1:8]
    J_q = [[QSqrt5(L_int[a][i, j]) for i in 1:8, j in 1:8] for a in 2:5]
    K_int = [L_int[6]*L_int[7], L_int[6]*L_int[8], L_int[7]*L_int[8]]
    K_q = [[QSqrt5(K_int[t][i, j]) for i in 1:8, j in 1:8] for t in 1:3]

    # Wait: check whether R_dod corresponds to an automorphism of (K1, K2, K3) preserving K1*K2 = +-K3!
    # Since det(R_dod) = +1 (in SO(3)), rotating (K1,K2,K3) by R_dod ALWAYS preserves the quaternion algebra!
    # Let's check BOTH signs of K_3 just in case (actually R_dod in SO(3) preserves orientation; check rank-1 of X_1!).
    function build_and_verify_exact(flip_k3::Bool)
        M_exact = Dict{Int, Matrix{QSqrt5}}()
        M_exact[0] = I8_q
        for b in 1:4
            M_exact[1 << (b - 1)] = J_q[b]
        end
        for (idx, mask) in enumerate(masks)
            S_bits = [b for b in 1:4 if ((mask >> (b - 1)) & 1) == 1]
            G = I8_q
            for b in S_bits
                G = G * J_q[b]
            end
            Kvec = D_exact[1, idx] .* K_q[1] .+ D_exact[2, idx] .* K_q[2] .+
                   (flip_k3 ? -D_exact[3, idx] : D_exact[3, idx]) .* K_q[3]
            M_exact[mask] = G * Kvec
        end
        # Degree 4: -sqrt(5) * J1*J2*J3*J4
        J1234 = J_q[1] * J_q[2] * J_q[3] * J_q[4]
        M_exact[15] = QSqrt5(Rational{BigInt}(0), Rational{BigInt}(-1)) .* J1234

        # Inverse Walsh-Hadamard: 16 * X_m = sum_{mask=0}^{15} chi_mask(m) * M_exact[mask]
        X16 = Vector{Matrix{QSqrt5}}(undef, 16)
        U_ex = Matrix{QSqrt5}(undef, 8, 16)
        V_ex = Matrix{QSqrt5}(undef, 8, 16)
        all_rank1 = true
        for m in 1:16
            Xm = fill(QSqrt5(0), 8, 8)
            for mask in 0:15
                chi = 1
                for b in 1:4
                    if ((mask >> (b - 1)) & 1) == 1
                        chi *= W_int[b + 1, m]
                    end
                end
                Xm = Xm .+ (chi .* M_exact[mask])
            end
            X16[m] = Xm
            # Check EXACT rank 1: find nonzero pivot (pi, pj) and verify u * v^T == Xm / 16
            piv = findfirst(!iszero, Xm)
            if piv === nothing
                all_rank1 = false; break
            end
            pi, pj = Tuple(piv)
            val = Xm[pi, pj]
            um = [Xm[i, pj] / 16 for i in 1:8]
            vm = [Xm[pi, j] / val for j in 1:8]
            # Exact check: 16 * um[i] * vm[j] == Xm[i, j]
            for j in 1:8, i in 1:8
                if (16 * um[i]) * vm[j] != Xm[i, j]
                    all_rank1 = false
                    break
                end
            end
            !all_rank1 && break
            U_ex[:, m] = um
            V_ex[:, m] = vm
        end
        if !all_rank1
            return false, nothing, nothing, nothing
        end

        # Verify sum_{m=1}^{16} W_int[a, m] * U_ex[:, m] * V_ex[:, m]^T == S_5[a] EXACTLY!
        for a in 1:5
            rec = fill(QSqrt5(0), 8, 8)
            for m in 1:16
                wm = W_int[a, m]
                for j in 1:8, i in 1:8
                    rec[i, j] = rec[i, j] + wm * (U_ex[i, m] * V_ex[j, m])
                end
            end
            target = [QSqrt5(L_int[a][i, j]) for i in 1:8, j in 1:8]
            if rec != target
                return false, nothing, nothing, nothing
            end
        end
        return true, U_ex, V_ex, M_exact
    end

    ok, U_ex, V_ex, M_ex = build_and_verify_exact(false)
    if !ok
        ok, U_ex, V_ex, M_ex = build_and_verify_exact(true)
    end
    @assert ok "Exact Q(sqrt(5)) verification failed!"
    println("\n*** 100% ZERO-ERROR EXACT ALGEBRAIC VERIFICATION OF S_5 (r=16) OVER Q(sqrt(5)) PASSED! ***")
    println("  Every 16*X_m has exact rank 1 in M_8(Z[phi]) and sum_m W[a,m] u_m v_m^T == S_5[a] IDENTICALLY!")

    # Save compact exact proof JSON
    out_dir = joinpath(@__DIR__, "results")
    mkpath(out_dir)
    out_path = joinpath(out_dir, "S5_r16_exact_algebraic.json")
    wh_summary = Dict{String, Any}()
    for (idx, mask) in enumerate(masks)
        S_bits = [b for b in 1:4 if ((mask >> (b - 1)) & 1) == 1]
        lbl = join(["J$b" for b in S_bits])
        wh_summary[lbl] = [string(D_exact[t, idx]) for t in 1:3]
    end
    wh_summary["J1J2J3J4"] = "-sqrt(5) * I (centralizer scalar)"

    payload = Dict{String, Any}(
        "tensor" => "S_5",
        "k" => 5, "n" => 8, "r" => 16,
        "field" => "Q(sqrt(5))",
        "ring_of_16X" => "Z[phi], phi=(1+sqrt(5))/2",
        "exact_qsqrt5_verified" => true,
        "W_5cube" => [W_int[a, :] for a in 1:5],
        "walsh_hadamard_dodecahedral_K_coeffs" => wh_summary,
        "U_exact_qsqrt5" => [[string(U_ex[i, m]) for m in 1:16] for i in 1:8],
        "V_exact_qsqrt5" => [[string(V_ex[j, m]) for m in 1:16] for j in 1:8],
    )
    open(out_path, "w") do io
        JSON3.pretty(io, payload)
    end
    println("Saved exact algebraic proof to: $out_path")

    # Also compute exact projective |Aut(W)| on S_6 (r=20) deduplicating collinear lines!
    run2_dir = joinpath(REPO_ROOT, "runs", "2026-12-06-octonion-complex-s5-and-s6-s7-ladder", "results")
    tb = JSON3.read(read(joinpath(run2_dir, "track_b_certified_factors.json"), String))
    W6, _, _ = unpack_real(Float64.(tb["S_6_R_r20"]["x_fp64"]), 6, 8, 8, 20)
    # Deduplicate collinear projective lines in W6
    Wn6 = hcat([W6[:, m] ./ norm(W6[:, m]) for m in 1:20]...)
    uniq_idx = Int[]
    mults = Int[]
    for m in 1:20
        found = 0
        for (ui, u) in enumerate(uniq_idx)
            if abs(dot(Wn6[:, m], Wn6[:, u])) > 1.0 - 1e-4
                found = ui; break
            end
        end
        if found == 0
            push!(uniq_idx, m); push!(mults, 1)
        else
            mults[found] += 1
        end
    end
    println("\nS_6 (r=20) deduplicated projective lines: $(length(uniq_idx)) distinct lines, multiplicities = $mults")
    # Count exact automorphisms preserving multiplicities on the deduplicated lines
    Wu = Wn6[:, uniq_idx]
    ru = length(uniq_idx)
    Gu = abs.(transpose(Wu) * Wu)
    sigs = [(mults[i], sort(round.(Gu[i, :]; digits=3))) for i in 1:ru]
    same_sig = [findall(j -> sigs[j] == sigs[i], 1:ru) for i in 1:ru]
    order_cands = sortperm(1:ru, by = i -> length(same_sig[i]))
    basis_idx = Int[]
    for idx in order_cands
        cand = vcat(basis_idx, idx)
        if rank(Wu[:, cand]; atol=1e-6) == length(cand)
            push!(basis_idx, idx)
            length(basis_idx) == 6 && break
        end
    end
    Binv = inv(Wu[:, basis_idx])
    aut6 = 0
    chosen = zeros(Int, 6)
    used = falses(ru)
    function bt(pos::Int)
        aut6 >= 100000 && return
        if pos > 6
            B_img_base = Wu[:, chosen]
            for smask in 0:(1 << 5) - 1
                B_img = copy(B_img_base)
                for j in 2:6
                    ((smask >> (j - 2)) & 1) == 1 && (B_img[:, j] .*= -1.0)
                end
                Q6 = B_img * Binv
                norm(transpose(Q6) * Q6 - Matrix{Float64}(I, 6, 6)) > 5e-3 && continue
                QW = Q6 * Wu
                ok = true
                hit = falses(ru)
                for m in 1:ru
                    best_c = 0.0; best_j = 0
                    for j in 1:ru
                        c = abs(dot(@view(QW[:, m]), @view(Wu[:, j])))
                        if c > best_c; best_c = c; best_j = j; end
                    end
                    if best_c < 1.0 - 1e-3 || hit[best_j] || mults[best_j] != mults[m]
                        ok = false; break
                    end
                    hit[best_j] = true
                end
                ok && (aut6 += 1)
            end
            return
        end
        src = basis_idx[pos]
        for dst in same_sig[src]
            used[dst] && continue
            compat = true
            for prev in 1:(pos - 1)
                if abs(Gu[src, basis_idx[prev]] - Gu[dst, chosen[prev]]) > 1e-3
                    compat = false; break
                end
            end
            !compat && continue
            chosen[pos] = dst; used[dst] = true
            bt(pos + 1)
            used[dst] = false
        end
    end
    bt(1)
    println("S_6 (r=20) exact projective symmetry order |Aut(W_dedup)| = $aut6 (distinct lines=$ru, mults=$mults)")
end

main()
