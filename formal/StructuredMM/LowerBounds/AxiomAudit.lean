import StructuredMM.LowerBounds

/-!
# Publication Axiom Audit (`AxiomAudit.lean`)

Runs `#print axioms` on all publication-grade theorems in `StructuredMM.LowerBounds`.
Every theorem must depend ONLY on standard Lean 4 axioms `{propext, Classical.choice, Quot.sound}`
(zero `sorryAx`, zero `Lean.ofReduceBool`, zero custom axioms).
-/

open StructuredMM.LowerBounds

-- Existing publication exact-rank & lower-bound theorems (Certificates.lean)
#print axioms kg3_charNe2_exact_rank_14
#print axioms kg3_f3_exact_rank_14
#print axioms kg3_Q_exact_rank_14
#print axioms kg3_int_rank_ge_14

-- Existing arbitrary-field peeling theorems (Certificates.lean)
#print axioms st3_peel_to_st3_core
#print axioms wt3_peel_to_wt3_core
#print axioms kt4_peel_to_kt4_d2_f2
#print axioms kt4_peel_to_kt4_d2_f3

-- Existing upper-bound witnesses (Certificates.lean)
#print axioms st3_charNe2_hasRank_10
#print axioms st3_f3_hasRank_10
#print axioms st3_Q_hasRank_10

-- Key ContractionSoundness theorems (ContractionSoundness.lean)
#print axioms mat_rank_le_or_witness
#print axioms sylvester_excess_inequality
#print axioms tensor_contraction_sylvester
#print axioms contraction_active_count_ge
#print axioms contraction_k_eq_rho
#print axioms contraction_k_le_rho_add_1
#print axioms contraction_k_le_rho_add_2
#print axioms contraction_k_le_rho_add_3
#print axioms f2_rank_le_1_iff_factorized
#print axioms f3_rank_le_1_iff_factorized
#print axioms f3_q2_rank_le_1_exists_line
#print axioms f2_q3_rank_le_2_exists_mask
#print axioms contraction_v4_all_guards_sound
#print axioms stabilizer_c0_canonicalization_sound

-- Phase 2: New upper-bound witnesses for ss3, sw3, ww3 (Certificates.lean)
#print axioms ss3_charNe2_hasRank_14
#print axioms ss3_Q_hasRank_14
#print axioms ss3_f3_hasRank_14
#print axioms sw3_charNe2_hasRank_14
#print axioms sw3_Q_hasRank_14
#print axioms sw3_f3_hasRank_14
#print axioms ss3_hasRank_15
#print axioms sw3_hasRank_15
#print axioms ww3_hasRank_15

-- Phase 3: SAT-free exact rank of st3_core/wt3_core (= 8), st3 (= 10), wt3 (>= 10) (TriangularCores.lean)
#print axioms kernel_prop_of_right_inv
#print axioms pencilN_charNe2_rank_ge_8
#print axioms st3_core_charNe2_rank_ge_8
#print axioms wt3_core_charNe2_rank_ge_8
#print axioms st3_core_hasRank_8
#print axioms wt3_core_hasRank_8
#print axioms st3_core_charNe2_exact_rank_8
#print axioms wt3_core_charNe2_exact_rank_8
#print axioms st3_charNe2_rank_ge_10
#print axioms st3_f3_rank_ge_10
#print axioms st3_Q_rank_ge_10
#print axioms st3_int_rank_ge_10
#print axioms st3_charNe2_exact_rank_10
#print axioms st3_f3_exact_rank_10
#print axioms st3_Q_exact_rank_10
#print axioms wt3_charNe2_rank_ge_10
#print axioms wt3_f3_rank_ge_10
#print axioms wt3_Q_rank_ge_10
#print axioms wt3_int_rank_ge_10

-- Phase 4: Pure algebraic + projective-plane F3 rank >= 13 for ss3, sw3, ww3 (F3Rank13.lean)
#print axioms exists_indep_ker_of_eqs
#print axioms exists_nonzero_ker_of_lt
#print axioms linIndep_span_all
#print axioms left_inv_imp_right_inv
#print axioms square_transpose_inv_of_witness
#print axioms matRankLE_imp_indep_kerR
#print axioms matRankLE_imp_indep_kerL
#print axioms pair_span4_indep_common_kers
#print axioms perp_of_indep2_dim_le_1
#print axioms eval_struct_surjective
#print axioms rank1_struct_dep
#print axioms nullSpace_ker_dep
#print axioms sliceMat_rank_ge_3
#print axioms sliceMat_rank_3_classify
#print axioms sliceMat_pair_not_span4
#print axioms f3_rank_ge_13_of_slice_contract
#print axioms ss3_f3_rank_ge_13
#print axioms sw3_f3_rank_ge_13
#print axioms ww3_f3_rank_ge_13
#print axioms ss3_int_rank_ge_13
#print axioms sw3_int_rank_ge_13
#print axioms ww3_int_rank_ge_13
