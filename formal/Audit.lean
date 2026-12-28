import StructuredMM.LowerBounds

/-!
# Machina Mundi Category B Axiom Audit (`Audit.lean`)

Prints the axiom dependencies of EVERY headline theorem in `StructuredMM.LowerBounds`.
Verified by `tools/audit_lean.py` (matching `machina-mundi/scripts/check_axioms.py`):
ONLY `{propext, Classical.choice, Quot.sound}` are permitted.
-/

open StructuredMM.LowerBounds

-- Theorem 1: Homomorphism monotonicity & rational lifting (Algebra.lean)
#print axioms hasRank_map
#print axioms rank_ge_of_hom
#print axioms hasRank_of_scaled_int
#print axioms hasRank_Q_of_scaled_int
#print axioms hasRank_charNe_of_scaled_int
#print axioms hasRank_trivial_d0_d1

-- Theorems 2–6: Core lower-bound machinery over any field K (Reductions.lean)
#print axioms identity_rank_ge
#print axioms mat_rank_ge_of_right_inv
#print axioms restrict_rank_le
#print axioms hasRank_swap01
#print axioms hasRank_swap12
#print axioms hasRank_swap02
#print axioms hasRank_reindex
#print axioms aut_orbit_reduction
#print axioms aut_orbit_reduction_2level
#print axioms assume_minimal_sound
#print axioms corner_peeling_lower_bound
#print axioms rankGE_of_corner_peel_m01
#print axioms rankGE_of_corner_peel_m02
#print axioms rankGE_of_corner_peel_m10
#print axioms rankGE_of_corner_peel_m12
#print axioms rankGE_of_corner_peel_m20
#print axioms rankGE_of_corner_peel_m21
#print axioms flattening_rank_lb_m2
#print axioms skew3_rank_le_2
#print axioms koszul_k1_rank_lb_m0
#print axioms koszul_k1_rank_lb_m1

-- Theorem 7: Propositional CNF encoding & Cube-and-Conquer soundness (CNFSoundness.lean)
#print axioms cube_split_sound
#print axioms andClauses_sound
#print axioms xorTreeClauses_sound
#print axioms lexClauses_sound
#print axioms f2_encoding_sound_base
#print axioms f2_encoding_sound_minimal
#print axioms f2_orbit_partition_sound

-- Theorem 8: Sylvester Contraction Encoding Soundness (`f2-v2/v3/v4` & `f3-v1/v2`, ContractionSoundness.lean)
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
#print axioms parityChainClauses_sound
#print axioms thresholdStepClauses_sound
#print axioms f2RankLe1Clauses_sound
#print axioms f2RankLe2Q3Clauses_sound
#print axioms contraction_v4_all_guards_sound
#print axioms stabilizer_c0_canonicalization_sound

-- Concrete arbitrary-field peeling closures & base-core reductions (Certificates.lean)
#print axioms uu3_rank_ge_10
#print axioms ut3_rank_ge_10
#print axioms ul3_rank_ge_of_mm222
#print axioms ug3_rank_ge_of_mm223
#print axioms gt3_rank_ge_of_mm223
#print axioms uu4_rank_ge_of_mm222
#print axioms ut4_rank_ge_of_mm222

-- Concrete arbitrary-field peeling chains for SAT-refuted cores (Certificates.lean)
#print axioms uk3_peel_to_uk3_core
#print axioms us3_peel_to_us3_core
#print axioms uw3_peel_to_uw3_core
#print axioms st3_peel_to_st3_p1
#print axioms st3_peel_to_st3_core
#print axioms wt3_peel_to_wt3_p1
#print axioms wt3_peel_to_wt3_core
#print axioms kt4_peel_to_kt4_d2_f2
#print axioms kt4_peel_to_kt4_d2_f3

-- Concrete char != 2 (hence F3, Int, Q) & F2 flattening / Koszul K1 lower bounds (Certificates.lean)
#print axioms kt3_charNe2_rank_ge_6
#print axioms kt3_f3_rank_ge_6
#print axioms kt3_int_rank_ge_6
#print axioms kt3_Q_rank_ge_6
#print axioms kk3_charNe2_rank_ge_9
#print axioms kk3_f3_rank_ge_9
#print axioms kk3_int_rank_ge_9
#print axioms kk3_Q_rank_ge_9
#print axioms kk3_char2_rank_ge_8
#print axioms kk3_f2_rank_ge_8
#print axioms kg3_charNe2_rank_ge_14
#print axioms kg3_f3_rank_ge_14
#print axioms kg3_int_rank_ge_14
#print axioms kg3_Q_rank_ge_14
#print axioms uk3_core_charNe2_rank_ge_8
#print axioms uk3_charNe2_rank_ge_10
#print axioms uk3_core_f3_rank_ge_8
#print axioms uk3_f3_rank_ge_10
#print axioms uk3_int_rank_ge_10
#print axioms uk3_core_Q_rank_ge_8
#print axioms uk3_Q_rank_ge_10

-- Complete n=2 arbitrary-field lower-bound classification (19/19, Certificates.lean)
#print axioms uu2_rank_ge_4
#print axioms ut2_rank_ge_4
#print axioms st2_rank_ge_4
#print axioms kt2_rank_ge_1
#print axioms wt2_rank_ge_4
#print axioms ul2_rank_ge_5
#print axioms us2_rank_ge_5
#print axioms uw2_rank_ge_5
#print axioms uk2_rank_ge_3
#print axioms ug2_rank_ge_6
#print axioms gt2_rank_ge_6
#print axioms sg2_rank_ge_6
#print axioms wg2_rank_ge_6
#print axioms kg2_rank_ge_4
#print axioms ss2_rank_ge_5
#print axioms sw2_rank_ge_5
#print axioms ww2_rank_ge_5
#print axioms sk2_rank_ge_3
#print axioms kk2_rank_ge_1

-- Concrete kernel-verified witnesses (any ring, char = 2, char != 2, F2, F3, Q)
#print axioms kk3_char2_hasRank_8
#print axioms kk3_f2_hasRank_8
#print axioms kk3_hasRank_9
#print axioms kt3_hasRank_6
#print axioms ss2_f3_hasRank_5
#print axioms uk3_f3_hasRank_10
#print axioms st3_f3_hasRank_10
#print axioms kt4_d2_f2_hasRank_10
#print axioms kt4_d2_f3_hasRank_10
#print axioms ss2_charNe2_hasRank_5
#print axioms ss2_Q_hasRank_5
#print axioms uk3_charNe2_hasRank_10
#print axioms uk3_Q_hasRank_10
#print axioms st3_charNe2_hasRank_10
#print axioms st3_Q_hasRank_10
#print axioms kg3_charNe2_hasRank_14
#print axioms kg3_Q_hasRank_14
#print axioms kg3_f3_hasRank_14

-- Headline self-contained Category A theorems (Certificates.lean)
#print axioms kk3_char2_drop
#print axioms kk3_char2_exact_rank_8
#print axioms kk3_charNe2_exact_rank_9
#print axioms kk3_f2_exact_rank_8
#print axioms ss2_charNe2_exact_rank_5
#print axioms kt3_charNe2_exact_rank_6
#print axioms uk3_charNe2_exact_rank_10
#print axioms kg3_charNe2_exact_rank_14
#print axioms uk3_f3_exact_rank_10
#print axioms uk3_Q_exact_rank_10
#print axioms kg3_f3_exact_rank_14
#print axioms kg3_Q_exact_rank_14

-- Phase 2: Upper-bound witnesses for ss3, sw3, ww3 (Certificates.lean)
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
