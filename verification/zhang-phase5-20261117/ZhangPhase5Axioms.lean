import RequestProject.Zhang
open ArithCoh.Zhang ArithCoh.Faltings.Calculus
-- earlier milestones (re-audited on the Deligne branch)
#print axioms zhang_lemma_1_7
#print axioms exists_basis_norm_le
#print axioms exists_positive_twist
#print axioms lam_le_lam_quotient_add
#print axioms exists_basis_norm_le_lam
#print axioms lemma_1_6_two_imp_one
#print axioms combine_subexponential
#print axioms eventually_lambda_lt_one
#print axioms dInf_triangle
#print axioms dInf_eq_zero_of_torsion
#print axioms dInf_mul_right
#print axioms selfIntersection_nonneg_of_twists
#print axioms zhang_successive_minima
#print axioms finite_small_points_of_selfIntersection_pos
#print axioms sq_sub_eq_zero_of_sum_square_zero
#print axioms sum_square_pos_of_torsion
#print axioms faltingsHriljac_eq_zero_iff
#print axioms MetrizedFractionalLine.deg_pos_of_pow_isStrictlyEffective
#print axioms MetrizedFractionalLine.exists_isStrictlyEffective_of_deg_pos
#print axioms subsingleton_of_prime_smul_surjective
-- Phase 1, item A: ℤ-module pairing adapter, Kronecker
#print axioms quadratic_twist_nonneg
#print axioms additive_selfIntersection_nonneg_of_twists
#print axioms nonneg_pair_of_effective_multiple
#print axioms additive_selfIntersection_nonneg_of_effectivity
#print axioms arakelovNef_of_generators
#print axioms additive_sq_sub_eq_zero_of_sum_square_zero
#print axioms additive_sum_square_pos_of_torsion
#print axioms exists_pow_eq_one_of_logHeight₁_eq_zero
#print axioms torsion_of_dInf_eq_zero
#print axioms dInf_eq_zero_iff_torsion
-- Phase 1, item B/C: smooth metrics (generic algebra)
#print axioms smoothPairing
#print axioms smoothPairing_admissible
#print axioms smoothPairing_const_eq_fibre
#print axioms smooth_selfIntersection_le
#print axioms smooth_hodge_index
#print axioms smooth_hodge_index_eq_zero_iff
-- Phase 1, item B: smooth metrics on the actual complex fibres
#print axioms smoothFibreCalculus
#print axioms smoothFibreEnergy_eq_laplacian
#print axioms smoothFibreEnergy_self_eq_zero_iff
#print axioms smoothFibre_laplacian_eq_zero_imp_const
-- Phase 1, item D: Theorem 2.1 route (algebra)
#print axioms curvature_admissible_iff
#print axioms smoothPairing_eq_fibre_of_energy_zero
#print axioms zhang_theorem_2_1_jensen_of_effectivity
-- Phase 1: instances on the Deligne branch's actual Faltings pairing
#print axioms zhangPairing_fibre
#print axioms zhangPairing_principal
#print axioms faltings_effectivity
#print axioms faltings_selfIntersection_nonneg
#print axioms zhang_theorem_2_1_jensen
#print axioms faltings_smooth_hodge_index
#print axioms faltings_smooth_hodge_index_eq_zero_iff
#print axioms faltings_hriljac_smooth
-- Phase 1: Stacks inputs (consumer)
#print axioms zhang_h1_vanishing_of_stacks
-- Phase 2, step 1: Lemma 4.3 on the actual fibres, fibre inputs
#print axioms fibreDegreeMatrix_isFibreMatrix
#print axioms nativeDegree_twist
#print axioms zhang_lemma_4_3_actual
#print axioms subsingleton_of_le_prime_smul
#print axioms h1_vanishing_of_fibres
#print axioms h1_vanishing_of_fibrewise_positive
#print axioms fibreChi_eq_generic
-- Phase 2, step 2: general Lemma 5.1
#print axioms lam_map_le
#print axioms lam_le_mul_lam_map
#print axioms lam_map_isometry
#print axioms quotientQuotient_norm
#print axioms lamQ_step
#print axioms zhang_lemma_5_1_general
#print axioms zhang_lemma_5_1_comparison
#print axioms lamQ_bot
#print axioms zhang_lemma_5_1
-- Phase 2, step 2: Theorem 1.5 assembly, Lemma 1.6 with rank growth
#print axioms lam_anti_of_span_eq
#print axioms lam_le_of_smul_mem
#print axioms exists_small_basis_of_lam
#print axioms eventually_lam_le_exp
#print axioms zhang_theorem_1_5_lambda
#print axioms zhang_theorem_1_5
-- Phase 2, step 3: Theorem 1.3 from 1.5
#print axioms cohomologicallyAmple_of_numericallyPositive
#print axioms zhang_theorem_1_3
-- Phase 2, step 4 (local analytic core): sup norm vs L², polynomial in n
#print axioms norm_circleAverage_le
#print axioms norm_sq_le_circle_integral
#print axioms norm_sq_le_ball_average
#print axioms weighted_sup_le_L2
-- Phase 3: curvature form and A = c₁(h)/deg
#print axioms contDiffOn_laplacian_of_isOpen
#print axioms curvatureDensity_smooth
#print axioms laplacian_log_normSq_eq_zero
#print axioms curvatureDensity_transition
#print axioms areaDensityOfCurvature
-- Phase 3: global sup-norm vs L²
#print axioms ballRetract_continuous
#print axioms norm_sq_le_ball_average'
#print axioms weighted_sup_le_L2_general
#print axioms weighted_sup_le_L2_power
#print axioms sup_le_L2_atlas
-- Phase 3: Theorem 4.1
#print axioms connectingImageOrder_eq_one
#print axioms subexponential_of_eventually_le_one
#print axioms zhang_theorem_4_1_of_eventual_vanishing
-- Phase 4: reuse wiring
#print axioms stacksProperCohomologyFinite_holds
#print axioms serreVanishing_curveAmpleTwist
#print axioms exists_pos_le_weight
#print axioms chart_ball_integral_le_global
#print axioms sup_le_L2_frameAtlas
#print axioms admissible_logNorm_weak_identity
-- Phase 5, item 1: divisor-sheaf additivity, Theorem 4.1 on the surface
#print axioms lineClass_divisorSheaf
#print axioms divisorUnit_add
#print axioms divisorSheaf_add_iso
#print axioms divisorSheaf_neg_prime_iso
#print axioms divisorSheaf_sub_prime_iso
#print axioms HR_subsingleton_of_iso
#print axioms restriction_kernel_iso
#print axioms zhang_theorem_4_1_actual
-- Phase 5, item 2: transport of A = c₁(h)/deg to the atlas of O_X
#print axioms transportFormula_indep
#print axioms transportWeight_pos
#print axioms transportWeight_transition
#print axioms transportWeight_smooth
#print axioms areaDensityToUnit
#print axioms areaDensityToUnit_weight
#print axioms curvatureAreaDensity
#print axioms curvatureAreaDensity_weight
-- Phase 5, item 3: unconditional sup-norm vs L² on X_σ
#print axioms exists_margin_lipschitz
#print axioms sup_le_L2_unconditional
-- Phase 5 (continued): Theorem 2.2 in λ form
#print axioms exists_small_section_exp
#print axioms normAtPlace_scale
#print axioms lam_sectionLattice_le
-- Phase 5 (continued): hyperplane twists and Serre vanishing
#print axioms curveAmpleTwistMulIso
#print axioms divisorSheaf_nsmul_iso_twist
#print axioms h1_vanishing_of_hyperplane_multiple
#print axioms zhang_rank_growth
-- local removable singularity
#print axioms contDiffAt_log_norm_of_ne_zero
#print axioms log_norm_sub_order_eventually
#print axioms log_norm_add_order_smooth
