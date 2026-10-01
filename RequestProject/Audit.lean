-- NOTE: this file deliberately has no `module` header: Lean forbids `#print axioms` inside a module.
import RequestProject.Lattice.CompactCohomology
import RequestProject.Lattice.CompactDuality
import RequestProject.Lattice.ConeAlgebra
import RequestProject.Lattice.Counting
import RequestProject.Lattice.CrossPolytope
import RequestProject.Lattice.Defs
import RequestProject.Lattice.DeligneRR
import RequestProject.Lattice.Determinant
import RequestProject.Lattice.Dictionary
import RequestProject.Lattice.Dual
import RequestProject.Lattice.FiniteDuality
import RequestProject.Lattice.Flag
import RequestProject.Lattice.Frey
import RequestProject.Lattice.FreyCurve
import RequestProject.Lattice.FreyField
import RequestProject.Lattice.FreyModel
import RequestProject.Lattice.FrobeniusPole
import RequestProject.Lattice.Gaussian
import RequestProject.Lattice.GaussianQuotient
import RequestProject.Lattice.Generators
import RequestProject.Lattice.GraphCount
import RequestProject.Lattice.HonestEndpoints
import RequestProject.Lattice.JetIndex
import RequestProject.Lattice.JetTheta
import RequestProject.Lattice.Length
import RequestProject.Lattice.NoGo
import RequestProject.Lattice.NodeAlgebra
import RequestProject.Lattice.NormalForm
import RequestProject.Lattice.P1Regimes
import RequestProject.Lattice.Packing
import RequestProject.Lattice.PackingAsymp
import RequestProject.Lattice.Poisson
import RequestProject.Lattice.PositiveProbes
import RequestProject.Lattice.Profile
import RequestProject.Lattice.QuillenNoGo
import RequestProject.Lattice.Shear
import RequestProject.Lattice.Shifted
import RequestProject.Lattice.SmallGenerators
import RequestProject.Lattice.Soft
import RequestProject.Lattice.SoftDuality
import RequestProject.Lattice.SouleBridge
import RequestProject.Lattice.SouleCanonical
import RequestProject.Lattice.Strictness
import RequestProject.Lattice.Summable
import RequestProject.Lattice.ThetaRows
import RequestProject.Lattice.TraceLattice
import RequestProject.Lattice.Transference
import RequestProject.Lattice.VerticalHodge
import RequestProject.Arith.Codifferent
import RequestProject.Arith.RealChar
import RequestProject.Arith.TwoTermCone
import RequestProject.Arith.ReversedDual
import RequestProject.Arith.ConeDuality
import RequestProject.Arith.CodifferentDuality
import RequestProject.Arith.TorsionDuality
import RequestProject.Arith.MatrixDuality
import RequestProject.Arith.Tests
import RequestProject.Arith.ConeTopology
import RequestProject.Arith.ConeNaturality
import RequestProject.Geometry.P1MathlibAudit
import RequestProject.Geometry.P1Laurent
import RequestProject.Geometry.P1Cech
import RequestProject.Geometry.P1Cohomology
import RequestProject.Geometry.P1Residue
import RequestProject.Geometry.P1AbsoluteDuality
import RequestProject.Geometry.P1Dualizing
import RequestProject.Geometry.P1ArithmeticCohomology
import RequestProject.Geometry.P1Multiplication
import RequestProject.Geometry.P1Tests
import RequestProject.Geometry.TwoChartGluing
import RequestProject.Geometry.TwoChartMorphisms
import RequestProject.Geometry.TwoChartCharts
import RequestProject.Geometry.P1Scheme
import RequestProject.Geometry.P1Charts
import RequestProject.Geometry.P1Twist
import RequestProject.Geometry.P1TwistSections
import RequestProject.Geometry.P1TwistTensor
import RequestProject.Geometry.P1ActualCech
import RequestProject.Geometry.P1GeometricMultiplication
import RequestProject.Geometry.P1KaehlerSheaf
import RequestProject.Geometry.MayerVietorisBridge
import RequestProject.Geometry.P1GeometryAudit
import RequestProject.Geometry.P1GeometryTests
import RequestProject.SheafCohomology.H0Sections
import RequestProject.SheafCohomology.H1Criterion
import RequestProject.SheafCohomology.CechCriterion
import RequestProject.SheafCohomology.AffineCech
import RequestProject.SheafCohomology.SchemeCech
import RequestProject.SheafCohomology.TwoOpenSections
import RequestProject.SheafCohomology.MayerVietorisSections
import RequestProject.SheafCohomology.P1SheafCohomology
import RequestProject.SheafCohomology.P1SheafCohomologyCorollaries
import RequestProject.SheafCohomology.P1SheafCohomologyTests
import RequestProject.SheafCohomology.Flasque
import RequestProject.SheafCohomology.AffineCech2
import RequestProject.SheafCohomology.H2Vanishing
import RequestProject.SheafCohomology.MayerVietorisNaturality
import RequestProject.SheafCohomology.P1SheafCohomologyH2
import RequestProject.SheafCohomology.P1ScalarAction
import RequestProject.SheafCohomology.P1SheafLinear
import RequestProject.SheafCohomology.P1SheafDuality
import RequestProject.SheafCohomology.P1SheafArithmetic
import RequestProject.SheafCohomology.P1SheafRound3BTests
import RequestProject.Arith.TwoTermQuasiIso
import RequestProject.Arith.CompactConeQuasiIso
import RequestProject.Arith.QuasiIsoDuality
import RequestProject.Arith.QuasiIsoTests
import RequestProject.SheafCohomology.CoeffSheaf
import RequestProject.SheafCohomology.CoeffModule
import RequestProject.SheafCohomology.P1TwistCoeff
import RequestProject.SheafCohomology.P1TwistDinv
import RequestProject.SheafCohomology.P1ModelIndependence
import RequestProject.SheafCohomology.P1Round4ATests
import RequestProject.NumberField.CodifferentAudit
import RequestProject.NumberField.Codifferent
import RequestProject.SheafCohomology.CoeffLinear
import RequestProject.NumberField.P1Duality
import RequestProject.NumberField.Tests
import RequestProject.Curves.H1Coker
import RequestProject.Curves.FiniteCech
import RequestProject.Curves.FiniteAffineCover
import RequestProject.Curves.MayerVietorisGeneral
import RequestProject.Curves.CochainAlgebra
import RequestProject.Curves.LineBundleCech
import RequestProject.Curves.PerfectModel
import RequestProject.Curves.FiniteFreeModel
import RequestProject.Curves.GeometricModel
import RequestProject.Curves.RelativeCurve
import RequestProject.Curves.Refinement
import RequestProject.Curves.P1Tests
import RequestProject.Curves.CoherenceAudit
import RequestProject.BaseLinear.CechNaturality
import RequestProject.BaseLinear.SheafAction
import RequestProject.BaseLinear.SchemeAction
import RequestProject.BaseLinear.ProjectiveModel
import RequestProject.BaseLinear.OKModel
import RequestProject.BaseLinear.OKDuality
import RequestProject.BaseLinear.P1Regression
import RequestProject.BaseLinear.P1RegressionModels
import RequestProject.BaseLinear.Round4DTests

/-!
# Axiom audit

`#print axioms` for every public `theorem` of the `RequestProject.Lattice` modules and for every
principal endpoint (theorems and the explicit equivalences) of the `RequestProject.Arith` modules.
Building this file prints the axiom sets; the expected set is
`[propext, Classical.choice, Quot.sound]` (or a subset).
-/

-- ## New endpoints of this round (AC1–AC8)
#print axioms ArithCoh.codifferentDualEquiv
#print axioms ArithCoh.codifferentDualEquiv_naturality
#print axioms ArithCoh.codifferentDualEquiv_smul
#print axioms ArithCoh.codifferentDual_equiv_zDual
#print axioms ArithCoh.realChar_lift
#print axioms ArithCoh.torus_character_equiv_dual
#print axioms ArithCoh.torus_character_equiv_codifferentDual
#print axioms ArithCoh.realify_eq_zero_iff
#print axioms ArithCoh.compactConeD1_comp_compactConeD0
#print axioms ArithCoh.compactCone_h0
#print axioms ArithCoh.compactCone_h1_exact
#print axioms ArithCoh.compactCone_h2
#print axioms ArithCoh.ker_realMap_eq_range
#print axioms ArithCoh.chain_adjoint_d1
#print axioms ArithCoh.chain_adjoint_d0
#print axioms ArithCoh.zRevH0_equiv_dual_free
#print axioms ArithCoh.codifferentDualEquiv_revD
#print axioms ArithCoh.revH0_equiv_zModel
#print axioms ArithCoh.revH1_equiv_zModel
#print axioms ArithCoh.revH0_equiv_codifferentDual_free
#print axioms ArithCoh.h2_duality
#print axioms ArithCoh.h1_duality
#print axioms ArithCoh.h0_duality
#print axioms ArithCoh.h1CharOf_surjective
#print axioms ArithCoh.h1CharOf_injective_mod
#print axioms ArithCoh.free_int_of_projective
#print axioms ArithCoh.compactCone_pontryagin_duality_h0
#print axioms ArithCoh.compactCone_pontryagin_duality_h1
#print axioms ArithCoh.compactCone_pontryagin_duality_h2
#print axioms ArithCoh.compactCone_pontryagin_duality
#print axioms ArithCoh.torsion_character_equiv
#print axioms ArithCoh.torsionPairing_eq
#print axioms ArithCoh.revH1_exact
#print axioms ArithCoh.matrix_torsion_character_equiv
#print axioms ArithCoh.isClosed_range_realify
#print axioms ArithCoh.torus_t2Space
#print axioms ArithCoh.torus_compactSpace
#print axioms ArithCoh.continuous_h1Incl
#print axioms ArithCoh.continuous_h1Proj
#print axioms ArithCoh.continuous_h2Map
#print axioms ArithCoh.compactCone_h2_compactSpace
#print axioms ArithCoh.compactCone_h2_homeomorph
#print axioms ArithCoh.compactCone_h2_t2Space
#print axioms ArithCoh.compactCone_h1_compactSpace
#print axioms ArithCoh.compactCone_h1_t2Space
#print axioms ArithCoh.kerTorus_compact_t2
#print axioms ArithCoh.freeTorus_compact_t2
#print axioms ArithCoh.h1Incl_isClosedEmbedding
#print axioms ArithCoh.Tests.mulN_card_H1
#print axioms ArithCoh.Tests.mulN_card_revH1
#print axioms ArithCoh.Tests.mulN_H2_trivial
#print axioms ArithCoh.Tests.mulN_revH0_trivial
#print axioms ArithCoh.Tests.mulN_pairing
#print axioms ArithCoh.Tests.rect_pairing
#print axioms ArithCoh.Tests.dZ0_h1
#print axioms ArithCoh.Tests.d0Z_h2
#print axioms ArithCoh.Tests.dZZ_h1
#print axioms ArithCoh.Tests.dZZ_h2
#print axioms ArithCoh.frey_exists_stable_test_tuple_pairwise
#print axioms ArithCoh.frey_test_value_avoids
#print axioms ArithCoh.relative_drr_from_quadraticity
#print axioms ArithCoh.soule_canonical_from_soule_input
#print axioms ArithCoh.frey_genus_from_riemann_hurwitz
#print axioms ArithCoh.frey_stability_from_max_subline_input
#print axioms ArithCoh.quillen_nogo_from_anomaly_formula

-- ## Previously existing public theorems (RequestProject.Lattice)
-- CompactCohomology.lean
#print axioms ArithCoh.compact_cohomology
-- CompactDuality.lean
#print axioms ArithCoh.character_lift
#print axioms ArithCoh.characters_of_trivial
-- ConeAlgebra.lean
#print axioms ArithCoh.coneD1_coneD0
#print axioms ArithCoh.coneCompare_chain
#print axioms ArithCoh.chain_adjoint
#print axioms ArithCoh.torus_contraction
-- Counting.lean
#print axioms ArithCoh.count_sandwich
#print axioms ArithCoh.abs_log_count_sub_le
#print axioms ArithCoh.log_count_asymp
-- CrossPolytope.lean
#print axioms ArithCoh.cross_polytope_volume_bound
#print axioms ArithCoh.cross_polytope_bound
-- DeligneRR.lean
#print axioms ArithCoh.relative_drr
#print axioms ArithCoh.quad_zsmul
#print axioms ArithCoh.quad_zsmul_degree
#print axioms ArithCoh.absolute_drr_degree
-- Determinant.lean
#print axioms ArithCoh.torsion_det_calibration
#print axioms ArithCoh.lineDeg_rescale
#print axioms ArithCoh.lineDeg_pow
#print axioms ArithCoh.quillen_euler
#print axioms ArithCoh.horizontal_probe
#print axioms ArithCoh.deligne_anomaly
-- Dictionary.lean
#print axioms ArithCoh.vanishing_of_generation
#print axioms ArithCoh.generation_of_vanishing
#print axioms ArithCoh.vanishing_generation_iff
-- Dual.lean
#print axioms ArithCoh.dualLattice_dualLattice
-- FiniteDuality.lean
#print axioms ArithCoh.charToComplex_bijective
#print axioms ArithCoh.card_characters
#print axioms ArithCoh.compact_discrete_torsion_duality
-- Flag.lean
#print axioms ArithCoh.flag_disintegration
#print axioms ArithCoh.flag_disintegration_lattice
-- Frey.lean
#print axioms ArithCoh.frey_inverse
#print axioms ArithCoh.frey_residues_of_poly
#print axioms ArithCoh.freyT_det
#print axioms ArithCoh.frey_plane_congruences
#print axioms ArithCoh.frey_residue_lattice
#print axioms ArithCoh.freyT_smith
-- FreyCurve.lean
#print axioms ArithCoh.frey_affine_smooth
#print axioms ArithCoh.frey_smooth_at_infinity
#print axioms ArithCoh.frey_genus
#print axioms ArithCoh.frey_orders_at_infinity
#print axioms ArithCoh.frey_bicanonical_independent
#print axioms ArithCoh.frey_bicanonical_dim
#print axioms ArithCoh.divisor_kernel_basis
#print axioms ArithCoh.divisor_kernel_transition
#print axioms ArithCoh.frey_forced_zeros
#print axioms ArithCoh.frey_max_subline_degree
#print axioms ArithCoh.frey_stability
-- FreyField.lean
#print axioms ArithCoh.finrank_adjoin_sqrt_le
#print axioms ArithCoh.frey_field_degree
#print axioms ArithCoh.frey_field_degree_complex
-- FreyModel.lean
#print axioms ArithCoh.frey_inner_chart
#print axioms ArithCoh.frey_outer_component
#print axioms ArithCoh.frey_node_units
#print axioms ArithCoh.frey_boundary_module
#print axioms ArithCoh.squarefree_dvd_radical
#print axioms ArithCoh.squarefree_parts_dvd_radical
#print axioms ArithCoh.frey_field_cost
#print axioms ArithCoh.frey_scaling_exponents
#print axioms ArithCoh.frey_test_tuple_residues
#print axioms ArithCoh.frey_exists_stable_test_tuple
#print axioms ArithCoh.frey_scale_comparison
-- FrobeniusPole.lean
#print axioms ArithCoh.frobDelta_div_of_isUnit
#print axioms ArithCoh.frobDelta_pole
-- Gaussian.lean
#print axioms ArithCoh.poisson_gaussian_shift
#print axioms ArithCoh.theta_poisson
#print axioms ArithCoh.lattice_riemann_roch
#print axioms ArithCoh.shifted_theta_le
-- GaussianQuotient.lean
#print axioms ArithCoh.gaussian_quotient
#print axioms ArithCoh.average_lifting
#print axioms ArithCoh.smoothing_defect
-- Generators.lean
#print axioms ArithCoh.generators_of_independent
-- GraphCount.lean
#print axioms ArithCoh.range_graphBoundary
#print axioms ArithCoh.card_edges_eq
#print axioms ArithCoh.cycle_b1
-- JetIndex.lean
#print axioms ArithCoh.card_monomials_deg
#print axioms ArithCoh.jet_length
#print axioms ArithCoh.jet_index_bound
-- JetTheta.lean
#print axioms ArithCoh.jet_theta_bounds
#print axioms ArithCoh.jet_theta_tendsto_zero
#print axioms ArithCoh.jet_theta_tendsto_atTop
-- Length.lean
#print axioms ArithCoh.length_nogo
-- NoGo.lean
#print axioms ArithCoh.generators_dual_minimum
#print axioms ArithCoh.hard_rationality
#print axioms ArithCoh.hard_rationality_example
#print axioms ArithCoh.dimension_nogo
-- NodeAlgebra.lean
#print axioms ArithCoh.syzygy_regular_sequence
#print axioms ArithCoh.nodeCotangentMap_ker_range
#print axioms ArithCoh.nodal_component_degree
-- NormalForm.lean
#print axioms ArithCoh.exists_isCompl_of_projective_quotient
#print axioms ArithCoh.projective_normal_form
#print axioms ArithCoh.uct_H0
#print axioms ArithCoh.uct_H1
-- P1Regimes.lean
#print axioms ArithCoh.p1ThetaH1_ge
#print axioms ArithCoh.p1ThetaH1_asymp
#print axioms ArithCoh.tendsto_pow_mul_of_double_exp
#print axioms ArithCoh.not_eventually_pos_lower_of_double_exp
-- Packing.lean
#print axioms ArithCoh.theta_tail_le_temp
#print axioms ArithCoh.theta_tail_le
-- PackingAsymp.lean
#print axioms ArithCoh.theta_vanishing_of_first_minimum
-- Poisson.lean
#print axioms ArithCoh.tsum_eq_tsum_fourier
-- PositiveProbes.lean
#print axioms ArithCoh.vertical_slope
#print axioms ArithCoh.vertical_nonneg_iff_slope_zero
#print axioms ArithCoh.component_serre
#print axioms ArithCoh.nodal_h1_iso
#print axioms ArithCoh.curvature_response
#print axioms ArithCoh.nonneg_iff_forall_bump
#print axioms ArithCoh.sup_norm_envelope
#print axioms ArithCoh.recognition
#print axioms ArithCoh.effective_intersection
#print axioms ArithCoh.intersection_nonneg_of_eventually
-- Profile.lean
#print axioms ArithCoh.tendsto_theta_atTop
#print axioms ArithCoh.hasDerivAt_theta
#print axioms ArithCoh.hasDerivAt_log_theta
#print axioms ArithCoh.effDim_add_effDim_dual
#print axioms ArithCoh.effDim_le_rank
#print axioms ArithCoh.tendsto_effDim_atTop
#print axioms ArithCoh.tendsto_effDim_nhdsGT
#print axioms ArithCoh.integrableOn_effDim_div_and_h0_eq
#print axioms ArithCoh.integrated_dimension_identity
#print axioms ArithCoh.h0_le_of_effDim_le
#print axioms ArithCoh.renormalized_no_constraint
#print axioms ArithCoh.renormalized_matched
#print axioms ArithCoh.matched_rank_comparison
#print axioms ArithCoh.effDim_scaleLattice
#print axioms ArithCoh.effDim_orthogonal_sum
-- QuillenNoGo.lean
#print axioms ArithCoh.quillenAnomaly_eq_of
#print axioms ArithCoh.quillen_nogo
-- Shear.lean
#print axioms ArithCoh.shear_descent
-- Shifted.lean
#print axioms ArithCoh.shifted_theta_lt
-- SmallGenerators.lean
#print axioms ArithCoh.small_generators
#print axioms ArithCoh.theta_serre
-- Soft.lean
#print axioms ArithCoh.soft_order
-- SoftDuality.lean
#print axioms ArithCoh.soft_duality
-- SouleBridge.lean
#print axioms ArithCoh.point_upper
#print axioms ArithCoh.soule_serre
-- SouleCanonical.lean
#print axioms ArithCoh.soule_canonical_bounds
#print axioms ArithCoh.canonical_minimum_limit
-- Strictness.lean
#print axioms ArithCoh.liftFilt_le_intrFilt
#print axioms ArithCoh.strictness_example
-- Summable.lean
#print axioms ArithCoh.summable_gaussian_moment
#print axioms ArithCoh.summable_gaussian
#print axioms ArithCoh.summable_gaussian_moment'
-- ThetaRows.lean
#print axioms ArithCoh.numerical_degree_reversal
#print axioms ArithCoh.theta_euler
-- TraceLattice.lean
#print axioms ArithCoh.trace_dual_functional
#print axioms ArithCoh.codifferent_functional
#print axioms ArithCoh.covol_degree
#print axioms ArithCoh.card_quotient_range_mulVecLin
#print axioms ArithCoh.uct_torsion_card
#print axioms ArithCoh.frey_boundary_index
#print axioms ArithCoh.discr_mul_codifferent
-- Transference.lean
#print axioms ArithCoh.exists_mem_norm_sub_le
#print axioms ArithCoh.successiveMinimum_le_two_mul
#print axioms ArithCoh.transference
-- VerticalHodge.lean
#print axioms ArithCoh.vertical_self_intersection
#print axioms ArithCoh.vertical_self_intersection_nonpos
#print axioms ArithCoh.vertical_self_intersection_eq_zero_iff

-- ## Round 2: the standard two-chart model of ℙ¹_R (G1–G12)
#print axioms ArithCoh.P1.res0_apply
#print axioms ArithCoh.P1.resInf_apply
#print axioms ArithCoh.P1.laurent_eq_sum_single
#print axioms ArithCoh.P1Cech.cechD_coeff
#print axioms ArithCoh.P1Cech.mem_H0_iff
#print axioms ArithCoh.P1Cech.mem_range_cechD_iff
#print axioms ArithCoh.P1Cech.ringCechD_eq
#print axioms ArithCoh.P1Cech.h0Equiv
#print axioms ArithCoh.P1Cech.h1Equiv
#print axioms ArithCoh.P1Cech.h0Basis_apply
#print axioms ArithCoh.P1Cech.h1Basis_apply
#print axioms ArithCoh.P1Cech.ker_h1CoordC
#print axioms ArithCoh.P1Cech.H0_eq_bot
#print axioms ArithCoh.P1Cech.H1_subsingleton
#print axioms ArithCoh.P1Cech.cech_O_nonneg
#print axioms ArithCoh.P1Cech.cech_O_neg_one
#print axioms ArithCoh.P1Cech.cech_O_le_neg_two
#print axioms ArithCoh.P1Cech.homotopy_C0
#print axioms ArithCoh.P1Cech.homotopy_C1
#print axioms ArithCoh.P1Cech.cech_deformation_retract
#print axioms ArithCoh.P1Cech.resPairC_eq_residue
#print axioms ArithCoh.P1Cech.serrePairing
#print axioms ArithCoh.P1Cech.serrePairing'
#print axioms ArithCoh.P1Cech.serrePairing_basis
#print axioms ArithCoh.P1Cech.serrePairing_left_nondegenerate
#print axioms ArithCoh.P1Cech.serrePairing_right_nondegenerate
#print axioms ArithCoh.P1Cech.bijective_of_coord_pairing
#print axioms ArithCoh.P1Cech.serreDualityH1
#print axioms ArithCoh.P1Cech.serreDualityH0
#print axioms ArithCoh.P1Cech.absoluteSerreDuality
#print axioms ArithCoh.P1Cech.absoluteSerreDuality_mk
#print axioms ArithCoh.P1Cech.absoluteSerreDuality_eq
#print axioms ArithCoh.P1Cech.h1TensorEquiv
#print axioms ArithCoh.P1Cech.h1TensorEquiv_basis
#print axioms ArithCoh.P1Cech.absoluteSerreDuality_tensor
#print axioms ArithCoh.P1Omega.dy_eq
#print axioms ArithCoh.P1Omega.resInfΩ_D
#print axioms ArithCoh.P1Omega.cechOmega_frame
#print axioms ArithCoh.P1Omega.omegaH0Equiv
#print axioms ArithCoh.P1Omega.omegaH1Equiv
#print axioms ArithCoh.P1Omega.omegaTrace
#print axioms ArithCoh.P1Omega.omegaTrace_mk
#print axioms ArithCoh.P1Omega.omegaH0_eq_bot
#print axioms ArithCoh.P1Omega.serrePairing_eq_trace
#print axioms ArithCoh.P1Cech.p1H0cmp_eq_bot
#print axioms ArithCoh.P1Cech.p1H1cmp_equiv
#print axioms ArithCoh.P1Cech.p1H2cmp_equiv
#print axioms ArithCoh.P1Cech.p1_compact_nonneg
#print axioms ArithCoh.P1Cech.p1_compact_neg_one
#print axioms ArithCoh.P1Cech.p1_compact_le_neg_two
#print axioms ArithCoh.P1Cech.p1Cech_compact_duality_h0
#print axioms ArithCoh.P1Cech.p1Cech_compact_duality_h1
#print axioms ArithCoh.P1Cech.p1Cech_compact_duality_h2
#print axioms ArithCoh.P1Cech.p1Cech_compact_duality
#print axioms ArithCoh.P1Cech.p1Cech_compact_duality_h1_symm_mk
#print axioms ArithCoh.P1Cech.p1Cech_compact_duality_h2_symm_mk
#print axioms ArithCoh.compactCone_pontryagin_duality_natural_h1
#print axioms ArithCoh.compactCone_pontryagin_duality_natural_h2
#print axioms ArithCoh.compactCone_pontryagin_duality_natural
#print axioms ArithCoh.P1Cech.cechD_comp_mulC0
#print axioms ArithCoh.P1Cech.p1_multiplication_natural
#print axioms ArithCoh.P1Tests.residue_one_xinv
#print axioms ArithCoh.P1Tests.gram_O2_Ominus4
#print axioms ArithCoh.P1Tests.gaussian_absolute_pairing
#print axioms ArithCoh.P1Cech.serrePairing_flip_bijective
#print axioms ArithCoh.P1Cech.serrePairing'_bijective
-- Round 3A: actual ℙ¹ geometry
#print axioms ArithCoh.Geom.twoChart_isSheaf
#print axioms ArithCoh.Geom.twoChartOneIso
#print axioms ArithCoh.P1Geom.chartEquiv
#print axioms ArithCoh.P1Geom.overlapEquiv
#print axioms ArithCoh.P1Geom.overlapEquiv_resLeft
#print axioms ArithCoh.P1Geom.overlapEquiv_resRight
#print axioms ArithCoh.P1Geom.P1_cover
#print axioms ArithCoh.P1Geom.chartSchemeIso₀
#print axioms ArithCoh.P1Geom.chartSchemeIso₁
#print axioms ArithCoh.P1Geom.overlapSchemeIso
#print axioms ArithCoh.P1Geom.secEquiv₀₁_res₀
#print axioms ArithCoh.P1Geom.secEquiv₀₁_res₁
#print axioms ArithCoh.P1Geom.P1Twist
#print axioms ArithCoh.P1Geom.P1Twist_restrict_U₀
#print axioms ArithCoh.P1Geom.P1Twist_restrict_U₁
#print axioms ArithCoh.P1Geom.P1Twist_transition
#print axioms ArithCoh.P1Geom.P1Twist_zero_iso
#print axioms ArithCoh.P1Geom.twistMul_res
#print axioms ArithCoh.P1Geom.twistMul_sec₀
#print axioms ArithCoh.P1Geom.twistMul_sec₁
#print axioms ArithCoh.P1Geom.twistMul_sec₀₁
#print axioms ArithCoh.P1Geom.twistMul_frame_bijective₀
#print axioms ArithCoh.P1Geom.twistDualPairing_sec₀
#print axioms ArithCoh.P1Geom.twistDualPairing_sec₁
#print axioms ArithCoh.P1Geom.twist_res₀
#print axioms ArithCoh.P1Geom.twist_res₁
#print axioms ArithCoh.P1Geom.geometricCechD_eq_cechD
#print axioms ArithCoh.P1Geom.geometric_multiplication_agrees_with_P1Multiplication
#print axioms ArithCoh.P1Geom.geomMul_comm_geometricCechD
#print axioms ArithCoh.P1Geom.kaehlerCoeff_eq
#print axioms ArithCoh.P1Geom.kaehler_twist_compat
#print axioms ArithCoh.P1Geom.P1Kaehler_iso_twist
#print axioms ArithCoh.P1Geom.actualStandardCechIso
#print axioms ArithCoh.P1Geom.actualH0Equiv
#print axioms ArithCoh.P1Geom.actualH1Equiv
#print axioms ArithCoh.MayerVietorisBridge.delta_surjective
#print axioms ArithCoh.MayerVietorisBridge.ker_delta_eq_range
#print axioms ArithCoh.MayerVietorisBridge.H1EquivCokernel
#print axioms ArithCoh.MayerVietorisBridge.range_toBiprod_eq_ker
#print axioms ArithCoh.P1Geom.Tests.sectionX₀
#print axioms ArithCoh.P1Geom.Tests.sectionX₁
#print axioms ArithCoh.P1Geom.Tests.globalSecMk_U₀
#print axioms ArithCoh.P1Geom.Tests.globalSecMk_U₁
-- Round 3B: actual sheaf cohomology
#print axioms ArithCoh.SheafCoh.H0AddEquiv
#print axioms ArithCoh.SheafCoh.H0AddEquiv_comp_mk₀
#print axioms ArithCoh.SheafCoh.H0AddEquiv_naturality
#print axioms ArithCoh.SheafCoh.H1_subsingleton_of_surjective
#print axioms ArithCoh.SheafCoh.sections_g_surjective_of_cechRefinable
#print axioms ArithCoh.SheafCoh.H1_subsingleton_of_cechRefinable
#print axioms ArithCoh.SheafCoh.affine_cech_cocycle_is_coboundary
#print axioms ArithCoh.SheafCoh.cechRefinable_of_trivialOn_affine
#print axioms ArithCoh.SheafCoh.H1_subsingleton_of_trivialOn_affine
#print axioms ArithCoh.SheafCoh.twoOpenSectionsEquiv
#print axioms ArithCoh.SheafCoh.H0_union_equiv
#print axioms ArithCoh.SheafCoh.map_range_fromBiprod
#print axioms ArithCoh.SheafCoh.H1_union_equiv
#print axioms ArithCoh.SheafCoh.addCommGrpCat_isGrothendieckAbelian
#print axioms ArithCoh.P1Geom.trivialOn₀
#print axioms ArithCoh.P1Geom.trivialOn₁
#print axioms ArithCoh.P1Geom.P1Twist_H1_U₀_eq_zero
#print axioms ArithCoh.P1Geom.P1Twist_H1_U₁_eq_zero
#print axioms ArithCoh.P1Geom.P1Twist_sheafH0_equiv
#print axioms ArithCoh.P1Geom.P1Twist_sheafH1_equiv
#print axioms ArithCoh.P1Geom.P1Twist_sheafH0_free
#print axioms ArithCoh.P1Geom.P1Twist_sheafH1_free
#print axioms ArithCoh.P1Geom.P1Twist_sheafH0_eq_zero
#print axioms ArithCoh.P1Geom.P1Twist_sheafH1_eq_zero
#print axioms ArithCoh.P1Geom.P1Kaehler_sheafH1_equiv
#print axioms ArithCoh.P1Geom.P1Kaehler_sheafH0_eq_zero
-- Round 3B (continued): affine H² vanishing, H²(ℙ¹)=0, linearity, duality, A6
#print axioms ArithCoh.SheafCoh.injective_sres_surjective
#print axioms ArithCoh.SheafCoh.cechH1Trivial_of_flasque
#print axioms ArithCoh.SheafCoh.cechH1Trivial_of_injective
#print axioms ArithCoh.SheafCoh.affine_cech2_cocycle_is_coboundary
#print axioms ArithCoh.SheafCoh.H2_subsingleton_of_injective_quotient
#print axioms ArithCoh.SheafCoh.cechRefinable_quotient_of_trivialOn_affine
#print axioms ArithCoh.SheafCoh.H2_subsingleton_of_trivialOn_affine
#print axioms ArithCoh.SheafCoh.H'map
#print axioms ArithCoh.SheafCoh.H2_union_subsingleton
#print axioms ArithCoh.SheafCoh.H0_union_equiv_naturality
#print axioms ArithCoh.SheafCoh.δ_naturality
#print axioms ArithCoh.SheafCoh.H1_union_equiv_naturality
#print axioms ArithCoh.P1Geom.P1Twist_H1_U₀₁_eq_zero
#print axioms ArithCoh.P1Geom.P1Twist_H2_U₀_eq_zero
#print axioms ArithCoh.P1Geom.P1Twist_H2_U₁_eq_zero
#print axioms ArithCoh.P1Geom.P1Twist_sheafH2_eq_zero
#print axioms ArithCoh.P1Geom.twistH'Module
#print axioms ArithCoh.P1Geom.scalMul_C0
#print axioms ArithCoh.P1Geom.scalMul_C1
#print axioms ArithCoh.P1Geom.P1Twist_sheafH0_equiv_naturality
#print axioms ArithCoh.P1Geom.P1Twist_sheafH1_equiv_naturality
#print axioms ArithCoh.P1Geom.P1Twist_sheafH0_linearEquiv
#print axioms ArithCoh.P1Geom.P1Twist_sheafH1_linearEquiv
#print axioms ArithCoh.P1Geom.sheafH0_geomMul
#print axioms ArithCoh.P1Geom.sheafH1_geomMul
#print axioms ArithCoh.P1Geom.sheafH0_coeff
#print axioms ArithCoh.P1Geom.sheafH1_coeff
#print axioms ArithCoh.P1Geom.sheafCohomology_nonneg
#print axioms ArithCoh.P1Geom.sheafCohomology_neg_one
#print axioms ArithCoh.P1Geom.sheafCohomology_le_neg_two
#print axioms ArithCoh.P1Geom.p1GlobalCohomologyComplex_computes_sheafCohomology
#print axioms ArithCoh.P1Geom.sheafSerrePairing
#print axioms ArithCoh.P1Geom.sheafSerrePairing_mk
#print axioms ArithCoh.P1Geom.sheafSerreDualityH1
#print axioms ArithCoh.P1Geom.sheafSerreDualityH1_apply
#print axioms ArithCoh.P1Geom.sheafSerrePairing_flip_bijective
#print axioms ArithCoh.P1Geom.sheafSerreDualityH0
#print axioms ArithCoh.P1Geom.sheafSerreDualityH0_apply
#print axioms ArithCoh.P1Geom.sheafSerrePairing_basis
#print axioms ArithCoh.P1Geom.sheafAbsoluteSerreDuality
#print axioms ArithCoh.P1Geom.sheafAbsoluteSerreDuality_tmul
#print axioms ArithCoh.P1Geom.H0ar_eq
#print axioms ArithCoh.P1Geom.H1ar_eq
#print axioms ArithCoh.P1Geom.H2ar_eq
#print axioms ArithCoh.P1Geom.p1ArithDuality_h0
#print axioms ArithCoh.P1Geom.p1ArithDuality_h1
#print axioms ArithCoh.P1Geom.p1ArithDuality_h2
#print axioms ArithCoh.P1Geom.p1_arithmetic_serre_duality
#print axioms ArithCoh.P1Geom.serrePairing_h1TensorEquiv
#print axioms ArithCoh.P1Geom.p1ArithDuality_h1_symm_tmul
#print axioms ArithCoh.P1Round3BTests.sheafH1_Ominus2_generator_coeff
#print axioms ArithCoh.P1Round3BTests.sheafH1_Ominus2_generator_cech
#print axioms ArithCoh.P1Round3BTests.sheaf_residue_one_xinv
#print axioms ArithCoh.P1Round3BTests.sheaf_gram_O2_Ominus4
#print axioms ArithCoh.P1Round3BTests.sheaf_gaussian_absolute_pairing
-- Round 4A: representative independence (D1, D2), genuine coefficient sheaves (C1-C4), M1
#print axioms ArithCoh.TwoTermHom.H0map_id
#print axioms ArithCoh.TwoTermHom.H0map_comp
#print axioms ArithCoh.TwoTermHom.H1map_id
#print axioms ArithCoh.TwoTermHom.H1map_comp
#print axioms ArithCoh.H0map_eq_of_homotopy
#print axioms ArithCoh.H1map_eq_of_homotopy
#print axioms ArithCoh.isQuasiIso_id
#print axioms ArithCoh.IsQuasiIso.comp
#print axioms ArithCoh.IsQuasiIso.of_homotopy
#print axioms ArithCoh.TwoTermHomotopyEquiv.isQuasiIso
#print axioms ArithCoh.bijective_of_shortExact
#print axioms ArithCoh.TwoTermHom.coneMap_comm0
#print axioms ArithCoh.TwoTermHom.coneMap_comm1
#print axioms ArithCoh.TwoTermHom.cmp0_bijective
#print axioms ArithCoh.TwoTermHom.cmp1_bijective
#print axioms ArithCoh.TwoTermHom.cmp2_bijective
#print axioms ArithCoh.TwoTermHom.cmp1_h1Incl
#print axioms ArithCoh.TwoTermHom.h1Proj_cmp1
#print axioms ArithCoh.TwoTermHom.h2Map_cmp2
#print axioms ArithCoh.TwoTermHom.cmp1_eq_of_homotopy
#print axioms ArithCoh.TwoTermHom.cmp2_eq_of_homotopy
#print axioms ArithCoh.compactCone_equiv_of_quasiIso
#print axioms ArithCoh.compactConeEquiv1_h1Incl
#print axioms ArithCoh.h1Proj_compactConeEquiv1
#print axioms ArithCoh.compactCone_h2_compactConeEquiv2
#print axioms ArithCoh.compactConeEquiv_id
#print axioms ArithCoh.compactConeEquiv_comp
#print axioms ArithCoh.compactConeEquivOfHomotopyEquiv
#print axioms ArithCoh.compactConeHomeomorph1
#print axioms ArithCoh.compactConeHomeomorph2
#print axioms ArithCoh.compactCone_duality_square_h1
#print axioms ArithCoh.compactCone_duality_square_h2
#print axioms ArithCoh.compactCone_duality_quasiIso_natural
#print axioms ArithCoh.QuasiIsoTests.basisChange_isQuasiIso
#print axioms ArithCoh.QuasiIsoTests.contractibleSummandEquiv
#print axioms ArithCoh.QuasiIsoTests.contractibleIncl_isQuasiIso
#print axioms ArithCoh.QuasiIsoTests.torsion_preserved
#print axioms ArithCoh.QuasiIsoTests.p1CechRetract
#print axioms ArithCoh.SheafCoh.coeffPresheaf_isSheaf
#print axioms ArithCoh.SheafCoh.coeffH'Hom_bijective
#print axioms ArithCoh.SheafCoh.coeffSheaf_H'_subsingleton
#print axioms ArithCoh.tensorToHomDual_bijective
#print axioms ArithCoh.SheafCoh.coeffModule
#print axioms ArithCoh.SheafCoh.coeffModuleDualSelfIso
#print axioms ArithCoh.P1Geom.P1TwistCoeff
#print axioms ArithCoh.P1Geom.P1TwistCoeff_self_iso
#print axioms ArithCoh.P1Geom.coeffSec₀
#print axioms ArithCoh.P1Geom.coeffSec₁
#print axioms ArithCoh.P1Geom.coeffSec₀₁
#print axioms ArithCoh.P1Geom.P1TwistCoeff_cechD
#print axioms ArithCoh.P1Geom.P1TwistCoeff_sheafH2_eq_zero
#print axioms ArithCoh.P1Geom.P1TwistCoeff_sheafH_equiv
#print axioms ArithCoh.P1Geom.P1TwistCoeff_sheafH_equiv_tensorWith
#print axioms ArithCoh.P1Geom.P1TwistCoeff_free_sheafH_equiv
#print axioms ArithCoh.P1Geom.dinv_projective_of_generator
#print axioms ArithCoh.P1Geom.sheafH_Dinv_geometric
#print axioms ArithCoh.P1Geom.P1TwistDinv_sheafH2_eq_zero
#print axioms ArithCoh.P1Geom.sheafH_Dinv_geometric_tensorWith
#print axioms ArithCoh.P1Geom.p1_arithmetic_serre_duality_coeff
#print axioms ArithCoh.P1Geom.p1ArithDualityCoeff_h1_symm_tensorWith
#print axioms ArithCoh.P1Geom.p1_arithmeticCohomology_independent_of_model
#print axioms ArithCoh.P1Geom.modelDualityCoeff1_dualCmp1
#print axioms ArithCoh.P1Geom.modelDualityCoeff2_dualCmp2
#print axioms ArithCoh.P1Geom.modelDuality_round1_compat
#print axioms ArithCoh.P1Geom.Round4ATests.coeffSelfCohomology
#print axioms ArithCoh.P1Geom.Round4ATests.coeffFreeH0
#print axioms ArithCoh.P1Geom.Round4ATests.dinvCohomologyOfGenerator
#print axioms ArithCoh.P1Geom.Round4ATests.dinvH1MinusTwo
#print axioms ArithCoh.P1Geom.Round4ATests.contractibleProj_isQuasiIso

-- Round 4B: number-field codifferent (N1–N4), linear comparison (N5), P¹/𝓞_K duality (N6, N7)
#print axioms ArithCoh.NF.tracePairing
#print axioms ArithCoh.NF.tracePairing_apply
#print axioms ArithCoh.NF.mem_codifferent_iff
#print axioms ArithCoh.NF.codifferent_ne_zero
#print axioms ArithCoh.NF.traceFunctional_injective
#print axioms ArithCoh.NF.traceFunctional_surjective
#print axioms ArithCoh.NF.codifferentEquivZDual
#print axioms ArithCoh.NF.codifferentEquivZDual_apply
#print axioms ArithCoh.NF.codifferent_isUnit
#print axioms ArithCoh.NF.codiffSub_isUnit
#print axioms ArithCoh.NF.codiffSub_invertible
#print axioms ArithCoh.NF.dinv_invertible
#print axioms ArithCoh.NF.dinv_projective
#print axioms ArithCoh.NF.dinv_finite
#print axioms ArithCoh.NF.dinv_finitePresentation
#print axioms ArithCoh.NF.dinv_finrank_baseChange
#print axioms ArithCoh.NF.dinv_rank_eq_one
#print axioms ArithCoh.NF.dinv_finrank_eq_one
#print axioms ArithCoh.NF.numberField_codifferentDualEquiv
#print axioms ArithCoh.NF.traceDualToZDual_apply
#print axioms ArithCoh.NF.traceDualEquiv_eq_round1
#print axioms ArithCoh.NF.traceDualEquiv_apply
#print axioms ArithCoh.SheafCoh.coeffAction
#print axioms ArithCoh.SheafCoh.coeffAct_comp_evalHom
#print axioms ArithCoh.SheafCoh.SheafRAction.h'Module
#print axioms ArithCoh.P1Geom.twistCoeffH'Module
#print axioms ArithCoh.P1Geom.P1TwistCoeff_sheafH_equiv_smul
#print axioms ArithCoh.P1Geom.P1TwistCoeff_sheafH_linearEquiv
#print axioms ArithCoh.NF.sheafH_DinvOK_linearEquiv
#print axioms ArithCoh.NF.sheafH_DinvOK_linearEquiv_apply
#print axioms ArithCoh.NF.p1NFDuality_h0
#print axioms ArithCoh.NF.p1NFDuality_h1
#print axioms ArithCoh.NF.p1NFDuality_h2
#print axioms ArithCoh.NF.p1_numberField_arithmetic_duality_of_topology
#print axioms ArithCoh.NF.p1_numberField_arithmetic_duality
#print axioms ArithCoh.NF.traceResidueFunctional_apply
#print axioms ArithCoh.NF.traceResidueFunctional_laurent
#print axioms ArithCoh.NF.traceResidueFunctional_eq_round1
#print axioms ArithCoh.NF.p1NFDuality_h1_symm_codifferent
#print axioms ArithCoh.NFTests.dinvRatEquiv
#print axioms ArithCoh.NFTests.dinvRatIntEquiv
#print axioms ArithCoh.NFTests.dinvRatIntEquiv_apply
#print axioms ArithCoh.NFTests.sheafH_DinvRat_linearEquiv
#print axioms ArithCoh.NFTests.p1_rat_arithmetic_duality
-- Round 4C
#print axioms ArithCoh.Curves.isAffineOpen_inf_of_isSeparated
#print axioms ArithCoh.Curves.FiniteAffineCover.isAffine_inf
#print axioms ArithCoh.Curves.FiniteAffineCover.isAffine_inf₃
#print axioms ArithCoh.Curves.affine_vanishing_H1
#print axioms ArithCoh.Curves.affine_vanishing_H2
#print axioms ArithCoh.Curves.inter_vanishing
#print axioms ArithCoh.Curves.mayerVietoris_exact
#print axioms ArithCoh.Curves.mayerVietoris_H0_left_exact
#print axioms ArithCoh.Curves.mayerVietoris_H0_equiv
#print axioms ArithCoh.Curves.mayerVietoris_H1_equiv
#print axioms ArithCoh.Curves.mayerVietoris_H2_eq_zero
#print axioms ArithCoh.Curves.mayerVietoris_H2_eq_zero_of_isSeparated
#print axioms ArithCoh.SheafCoh.H1_equiv_coker_sections
#print axioms ArithCoh.SheafCoh.sections_g_surjective_of_H1_subsingleton
#print axioms ArithCoh.SheafCoh.cechD1_cechD0
#print axioms ArithCoh.SheafCoh.cechH0_equiv_sections
#print axioms ArithCoh.SheafCoh.cechH0_equiv_sheafH0
#print axioms ArithCoh.SheafCoh.cechH1_equiv_sheafH1
#print axioms ArithCoh.Curves.cover_cechH0_equiv
#print axioms ArithCoh.Curves.cover_cechH1_equiv
#print axioms ArithCoh.Curves.frame_change
#print axioms ArithCoh.Curves.transFn_cocycle
#print axioms ArithCoh.Curves.transFn_mul_transFn_symm
#print axioms ArithCoh.Curves.transFn_res
#print axioms ArithCoh.Curves.TransitionCocycle.coordD1_coordD0
#print axioms ArithCoh.Curves.frameC1_cechD0
#print axioms ArithCoh.Curves.frameC2_cechD1
#print axioms ArithCoh.Curves.coordH0_equiv
#print axioms ArithCoh.Curves.coordH1_equiv
#print axioms ArithCoh.Curves.coordH0_equiv_sheafH0
#print axioms ArithCoh.Curves.coordH1_equiv_sheafH1
#print axioms ArithCoh.Curves.frameChange_apply
#print axioms ArithCoh.Curves.frameChangeFn_mul_symm
#print axioms ArithCoh.Curves.frameChange_transition
#print axioms ArithCoh.Curves.frameChangeC0_apply
#print axioms ArithCoh.Curves.frameChangeC1_apply
#print axioms ArithCoh.Curves.frameChangeC1_coordD0
#print axioms ArithCoh.Curves.cechComplex_H0_sheaf
#print axioms ArithCoh.Curves.cechComplex_H1_sheaf
#print axioms ArithCoh.Curves.cechComplex_H0_torsionFree
#print axioms ArithCoh.exists_lift_of_quasiIso
#print axioms ArithCoh.homotopy_of_comp_homotopy
#print axioms ArithCoh.isQuasiIso_of_comp_homotopy
#print axioms ArithCoh.exists_finiteFreeModel
#print axioms ArithCoh.exists_quasiIso_of_zero_differential
#print axioms ArithCoh.Curves.exists_geomModel
#print axioms ArithCoh.Curves.geomModel_H0_equiv
#print axioms ArithCoh.Curves.geomModel_H1_equiv
#print axioms ArithCoh.FiniteFreeModel.comparison_isQuasiIso
#print axioms ArithCoh.FiniteFreeModel.homotopic_comparison
#print axioms ArithCoh.FiniteFreeModel.cmp_eq_of_over
#print axioms ArithCoh.FiniteFreeModel.cmpEquiv_refl
#print axioms ArithCoh.FiniteFreeModel.cmpEquiv_trans
#print axioms ArithCoh.Curves.arithCohomology_model_independent
#print axioms ArithCoh.Curves.isTorsionFree_sections_of_flat
#print axioms ArithCoh.Curves.ProperFlatRelativeCurve.isSeparated
#print axioms ArithCoh.Curves.ProperFlatRelativeCurve.curve_inter_vanishing
#print axioms ArithCoh.Curves.ProperFlatRelativeCurve.curve_mayerVietoris_H2
#print axioms ArithCoh.Curves.ProperFlatRelativeCurve.curve_finiteModel
#print axioms ArithCoh.Curves.ProperFlatRelativeCurve.curveArith_independent
#print axioms ArithCoh.SheafCoh.cechH1_equiv_sheafH1_refine
#print axioms ArithCoh.Curves.cover_refine_isQuasiIso
#print axioms ArithCoh.Curves.arithCohomology_refine_independent
#print axioms ArithCoh.Curves.p1_cechH1_general
#print axioms ArithCoh.Curves.p1Model
#print axioms ArithCoh.Curves.p1Model_Har
#print axioms ArithCoh.Curves.p1_transition
#print axioms ArithCoh.Curves.p1_refined_cover_agrees
#print axioms ArithCoh.Curves.p1_recover_previous
#print axioms ArithCoh.Curves.p1_finite_H0
#print axioms ArithCoh.Curves.p1_finite_H1
#print axioms ArithCoh.Curves.p1_Ominus2_H1_nonzero
#print axioms ArithCoh.finiteFreeModel_retains_torsion

-- Round 4D: base-linear geometric models over 𝓞_K
-- (B1) restriction maps are R-linear
#print axioms ArithCoh.SheafCoh.rres
#print axioms ArithCoh.SheafCoh.RH_restrict
#print axioms ArithCoh.Curves.baseAction
-- (B2) Mayer–Vietoris maps are R-linear
#print axioms ArithCoh.SheafCoh.mayerVietoris_δR
#print axioms ArithCoh.SheafCoh.mayerVietoris_H0_linearEquiv
#print axioms ArithCoh.SheafCoh.mayerVietoris_H1_linearEquiv
-- (B3) Čech-to-sheaf equivalences are R-linear
#print axioms ArithCoh.SheafCoh.cechH0_linearEquiv
#print axioms ArithCoh.SheafCoh.cechH1_linearEquiv
#print axioms ArithCoh.Curves.cechComplexR_H0_sheaf
#print axioms ArithCoh.Curves.cechComplexR_H1_sheaf
#print axioms ArithCoh.SheafCoh.extClass_naturality
#print axioms ArithCoh.SheafCoh.cechH1_equiv_sheafH1_naturality
-- (B4) refinement maps are R-linear
#print axioms ArithCoh.Curves.cechRefineR
#print axioms ArithCoh.Curves.cechRefineR_restrictZ
#print axioms ArithCoh.Curves.cechRefineR_isQuasiIso
-- (B5) R-linear Čech complex, (B6) restriction of scalars
#print axioms ArithCoh.SheafCoh.cechD0ZR
#print axioms ArithCoh.SheafCoh.cechD0ZR_restrictScalars
#print axioms ArithCoh.Curves.cechComplexR_restrictScalars
#print axioms ArithCoh.Curves.trivializedCechComplexR
#print axioms ArithCoh.Curves.frameC1R_cechD0R
#print axioms ArithCoh.Curves.frameChangeC1R_coordD0R
-- (B7) finite projective models over a Dedekind domain
#print axioms ArithCoh.projective_of_finite_torsionFree_dedekind
#print axioms ArithCoh.exists_finiteProjectiveModel
#print axioms ArithCoh.FiniteProjectiveModel.H0_equiv
#print axioms ArithCoh.FiniteProjectiveModel.H1_equiv
-- (B8) model comparison over R
#print axioms ArithCoh.projectiveModel_comparison
#print axioms ArithCoh.projectiveModel_comparison_isQuasiIso
#print axioms ArithCoh.projectiveModel_comparison_unique
#print axioms ArithCoh.projectiveModel_cmp_refl
#print axioms ArithCoh.projectiveModel_cmp_trans
#print axioms ArithCoh.FiniteProjectiveModel.cmpEquiv_refl
#print axioms ArithCoh.FiniteProjectiveModel.cmpEquiv_trans
-- (B9) geometric 𝓞_K-model
#print axioms ArithCoh.isTorsionFree_of_flat_dedekind
#print axioms ArithCoh.Curves.isTorsionFree_ΓR_of_flat
#print axioms ArithCoh.Curves.cechComplexR_H0_torsionFree
#print axioms ArithCoh.Curves.exists_projectiveGeomModel
#print axioms ArithCoh.Curves.exists_OKGeomModel
#print axioms ArithCoh.Curves.OKGeomModel.H0_sheaf
#print axioms ArithCoh.Curves.OKGeomModel.H1_sheaf
#print axioms ArithCoh.Curves.finite_int_of_finite_OK
#print axioms ArithCoh.Curves.ProperFlatRelativeCurve.curve_OKModel
#print axioms ArithCoh.Curves.ProperFlatRelativeCurve.curve_finiteModel_of_OK
-- (B10) comparison with the Round-4C ℤ-models
#print axioms ArithCoh.FiniteProjectiveModel.toFiniteFreeModel
#print axioms ArithCoh.FiniteProjectiveModel.cmpEquiv_eq_Z
#print axioms ArithCoh.Curves.OKGeomModel.toGeomModel_Har
#print axioms ArithCoh.Curves.okModel_compactCone_equiv
-- (B11) codifferent duality of a geometric model
#print axioms ArithCoh.dinv_isTorsionFree
#print axioms ArithCoh.FiniteProjectiveModel.revTerm_projective
#print axioms ArithCoh.FiniteProjectiveModel.codiffDuality_h0
#print axioms ArithCoh.FiniteProjectiveModel.codiffDuality_h1
#print axioms ArithCoh.FiniteProjectiveModel.codiffDuality_h2
#print axioms ArithCoh.FiniteProjectiveModel.codiffDuality_h1_symm_apply
#print axioms ArithCoh.FiniteProjectiveModel.geometricModel_codifferentDuality
#print axioms ArithCoh.FiniteProjectiveModel.codiffDualityStatement_holds
-- (B12) model independence
#print axioms ArithCoh.FiniteProjectiveModel.geometricModel_codifferentDuality_independent
#print axioms ArithCoh.FiniteProjectiveModel.codiffIndependenceStatement_holds
-- principal endpoint
#print axioms ArithCoh.Curves.ProperFlatRelativeCurve.curve_OK_codifferentDuality
-- (B13) ℙ¹ regression
#print axioms ArithCoh.Curves.p1Base
#print axioms ArithCoh.Curves.baseAct_p1Base
#print axioms ArithCoh.Curves.p1HR_linearEquiv
#print axioms ArithCoh.Curves.p1OKModel
#print axioms ArithCoh.Curves.p1_regression_h0
#print axioms ArithCoh.Curves.p1_regression_h1
#print axioms ArithCoh.Curves.p1_regression_h2
#print axioms ArithCoh.Curves.p1_regression_anyModel_h1
#print axioms ArithCoh.Curves.p1_regression_anyModel_h2
-- Round 4D tests
#print axioms ArithCoh.FiniteProjectiveModel.stabilize
#print axioms ArithCoh.FiniteProjectiveModel.free_of_int
#print axioms ArithCoh.dinvModel
#print axioms ArithCoh.twoMul_model
#print axioms ArithCoh.torsion_visible
