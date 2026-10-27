import RequestProject.Mumford.UniversalWeierstrass.Closing
import RequestProject.Mumford.UniversalWeierstrass.SchemeCohomology
import RequestProject.Mumford.UniversalWeierstrass.Deligne
import RequestProject.Mumford.UniversalWeierstrass.Twist
import RequestProject.Mumford.UniversalWeierstrass.Omega
import RequestProject.Mumford.UniversalWeierstrass.DivisorIdeals
import RequestProject.Mumford.UniversalWeierstrass.Var2Weight
import RequestProject.Mumford.UniversalWeierstrass.Adjunction
import RequestProject.Mumford.UniversalWeierstrass.DRR
import RequestProject.Mumford.UniversalWeierstrass.EtaChange
import RequestProject.Infrastructure.Node
import RequestProject.Mumford.UniversalWeierstrass.SingY
import RequestProject.Mumford.UniversalWeierstrass.DivisorZ
import RequestProject.Infrastructure.NormFunctor

/-! Axiom audit for the universal-Weierstrass MUM closing theorem
(`docs/MUMFORD_UNIVERSAL_WEIERSTRASS_2026-10-26.md`). The receipt with the actual output is
committed under `verification/universal_weierstrass/`. -/

open ArithCoh.UniversalWeierstrass

#print axioms universalWeierstrass_mumford
#print axioms mumford_iso
#print axioms mumfordSection_scale
#print axioms mumfordSection_univ_unique
#print axioms mumfordSection_univ_ne_zero
#print axioms h1Scale_xi
#print axioms h1Equiv_xi
#print axioms h0Equiv_one0
#print axioms range_cechD
#print axioms ovRing_isLocalization
#print axioms scale_eval₂_root
#print axioms mumfordSection_shift
#print axioms h1Shift_xi
#print axioms h1BC_xi
#print axioms h1Equiv_h1BC
#print axioms Wuniv_map_classify
#print axioms lambdaPow12Map_mumfordSection
#print axioms h0Map_one0
-- M1 (2026-10-27)
#print axioms universalWeierstrass_mumford_M1
#print axioms mumfordSection_change
#print axioms mumfordSection_shear
#print axioms coeffXi_eq_of_rel
#print axioms h1Shear_unique
#print axioms glue_two
#print axioms lambdaPow12BCIso_mumfordSection
#print axioms lambdaPow12BCIso_tprod
#print axioms lambdaBCIso_tmul
#print axioms dualBC_unique
#print axioms h0BC_chart
-- M2 (2026-10-27)
#print axioms universalWeierstrass_M2
#print axioms H1_curve_equiv
#print axioms H0_curve_equiv
#print axioms H1_curve_equiv_apply
#print axioms UZ_sup_UY
#print axioms UZ_inf_UY
#print axioms sq_Z
#print axioms sq_Y
#print axioms H1_UZ_subsingleton
#print axioms ovRing_isLocalizationY
-- M3 (2026-10-27): Deligne pairing for finite divisors
#print axioms universalWeierstrass_M3_pairing
#print axioms normOf_smul
#print axioms normOf_generator
#print axioms pairingOf_smul
#print axioms pairingOf_const_smul
#print axioms pairing_trivial
#print axioms chartRestrict_surjective
#print axioms zPowDivisor_mem
#print axioms yLevelDivisor_mem
-- M5 input (2026-10-27): cohomology of O(3N·O)
#print axioms universalWeierstrass_twist
#print axioms cechTw_range_eq_top
#print axioms h0TwBasis
#print axioms h0Tw_card
-- I1 (2026-10-27): omega = det of the cotangent complex for the Weierstrass family
#print axioms omega_transition
#print axioms omega_trivialization
#print axioms locIso_ηZ
#print axioms locIso_ηY
#print axioms mapU_bijective
#print axioms mapV_bijective
#print axioms ηZ_basis
#print axioms ηY_basis
-- I2 (2026-10-27): divisor ideals, Cartier property, <omega, omega> = O
#print axioms chartDivisor_J
#print axioms yLevelDivisor_J
#print axioms yLevelDivisor_cartier
#print axioms zPowDivisor_J
#print axioms zPowDivisor_cartier
#print axioms pairingOf_empty
#print axioms pairing_empty_generator
#print axioms omega_omega_trivial
#print axioms ovScale_twSec
#print axioms twWeight_sum
#print axioms var2_weight_balance

-- (A) twists, restriction sequences, the zero section, the norm pairing, VAR2, adjunction
#print axioms Mtw_eq_Fil
#print axioms range_resY_eq
#print axioms resY_mem_Fil_of_mem_IO_pow
#print axioms range_dN_eq_top
#print axioms h0Basis
#print axioms finrank_H0N
#print axioms qEquiv
#print axioms restrictIso_gen
#print axioms deltaEquiv_eq
#print axioms restrictIsoZero_lamGen
#print axioms mulIso_tprod
#print axioms lamNormal
#print axioms IO_eq_span
#print axioms span_v_xp_zY
#print axioms IO_cartier
#print axioms zY_mem_IO_pow_three
#print axioms mem_IO_pow_iff
#print axioms IO_pow_smul_MtwY
#print axioms norm_nODiv
#print axioms restrict_generator
#print axioms pairingN_generator
#print axioms fibreO_generator
#print axioms normIso_smul
#print axioms fibreIso_tmul
#print axioms pairingNormal_gen
#print axioms lamNormal_gen
#print axioms var2Iso
#print axioms var2Iso_gen
#print axioms derivO_cotangentComplex
#print axioms adjO_gen
#print axioms adjO_ηY
#print axioms opair_mk
#print axioms t₀_dual
#print axioms ArithCoh.Infrastructure.subBasis
#print axioms ArithCoh.Infrastructure.detCoker_gen
-- B: the localized c₂
#print axioms ArithCoh.Infrastructure.fitt_eq_of_surjective
#print axioms ArithCoh.Infrastructure.FittingIdeal_eq
#print axioms ArithCoh.Infrastructure.minorIdeal_range_mulVec
#print axioms ArithCoh.Infrastructure.singIdeal_eq
#print axioms ArithCoh.Infrastructure.node_singIdeal
#print axioms ArithCoh.Infrastructure.node_c2
#print axioms decompZ
#print axioms indepZ
#print axioms PmZ_eq
#print axioms MxZ_eq
#print axioms MyZ_eq
#print axioms PmZ_det
#print axioms mem_JZ_iff
#print axioms singIdealZ_eq
#print axioms c2Ideal_eq
#print axioms c2LineEquiv_section
-- DRR assembly
#print axioms ArithCoh.Infrastructure.rankOneIso_gen
#print axioms ArithCoh.Infrastructure.drrAssemble_apply
#print axioms ArithCoh.Infrastructure.drrAssembleZero_apply
#print axioms lam0Equiv_gen
#print axioms lam0Equiv_lamGen0
#print axioms lam0Pow12_mumford
#print axioms mumC2_section
#print axioms ωωLine_generator
#print axioms drrIso
#print axioms drrIso_section
#print axioms universalWeierstrass_drr
-- C3: equivariance of η
#print axioms σ_Fmv
#print axioms PC_ker
#print axioms eta_change
-- the singular locus lies in D₊(Z)
#print axioms singIdealY_sup_z
-- (A) norm functor, divisors of functions, Deligne symbol
#print axioms ArithCoh.Infrastructure.normMap_normOf
#print axioms ArithCoh.Infrastructure.normMap_trans
#print axioms ArithCoh.Infrastructure.normTensor_normOf
#print axioms ArithCoh.Infrastructure.pairingMap_pairingOf
#print axioms ArithCoh.Infrastructure.pairingMap_trans
#print axioms decompF
#print axioms indepF
#print axioms quotEquivF
#print axioms zeroDivisor
#print axioms symbolOf_mul_right
