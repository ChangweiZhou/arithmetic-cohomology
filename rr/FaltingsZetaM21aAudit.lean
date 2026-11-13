import FaltingsZetaFixedClassLattice
import FaltingsZetaFixedClassSubvariety
import FaltingsZetaTheorem9Remark
import FaltingsZetaFixedClassLatticeCount
import RequestProject.Faltings.Calculus.ReverseNoetherRRHodgeZetaGlue
import RequestProject.Faltings.Calculus.ReverseNoetherToOriginalFibreGaussian

/-! Axiom audit for milestone M21a (Z lane; FRR_ROADMAP_NOETHER.md rev 4, rows Z07 lattice half,
Z08, Z21), paired with rr/FaltingsZetaFixedClassLattice.lean,
rr/FaltingsZetaFixedClassSubvariety.lean and rr/FaltingsZetaTheorem9Remark.lean.
The `[src]` §8 files are audited by RequestProject/Verification/Faltings{Z04,Z07,Z13}*Audit.lean
and FaltingsReverseWaveP424Audit.lean. -/

-- Z07, lattice half: analytic transfer
#print axioms ArithCoh.Faltings.Zeta.faltingsZetaWeightSeries_eq_mellin
#print axioms ArithCoh.Faltings.Zeta.faltingsZetaWeightSeries_summable
#print axioms ArithCoh.Faltings.Zeta.faltingsZetaWeightSeries_meromorphic
#print axioms ArithCoh.Faltings.Zeta.faltingsZetaWeightSeries_residue
#print axioms ArithCoh.Faltings.Zeta.faltingsZeta_residue_of_decomposition
#print axioms ArithCoh.Faltings.Zeta.faltingsZetaPowerSavingCount_pnat
-- Z07, lattice half: fixed-class form (conditional on the named Prop)
#print axioms ArithCoh.Faltings.Zeta.FaltingsZetaUnitOrbitCount
#print axioms ArithCoh.Faltings.Zeta.faltingsZeta_fixedClass_meromorphic_of_orbitCount
-- Z08
#print axioms ArithCoh.Faltings.Zeta.FaltingsZetaSubvarietyFiniteProjection
#print axioms ArithCoh.Faltings.Zeta.faltingsZeta_fibre_bound_transfer
#print axioms ArithCoh.Faltings.Zeta.faltingsZeta_card_le_of_finite_projection
#print axioms ArithCoh.Faltings.Zeta.faltingsZetaWeightSeries_summable_of_count_le
#print axioms ArithCoh.Faltings.Zeta.faltingsZeta_subvariety_summable
-- Z21
#print axioms ArithCoh.Faltings.Zeta.faltingsZetaCyclotomic_inertiaDeg_eq_one
#print axioms ArithCoh.Faltings.Zeta.faltingsZetaCyclotomic_one_lt_sqrt_degree
#print axioms ArithCoh.Faltings.Zeta.faltingsZeta_primeClassDensity
#print axioms ArithCoh.Faltings.Zeta.faltingsZeta_primesOneModDensity
#print axioms ArithCoh.Faltings.Zeta.faltingsZeta_numberField_contrast
#print axioms ArithCoh.Faltings.Zeta.faltingsZeta_finiteField_contrast
-- Z12 inputs: Reverse-Noether glue (built in the M21a follow-up)
#print axioms ArithCoh.Faltings.Calculus.divisor_class_expansion_le_of_actual_components
#print axioms ArithCoh.Faltings.Calculus.divisor_zeta_gaussian_of_actual_vertical_components
#print axioms ArithCoh.Faltings.Calculus.p422_expansion_from_infinite_fibres_and_weighted_matrix
#print axioms ArithCoh.Faltings.Calculus.reverse_noether_rr_theta_to_zeta_gaussian
#print axioms ArithCoh.Faltings.Calculus.reverse_node_rr_theta_to_arithmetic_class_gaussian
-- M21c: lattice count with error, the fundamental-region reduction, Z08 discharges
#print axioms ArithCoh.Faltings.Zeta.faltingsZeta_card_sub_volume_le
#print axioms ArithCoh.Faltings.Zeta.faltingsZeta_lattice_count_error
#print axioms ArithCoh.Faltings.Zeta.FaltingsZetaUnitFundamentalRegion.powerSavingCount
#print axioms ArithCoh.Faltings.Zeta.faltingsZetaUnitOrbitCount_of_fundamentalRegion
#print axioms ArithCoh.Faltings.Zeta.faltingsZeta_fixedClass_meromorphic_of_fundamentalRegion
#print axioms ArithCoh.Faltings.Zeta.faltingsZeta_sep_of_discrete
#print axioms ArithCoh.Faltings.Zeta.faltingsZeta_balanced_norm_pow_le
#print axioms ArithCoh.Faltings.Zeta.faltingsZeta_subvariety_summable_of_Green
