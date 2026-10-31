import FaltingsZetaFixedClassLattice
import FaltingsZetaFixedClassSubvariety
import FaltingsZetaTheorem9Remark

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
