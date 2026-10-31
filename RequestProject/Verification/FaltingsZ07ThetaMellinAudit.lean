module

public import RequestProject.Faltings.Calculus.DivisorZetaDiagonalThetaPoisson
public import RequestProject.Faltings.Calculus.DivisorZetaRankTwoThetaFubini
public import RequestProject.Faltings.Calculus.DivisorZetaMellinPoleCoefficient
public import RequestProject.Faltings.Calculus.DivisorZetaMellinRescaledPole
public import RequestProject.Faltings.Calculus.DivisorZetaResidueFromSummableGreenError
public import RequestProject.Faltings.Calculus.DivisorZetaFullLatticeUnitDivergence
public import RequestProject.Faltings.Calculus.DivisorZetaNumberFieldUnitDivergence
public import RequestProject.Faltings.Calculus.DivisorZetaFiniteUnitOrbitFactor
public import RequestProject.Faltings.Calculus.DivisorZetaMellinToGreenReverse

@[expose] public section

/-!
Faltings 1984 p.421 reverse sweep Z07: focused source-only audit.

IMPORTANT: THIS FILE IS **UNEXECUTED**. Each import must be compiled
INDIVIDUALLY with the repository's pinned Mathlib and Lean toolchain
before the combined checker; <=280 seconds each and no full-root build.

The proof endpoints below distinguish:
* actual diagonal Gaussian theta identity;
* rank-2 Tonelli lattice/product formula;
* Mellin prefactor continuity and positive coefficient conditional
  on a real theta-Mellin decomposition and finite regular tail;
* correct s ↔ p=s*r*[K:Q] pole rescaling;
* Green/Epstein transfer from a TERM-BY-TERM summable discrepancy,
  never mere one-sided domination;
* divergence of FULL section sum when positive-rank integral unit
  group acts freely and weight is invariant.

None of these establishes general Z07 meromorphic continuation
for the original arithmetic divisor series. Do not import these
drafts into RequestProject.Faltings.lean and do not merge main.
-/

#check Real.tsum_exp_neg_mul_int_sq
#check NumberField.Units.rank_modTorsion
#check NumberField.Units.sum_mult_mul_log
#check Real.Gamma_pos_of_pos
#check Real.differentiableAt_Gamma

#print axioms ArithCoh.Faltings.Calculus.integerGaussianTheta_inversion
#print axioms ArithCoh.Faltings.Calculus.diagonalGaussianTheta_inversion
#print axioms ArithCoh.Faltings.Calculus.cubicGaussianTheta_inversion

#print axioms ArithCoh.Faltings.Calculus.rankTwoGaussianTheta_Fubini

#print axioms ArithCoh.Faltings.Calculus.epsteinMellin_residue_coefficient_pos
#print axioms ArithCoh.Faltings.Calculus.epsteinMellinFactor_tendsto_of_pos
#print axioms ArithCoh.Faltings.Calculus.epstein_positive_pole_of_theta_Mellin_expansion
#print axioms ArithCoh.Faltings.Calculus.arithmetic_class_critical_abscissa
#print axioms ArithCoh.Faltings.Calculus.epstein_pole_rescaled_to_arithmetic_parameter

#print axioms ArithCoh.Faltings.Calculus.fixedClass_green_residue_of_summable_Epstein_error
#print axioms ArithCoh.Faltings.Calculus.fixedClass_green_residue_of_scaled_Epstein_error

#print axioms ArithCoh.Faltings.Calculus.full_lattice_unit_invariant_weight_diverges
#print axioms ArithCoh.Faltings.Calculus.torsionFree_unit_orbit_injective
#print axioms ArithCoh.Faltings.Calculus.numberField_units_infinite_of_positive_rank
#print axioms ArithCoh.Faltings.Calculus.originalUnitInvariantGreen_fullSectionSeries_diverges

#print axioms ArithCoh.Faltings.Calculus.freeUnitAction_orbitTimesGroupEquiv
#print axioms ArithCoh.Faltings.Calculus.finiteUnitAction_full_tsum_eq_card_mul_orbits
#print axioms ArithCoh.Faltings.Calculus.numberField_finiteUnits_fullSectionSum_factor

-- Shared-branch composition synchronized with the actual
-- hFactor-free Mellin coefficient theorem.
#print axioms ArithCoh.Faltings.Calculus.fixedClass_green_positive_residue_from_theta_Mellin
#print axioms ArithCoh.Faltings.Calculus.fixedClass_green_positive_residue_at_source_abscissa
