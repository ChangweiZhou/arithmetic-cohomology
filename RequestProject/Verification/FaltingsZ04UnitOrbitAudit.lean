module

public import RequestProject.Faltings.Calculus.DivisorZetaWeightedUnitBalance
public import RequestProject.Faltings.Calculus.DivisorZetaUnitOrbitSectionSeries
public import RequestProject.Faltings.Calculus.DivisorZetaBalancedUnitOrbits
public import RequestProject.Faltings.Calculus.DivisorZetaActualUnitEpstein
public import RequestProject.Faltings.Calculus.DivisorZetaFixedClassFromUnitOrbits
public import RequestProject.Faltings.Calculus.DivisorZetaComplexHalfPlaneFromUnitOrbits
public import RequestProject.Faltings.Calculus.DivisorZetaRankOnePoleTest

@[expose] public section

/-!
Faltings 1984 p.420–421, focused reverse-sweep Z04/Z05 audit.

The direct mathematical dependencies are the pinned Mathlib
NumberField.Units.DirichletTheorem, InfinitePlace.sum_mult_eq,
NumberField.Units.sum_mult_mul_log, genuine O_K-unit module action,
Green L² numerical comparison and quotient injection.

No assumption of global hUnitBalanced, arbitrary K-unit actions,
representative-count inequality or hNormUpper is used in the new
composite endpoint.

NOT EXECUTED: these declarations are source-level WIP and have
not been typechecked or accepted by the Lean kernel. To validate,
use pinned toolchain/cache and <=280 seconds per single-file job:
  lake env lean RequestProject/Faltings/Calculus/DivisorZetaWeightedUnitBalance.lean
  lake env lean RequestProject/Faltings/Calculus/DivisorZetaUnitOrbitSectionSeries.lean
  lake env lean RequestProject/Faltings/Calculus/DivisorZetaBalancedUnitOrbits.lean
  lake env lean RequestProject/Faltings/Calculus/DivisorZetaActualUnitEpstein.lean
  lake env lean RequestProject/Faltings/Calculus/DivisorZetaFixedClassFromUnitOrbits.lean
  lake env lean RequestProject/Faltings/Calculus/DivisorZetaComplexHalfPlaneFromUnitOrbits.lean
  lake env lean RequestProject/Faltings/Calculus/DivisorZetaRankOnePoleTest.lean
  lake env lean RequestProject/Verification/FaltingsZ04UnitOrbitAudit.lean
Never run an 8k-module full build just to verify this track.
Do not import these drafts into RequestProject.Faltings.lean.
-/

#check NumberField.Units.sum_mult_mul_log
#check NumberField.InfinitePlace.sum_mult_eq
#check NumberField.Units.sum_logEmbedding_component
#check NumberField.Units.w₀

#print axioms ArithCoh.Faltings.Calculus.weightedInfiniteLogMass_unit_invariant
#print axioms ArithCoh.Faltings.Calculus.weightedInfiniteLogMean_centered_sum_zero
#print axioms ArithCoh.Faltings.Calculus.numberFieldUnitLogRadius_nonneg
#print axioms ArithCoh.Faltings.Calculus.numberField_exists_weighted_all_place_balancing_unit

#print axioms ArithCoh.Faltings.Calculus.arithmeticSectionOrbitRep_injective
#print axioms ArithCoh.Faltings.Calculus.arithmeticSectionOrbitRep_related
#print axioms ArithCoh.Faltings.Calculus.arithmeticSectionOrbit_weight_independent
#print axioms ArithCoh.Faltings.Calculus.arithmeticSectionUnitOrbit_tsum_le_nonzero_sections
#print axioms ArithCoh.Faltings.Calculus.arithmeticSectionUnitOrbit_expSeries_le

#print axioms ArithCoh.Faltings.Calculus.arithSectionBalancingUnit_spec
#print axioms ArithCoh.Faltings.Calculus.arithBalancedUnitOrbitRep_same_orbit
#print axioms ArithCoh.Faltings.Calculus.arithBalancedUnitOrbitRep_injective
#print axioms ArithCoh.Faltings.Calculus.arithBalancedUnitOrbitRep_localLog_upper
#print axioms ArithCoh.Faltings.Calculus.arithBalancedUnitOrbitRep_mean_invariant
#print axioms ArithCoh.Faltings.Calculus.arithBalancedOrbit_tsum_le_lattice

#print axioms ArithCoh.Faltings.Calculus.arithmeticWeightedL2Square_pos
#print axioms ArithCoh.Faltings.Calculus.arithmeticBalancedOrbit_L2sq_upper_of_Green
#print axioms ArithCoh.Faltings.Calculus.arithmeticUnitOrbit_Epstein_term_of_Green

#print axioms ArithCoh.Faltings.Calculus.arithmetic_section_unit_log_mass_invariant
#print axioms ArithCoh.Faltings.Calculus.arithmetic_fixed_class_log_height_well_defined
#print axioms ArithCoh.Faltings.Calculus.fixedClass_unitOrbitSeries_summable_of_Green

-- Complex analytic half-plane; Z07 rank-one NON-general pole test.
#print axioms ArithCoh.Faltings.Calculus.arithmeticDivisorComplexExp_summable_of_real
#print axioms ArithCoh.Faltings.Calculus.fixedClass_unitOrbitSeries_complex_summable_of_Green
#print axioms ArithCoh.Faltings.Calculus.rankOneArithmeticDivisorSeries_positive_pole
#print axioms ArithCoh.Faltings.Calculus.rankOneArithmeticDivisorSeries_residue
#print axioms ArithCoh.Faltings.Calculus.rankOneArithmeticDivisorSeries_residue_pos
