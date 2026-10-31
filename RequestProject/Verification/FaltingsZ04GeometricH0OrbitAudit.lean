module

public import RequestProject.Faltings.Calculus.DivisorZetaGeometricH0UnitOrbit
public import RequestProject.Faltings.Calculus.DivisorZetaCyclicSectionUnitCriterion

@[expose] public section

/-!
Faltings 1984 p.420: narrow geometric H0/unit-orbit verification.

This is a standalone, UNEXECUTED Lean checker, not a green CI report.
Keep it outside RequestProject/Faltings.lean umbrella.

It probes a source-faithful new producer:
  true arithmetic-curve H0, imported from the original Cech/HR model,
  carries the actual O_K-unit action and its quotient is
  canonically equivalent to the unit-orbit quotient of the
  existing integral Cech H0 model.

A second check probes the cyclic-submodule interpretation under
explicit torsion-freeness, using the independently established
Mathlib span_singleton_eq_span_singleton theorem.

Do not conflate the resulting cyclic submodule equivalence with the
original EFFECTIVE CARTIER DIVISOR quotient: that comparison,
including vertical exceptional (-2) components, is still open.

Narrow commands (each job <=280 seconds, pinned Lean):
 timeout 280s lake env lean RequestProject/Faltings/Calculus/DivisorZetaGeometricH0UnitOrbit.lean
 timeout 280s lake env lean RequestProject/Faltings/Calculus/DivisorZetaCyclicSectionUnitCriterion.lean
 timeout 280s lake env lean RequestProject/Verification/FaltingsZ04GeometricH0OrbitAudit.lean
-/

#check ArithCoh.SerreLambda.commonCechTruncationH0
#check Submodule.span_singleton_eq_span_singleton

#print axioms ArithCoh.Faltings.Calculus.nonzeroSectionLinearEquiv
#print axioms ArithCoh.Faltings.Calculus.arithmeticUnitOrbitsOfLinearEquiv
#print axioms ArithCoh.Faltings.Calculus.originalCurveIntegralH0_finite
#print axioms ArithCoh.Faltings.Calculus.originalCurveIntegralH0_torsionFree
#print axioms ArithCoh.Faltings.Calculus.originalCurveH0UnitOrbitCechEquiv
#print axioms ArithCoh.Faltings.Calculus.originalCurveH0UnitOrbit_series_transport

#print axioms ArithCoh.Faltings.Calculus.arithmeticOrbitToCyclicSpan
#print axioms ArithCoh.Faltings.Calculus.arithmeticOrbitToCyclicSpan_injective
#print axioms ArithCoh.Faltings.Calculus.arithmeticOrbitToCyclicSpan_surjective
#print axioms ArithCoh.Faltings.Calculus.arithmeticUnitOrbitsEquivCyclicSubmodules
#print axioms ArithCoh.Faltings.Calculus.originalCurveH0UnitOrbitsEquivCyclicSubmodules
