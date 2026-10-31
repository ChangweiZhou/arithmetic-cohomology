module

public import RequestProject.Faltings.Calculus.DivisorZetaMellinToGreenReverse
public import RequestProject.Faltings.Calculus.DivisorZetaGeometricH0UnitOrbit
public import RequestProject.Faltings.Calculus.DivisorZetaCyclicSectionUnitCriterion

@[expose] public section

/-!
Focused Faltings 1984 Z07 reverse-composition audit — UNEXECUTED.

The two new source-specific endpoints derive exact positive
fixed-class Green residue from:
  theta/Mellin decomposition with regular tails and standard
  Gamma prefactor continuity,
  positive covolume / field-degree rescaling,
  actual normalized Epstein orbit-series identification,
  uniformly summable per-orbit Green/Epstein discrepancy.

These are *independent prior obligations*; in particular no
Green residue or full-paper Riemann–Roch theorem is a premise.

The p.420 original H0/Cech and cyclic submodule quotient proof
is included for coordination, NOT as an assumed identification
of effective Cartier divisors with unit orbits.

The pinned Lean toolchain has not run on this file. Compile
small imports separately, each ≤280 seconds, then this audit.
Do not trigger GitHub Actions or a full root build.
-/

#print axioms ArithCoh.Faltings.Calculus.epstein_positive_pole_of_theta_Mellin_expansion
#print axioms ArithCoh.Faltings.Calculus.epstein_pole_rescaled_to_arithmetic_parameter
#print axioms ArithCoh.Faltings.Calculus.fixedClass_green_residue_of_scaled_Epstein_error
#print axioms ArithCoh.Faltings.Calculus.fixedClass_green_positive_residue_from_theta_Mellin
#print axioms ArithCoh.Faltings.Calculus.fixedClass_green_positive_residue_at_source_abscissa
#print axioms ArithCoh.Faltings.Calculus.originalCurveH0UnitOrbitCechEquiv
#print axioms ArithCoh.Faltings.Calculus.originalCurveH0UnitOrbit_series_transport
#print axioms ArithCoh.Faltings.Calculus.originalCurveH0UnitOrbitsEquivCyclicSubmodules
