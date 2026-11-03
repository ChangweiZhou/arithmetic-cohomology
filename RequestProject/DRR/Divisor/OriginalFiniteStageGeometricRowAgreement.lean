module

public import RequestProject.DRR.Divisor.OriginalFiniteStageGradedDeterminant
public import RequestProject.DRR.Divisor.OriginalFiniteSupportedQuotientFactorization

/-!
# The NEW finite graded filtration has the SAME ORIGINAL supported H0 maps

R26 constructed a genuinely finite-projective 3×3 graded
filtration diagram on the original E-then-F finite insertion
tower with a chosen exact geometric H0(Q_EF) splitting.
The existence of a short exact algebraic row alone would
not suffice for the original DRR geometric determinant comparison:
its factor maps must be the original finite-flat supported
quotient maps, not arbitrary injections/projections.

This module identifies BOTH maps in the finite-projective
SUPPORTED quotient H0 row with the original S6 geometric maps:
  H0(Q_E(N(-F))) -> H0(Q_EF(N)),
  H0(Q_EF(N))   -> H0(Q_F(N)).

It also proves that the first and second FINITE-STAGE original
quotient maps factor through the new total finite-stage
projection exactly according to the original supported
filtration square. In particular, the E-then-F outer quotient
is identified on the ENTIRE FINITE DEGREE-ZERO module with
the actual geometric F-supported restriction of the
chosen total quotient split map.

All comparisons are actual integral `O_K`-linear-map
identities, not Picard classes or cohomology ranks.

The remaining nontrivial interface is the comparison of
the new CHOSEN-split total finite quotient with the
INDEPENDENT original geometric finite total quotient
projection from R25. They agree on the supported
filtration maps, but equality or chain homotopy of their
full finite-stage projections has not been proved.
The resulting two-order graded quotient permutation and
published insertion exchange therefore remain open.

Lean source candidate; no compilation or axiom audit.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 900000

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.DRR.InsertionMaps ArithCoh.SerreLambda

namespace ArithCoh.DRR.Divisor

variable {K : Type} [Field K] [NumberField K]

/-- The true original E-supported inclusion is literally the
FIRST map of the R26 finite-projective supported H0 row. -/
theorem originalFiniteStageSupportedRow0_injection
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (originalFiniteStageSupportedRow0 C E F N hN).i =
      (originalDoubleSupportedCechFromInner C E F N hN).H0map := by
  apply LinearMap.ext
  intro e
  exact originalSupportedS6H0SplitEF_first C E F N hN e

/-- The true original F-supported restriction is literally the
SECOND map of the same R26 finite-projective supported H0 row. -/
theorem originalFiniteStageSupportedRow0_projection
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (originalFiniteStageSupportedRow0 C E F N hN).q =
      (originalDoubleQuotientCechToLast C E F N).H0map := by
  apply LinearMap.ext
  intro z
  let σ := originalSupportedS6H0SplitEF C E F N hN
  let p := σ.symm z
  have h := originalSupportedS6H0SplitEF_last C E F N hN p.1 p.2
  have hp : σ p = z := σ.apply_symm_apply z
  change p.2 = (originalDoubleQuotientCechToLast C E F N).H0map z
  rw [← hp]
  exact h.symm

/-- The TRUE first finite Cartier insertion quotient
QE(N(-F)) enters the genuine total quotient Q_EF via
its original geometric S6 H0 inclusion. The map identity
holds on all original finite degree-zero elements, not
only on cohomology or rationalized determinant lines. -/
theorem originalFiniteStageTotal_innerFactor
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (originalFiniteStageTotalQuotientMap C E F N hN).f0 ∘ₗ
      (originalTwoStageFiniteSecondInjection C E F N hN).f0 =
    (originalDoubleSupportedCechFromInner C E F N hN).H0map ∘ₗ
      (originalFiniteStageFirstExact C E F N hN).row0.q := by
  have H := (originalFiniteStageFiltrationSquare0 C E F N hN).middle
  rw [originalFiniteStageSupportedRow0_injection C E F N hN] at H
  exact H

/-- The TRUE final F-supported finite quotient of the
E-then-F insertion is the original geometric
Q_EF->Q_F restriction of the new chosen-split
total finite quotient, on the complete degree-zero
finite projective model. -/
theorem originalFiniteStageTotal_outerFactor
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (originalDoubleQuotientCechToLast C E F N).H0map ∘ₗ
      (originalFiniteStageTotalQuotientMap C E F N hN).f0 =
    (originalTwoStageFiniteOuterQuotientProjection C E F N hN).f0 := by
  have H := (originalFiniteStageFiltrationSquare0 C E F N hN).quotient
  rw [originalFiniteStageSupportedRow0_projection C E F N hN] at H
  exact H

end ArithCoh.DRR.Divisor
