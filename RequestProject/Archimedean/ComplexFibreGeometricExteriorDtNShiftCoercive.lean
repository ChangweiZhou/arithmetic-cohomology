module

public import RequestProject.Archimedean.ComplexFibreGeometricExteriorDtNClosedSymmetric
public import Mathlib.Analysis.InnerProductSpace.Basic

set_option autoImplicit false

/-!
# The shifted genuine CLOSED geometric real DtN is coercive on its domain

The true original real exterior DtN was proved nonnegative by compact
Green energy. Its minimal graph closure was shown nonnegative by a
closed quadratic-form inequality. Hence the operator shifted by
identity satisfies the elementary sharp bound

    ‖u‖ ≤ ‖u + Λ_closure u‖.

This is an ACTUAL original-geometry operator estimate on the real
probability-Haar Hilbert space, not a resolvent existence assertion.
It implies an injective shift with an inverse contraction on its
IMAGE. Surjectivity of the shifted map still requires a separate
geometric/variational range theorem before self-adjointness.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology InnerProductSpace

namespace ArithCoh.Archimedean

open WentworthCircle

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "E" => realBoundarySubspace
local notation "HC" => WentworthCircle.H

local instance shiftedDtNRealTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

local instance shiftedDtNHaarRealInner : InnerProductSpace ℝ HC :=
  InnerProductSpace.complexToReal
local instance shiftedDtNRealBoundaryInner : InnerProductSpace ℝ E :=
  Submodule.innerProductSpace E

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)

/-- The genuine original CLOSED DtN has a one-coercive
shift on its ACTUAL real boundary domain:
‖u + Λ_closure u‖ ≥ ‖u‖.

This is derived exclusively from the previously proved geometric
compact Green positivity and Mathlib's real Hilbert norm-squared
expansion. It does not presuppose an everywhere-defined inverse. -/
theorem complexFibreActualExteriorRealDtNRealOperator_closure_shift_coercive
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (v : (complexFibreActualExteriorRealDtNRealOperator
      C σ hSmooth P A j b hBj).closure.domain) :
    ‖(v : E) +
      (complexFibreActualExteriorRealDtNRealOperator
        C σ hSmooth P A j b hBj).closure v‖ ≥ ‖(v : E)‖ := by
  let T := complexFibreActualExteriorRealDtNRealOperator
    C σ hSmooth P A j b hBj
  have hp : 0 ≤ inner ℝ (v : E) (T.closure v) := by
    change 0 ≤ (inner ℂ (((v : E) : HC))
      (((T.closure v : E) : HC))).re
    exact complexFibreActualExteriorRealDtNRealOperator_closure_nonneg
      C σ hSmooth P A j b hBj v
  have hNormSq := norm_add_sq (𝕜 := ℝ) (v : E) (T.closure v)
  change ‖(v : E) + T.closure v‖ ^ 2 =
      ‖(v : E)‖ ^ 2 +
        2 * inner ℝ (v : E) (T.closure v) +
        ‖T.closure v‖ ^ 2 at hNormSq
  have hle : ‖(v : E)‖ ^ 2 ≤
      ‖(v : E) + T.closure v‖ ^ 2 := by
    nlinarith [sq_nonneg ‖T.closure v‖]
  exact (sq_le_sq₀ (norm_nonneg _)
    (norm_nonneg _)).mp hle

/-- The identity-shifted genuine CLOSED real DtN has trivial kernel.
This is only injectivity, not surjectivity or self-adjointness. -/
theorem complexFibreActualExteriorRealDtNRealOperator_closure_shift_kernel_zero
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (v : (complexFibreActualExteriorRealDtNRealOperator
      C σ hSmooth P A j b hBj).closure.domain)
    (hv : (v : E) +
      (complexFibreActualExteriorRealDtNRealOperator
        C σ hSmooth P A j b hBj).closure v = 0) :
    v = 0 := by
  have hBound := complexFibreActualExteriorRealDtNRealOperator_closure_shift_coercive
    C σ hSmooth P A j b hBj v
  rw [hv, norm_zero] at hBound
  apply Subtype.ext
  exact norm_eq_zero.mp (le_antisymm hBound (norm_nonneg _))

end ArithCoh.Archimedean
end
