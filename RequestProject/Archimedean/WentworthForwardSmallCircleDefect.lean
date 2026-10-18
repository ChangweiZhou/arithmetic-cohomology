module

public import RequestProject.Archimedean.ComplexFibreGeometricExteriorDtNRealBoundedFourier
public import Mathlib.Tactic

set_option autoImplicit false

/-!
# Wentworth §3: actual small-circle geometric DtN Fourier defect tends to zero

The preceding geometric proof gives an actual bounded real-Haar operator
B(a,b) = DtN_exterior(a) - |D|, with

    ‖B(a,b)‖ ≤ 2/(b-a).

For a fixed outer coordinate radius exp(b), shrinking the inner disk
means a -> -infinity. Therefore the *actual* geometrically
constructed correction is uniformly small in operator norm, with
NO model boundary operator or separately supplied perturbation bound.

This is an operator-norm conclusion only. It does NOT imply
trace-norm convergence or determinant continuity, and does not
supply the still missing maximal H1 domain identification.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves

namespace ArithCoh.Archimedean

open WentworthCircle

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf

local instance forwardSmallCircleTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local instance forwardSmallCircleHaarInner :
    InnerProductSpace ℝ WentworthCircle.H :=
  InnerProductSpace.complexToReal
local instance forwardSmallCircleRealInner :
    InnerProductSpace ℝ realBoundarySubspace :=
  Submodule.innerProductSpace realBoundarySubspace
local instance forwardSmallCircleComplete :
    CompleteSpace realBoundarySubspace :=
  realBoundarySubspace_isClosed.completeSpace_coe

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)

/-- The actual geometric bounded defect becomes ε-small as soon as
the TRUE logarithmic collar width satisfies b-a >= 2/ε. -/
theorem geometricFourierDefect_opNorm_le_epsilon_of_width
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b ε : ℝ) (hab : a < b) (hε : 0 < ε)
    (hwidth : 2 / ε ≤ b - a)
    (hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    ‖complexFibreActualExteriorBoundedFourierDefectReal
      C σ hSmooth P A j a b hab hAj hBj‖ ≤ ε := by
  have hgap : 0 < b - a := sub_pos.mpr hab
  have hεne : ε ≠ 0 := ne_of_gt hε
  have hnum : (2 : ℝ) ≤ ε * (b - a) := by
    have hh := mul_le_mul_of_nonneg_left hwidth hε.le
    have hCancel : ε * (2 / ε) = 2 := by
      field_simp [hεne]
    nlinarith
  have hfrac : 2 / (b - a) ≤ ε :=
    (div_le_iff₀ hgap).mpr (by nlinarith)
  exact (complexFibreActualExteriorBoundedFourierDefectReal_opNorm_le
    C σ hSmooth P A j a b hab hAj hBj).trans hfrac

/-- A genuine small-circle convergence theorem in epsilon-threshold
form. The outer disk stays fixed, whereas every sufficiently small
inner disk has its actual (real) exterior DtN correction bounded by ε.

The inner-disk chart inclusion is proved from the already existing
outer-disk chart inclusion; it is not an additional assumption.
-/
theorem geometricFourierDefect_eventually_small_atBot
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b ε : ℝ) (hε : 0 < ε)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    ∃ a₀ : ℝ, ∀ a : ℝ, a ≤ a₀ →
      ∃ (hab : a < b)
        (hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
          (complexFibreLineFrameChart C σ hSmooth O j).target),
        ‖complexFibreActualExteriorBoundedFourierDefectReal
          C σ hSmooth P A j a b hab hAj hBj‖ ≤ ε := by
  let a₀ : ℝ := b - (2 / ε + 1)
  refine ⟨a₀, ?_⟩
  intro a ha
  have hPositive : 0 ≤ (2 : ℝ) / ε := by positivity
  have hab : a < b := by
    dsimp [a₀] at ha
    linarith
  have hwidth : 2 / ε ≤ b - a := by
    dsimp [a₀] at ha
    linarith
  have hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target :=
    (Metric.closedBall_subset_closedBall
      (Real.exp_le_exp.mpr hab.le)).trans hBj
  exact ⟨hab, hAj,
    geometricFourierDefect_opNorm_le_epsilon_of_width
      C σ hSmooth P A j a b ε hab hε hwidth hAj hBj⟩

end ArithCoh.Archimedean
end
