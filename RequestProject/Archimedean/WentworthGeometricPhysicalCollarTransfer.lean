module

public import RequestProject.Archimedean.WentworthGeometricSignedHaarTransferOperator
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

set_option autoImplicit false

/-!
# Physical annulus radius in the genuine complex-Haar transfer series

The geometric correction from the original compact Riemann surface
uses TWO logarithmic circle radii a<b. The positive physical ratio
is epsilon=exp(a-b) (the actual ratio of radial coordinates),
NOT a free unrelated small parameter.

This producer binds that ratio to the actual COMPLEX-linear
outer harmonic continuation and the two-sign nuclear transfer,
with no independent complex right-factor premise:

  ‖V(epsilon)(U^-_epsilon)^(-1) E_R^(-1)‖_op
    <= 2‖Re_H‖ · 4 epsilon/(1-epsilon)^3.

If the two circles have ratio <=1/2, the bound is <=64‖Re_H‖eps.
Zero-mode/length normalization and equality with the original
geometric jump operator remain separate obligations.

No Lean/lake compilation or recursive axiom audit.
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
local notation "HC" => WentworthCircle.H

local instance signedPhysicalTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)

/-- The same original physical-circle annulus is used in both
the true geometric harmonic outer restriction and the actual
two-sign Fourier transfer multiplier. -/
noncomputable def complexFibreGeometricPhysicalTransferOperator
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a < b)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    HC →L[ℂ] HC :=
  complexFibreGeometricSignedHaarTransferOperator
    C σ hSmooth P A j a b hab.le hBj (Real.exp (a - b))

/-- Literal original geometric radius ratio is in (0,1)
when the inner circle radius is strictly smaller. -/
theorem complexFibreGeometricPhysicalTransfer_epsilon_range
    (a b : ℝ) (hab : a < b) :
    0 < Real.exp (a - b) ∧ Real.exp (a - b) < 1 := by
  exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (sub_neg.mpr hab)⟩

/-- The actual physical-radius correction is small in the
original TWO-SIDED COMPLEX-Haar operator norm, using the
canonically complexified real geometric exterior map. -/
theorem complexFibreGeometricPhysicalTransfer_norm_le
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a < b)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    ‖complexFibreGeometricPhysicalTransferOperator
      C σ hSmooth P A j a b hab hBj‖ ≤
      (2 * ‖haarRealPartToE‖) *
        (4 * Real.exp (a - b) / (1 - Real.exp (a - b)) ^ 3) := by
  obtain ⟨hpos, hlt⟩ :=
    complexFibreGeometricPhysicalTransfer_epsilon_range a b hab
  exact complexFibreGeometricSignedHaarTransferOperator_norm_le
    C σ hSmooth P A j a b hab.le hBj
    (Real.exp (a - b)) hpos.le hlt

/-- Uniform small-physical-radius estimate on any sufficiently
separated pair of original coordinate circles. -/
theorem complexFibreGeometricPhysicalTransfer_half_radius_le
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a < b)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hHalf : Real.exp (a - b) ≤ 1 / 2) :
    ‖complexFibreGeometricPhysicalTransferOperator
      C σ hSmooth P A j a b hab hBj‖ ≤
      64 * ‖haarRealPartToE‖ * Real.exp (a - b) := by
  have hpos : 0 ≤ Real.exp (a - b) := (Real.exp_pos _).le
  exact complexFibreGeometricSignedHaarTransferOperator_linear_eps
    C σ hSmooth P A j a b hab.le hBj
      (Real.exp (a - b)) hpos hHalf

end ArithCoh.Archimedean
end
