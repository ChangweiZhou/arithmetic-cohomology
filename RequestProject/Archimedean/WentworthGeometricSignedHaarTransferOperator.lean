module

public import RequestProject.Archimedean.WentworthGeometricSignedHaarNuclearTransfer
public import Mathlib.Analysis.Normed.Group.InfiniteSum

set_option autoImplicit false

/-!
# Actual COMPLEX two-sided Haar geometric transfer as an operator-valued sum

The preceding source constructed every concrete rank-two signed-Fourier
block V_n(eps) ∘ E_R(eps)^(-1) where E_R^(-1) is the CANONICAL
complex-linear extension of the actual compact-surface harmonic
continuation, and bounded the sum of their operator norms.

Here their operator-valued infinite sum defines a genuine bounded
complex-linear endomorphism of the original complete Haar L².
It has the explicit O(eps) operator norm bound and, more strongly,
a literal absolutely summable rank-one presentation of mass O(eps).

This is a candidate concrete producer for the small remainder
occurring in the geometric jump factorization of Proposition 3.5.
It is NOT called the actual jump operator: equality with that
geometric normal operator and determinant continuity are still
separate proof obligations.

Source-only; no Lean/lake compilation or kernel audit.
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

local instance signedTransferOperatorTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)

/-- The original geometric signed transfer is a constructed
operator on full TWO-SIDED complex Haar L², not a detached
one-sign Fourier-symbol function. -/
noncomputable def complexFibreGeometricSignedHaarTransferOperator
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a ≤ b)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (eps : ℝ) : HC →L[ℂ] HC :=
  ∑' n : ℕ,
    complexFibreGeometricSignedHaarTransferTerm
      C σ hSmooth P A j a b hab hBj eps n

/-- Absolute operator summability of the full geometry-linked
series, with no assumed Fourier diagonalization of the
original outer harmonic restriction. -/
theorem complexFibreGeometricSignedHaarTransfer_norm_summable
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a ≤ b)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (eps : ℝ) (heps0 : 0 ≤ eps) (heps1 : eps < 1) :
    Summable (fun n : ℕ =>
      ‖complexFibreGeometricSignedHaarTransferTerm
        C σ hSmooth P A j a b hab hBj eps n‖) := by
  let Eop := complexFibreExteriorContinuationFullComplexHaar
    C σ hSmooth P A j a b hab hBj
  apply Summable.of_nonneg_of_le (fun n => norm_nonneg _)
    (fun n =>
      signedHaarTransferComposed_norm_le
        eps heps0 heps1 Eop n)
    ((twoSidedTransferSymbolWeight_summable
      eps heps0 heps1).mul_left ‖Eop‖)

/-- Original geometric signed transfer operator is O(eps)
in the ACTUAL complex Haar operator norm, with the same
uniform radius-independent constant that bounds its rank-one
nuclear mass. -/
theorem complexFibreGeometricSignedHaarTransferOperator_norm_le
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a ≤ b)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (eps : ℝ) (heps0 : 0 ≤ eps) (heps1 : eps < 1) :
    ‖complexFibreGeometricSignedHaarTransferOperator
       C σ hSmooth P A j a b hab hBj eps‖ ≤
      (2 * ‖haarRealPartToE‖) * (4 * eps / (1 - eps) ^ 3) := by
  calc
    ‖complexFibreGeometricSignedHaarTransferOperator
       C σ hSmooth P A j a b hab hBj eps‖ ≤
      ∑' n : ℕ, ‖complexFibreGeometricSignedHaarTransferTerm
        C σ hSmooth P A j a b hab hBj eps n‖ :=
      norm_tsum_le_tsum_norm
        (complexFibreGeometricSignedHaarTransfer_norm_summable
          C σ hSmooth P A j a b hab hBj eps heps0 heps1)
    _ ≤ (2 * ‖haarRealPartToE‖) *
          (4 * eps / (1 - eps) ^ 3) :=
      complexFibreGeometricSignedHaarTransfer_mass_le
        C σ hSmooth P A j a b hab hBj eps heps0 heps1

/-- Small-epsilon operator norm bound on full complex Haar L².
The trace-nuclear mass estimate is stronger and remains available
independently from the predecessor. -/
theorem complexFibreGeometricSignedHaarTransferOperator_linear_eps
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a ≤ b)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (eps : ℝ) (heps0 : 0 ≤ eps) (hepsHalf : eps ≤ 1 / 2) :
    ‖complexFibreGeometricSignedHaarTransferOperator
       C σ hSmooth P A j a b hab hBj eps‖ ≤
      64 * ‖haarRealPartToE‖ * eps := by
  have heps1 : eps < 1 := by linarith
  calc
    ‖complexFibreGeometricSignedHaarTransferOperator
       C σ hSmooth P A j a b hab hBj eps‖ ≤
      ∑' n : ℕ, ‖complexFibreGeometricSignedHaarTransferTerm
        C σ hSmooth P A j a b hab hBj eps n‖ :=
      norm_tsum_le_tsum_norm
        (complexFibreGeometricSignedHaarTransfer_norm_summable
          C σ hSmooth P A j a b hab hBj eps heps0 heps1)
    _ ≤ 64 * ‖haarRealPartToE‖ * eps :=
      complexFibreGeometricSignedHaarTransfer_linear_eps
        C σ hSmooth P A j a b hab hBj eps heps0 hepsHalf

end ArithCoh.Archimedean
end
