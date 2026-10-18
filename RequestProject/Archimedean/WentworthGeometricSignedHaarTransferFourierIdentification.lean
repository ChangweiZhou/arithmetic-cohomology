module

public import RequestProject.Archimedean.WentworthSignedHaarSeriesFourierSelection
public import RequestProject.Archimedean.WentworthGeometricSignedHaarZeroMode

set_option autoImplicit false

/-!
# Original geometric composed signed-Haar series: exact Fourier multiplier

The FULL genuine geometric transfer is the norm-summable operator
sum of the ACTUAL two-sign rank-one Fourier projections
COMPOSED with the ORIGINAL compact-exterior harmonic outer
restriction E_R^{-1}. This file proves, by continuous operator
evaluation and the true signed Fourier coefficient, that its
n-th output coefficient at n!=0 is EXACTLY

 transferAbsWeight(eps, |n|-1) * coeff(E_R^{-1}f,n).

This is the missing operator-level link from the previously
proved rank-one mass bound to the true geometric normal
coefficient identity. No commutation or Fourier diagonalization
of E_R^{-1} is assumed. The n=0 case is the existing original
zero-mode theorem.

The original geometric bounded normal correction is now ready
for equality by Fourier coefficient extensionality, against
the separate epsilon² diagonal annulus term.

SOURCE ONLY — no Lean/lake compilation or recursive axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology InnerProductSpace

namespace ArithCoh.Archimedean

open WentworthCircle WentworthForward
open WentworthFourierTransferOperator

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "HC" => WentworthCircle.H

local instance geometricTransferSignedCoeffTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)

/-- A SINGLE original geometric composed transfer block has exactly
the signed Fourier output of the canonical two-mode rank-one
projection, evaluated on the true outer harmonic restriction.
No assumption that this restriction is Fourier diagonal. -/
theorem complexFibreGeometricSignedHaarTransferTerm_coeff
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a ≤ b)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (eps : ℝ) (k : ℕ) (f : HC) (n : ℤ) :
    coeff ((complexFibreGeometricSignedHaarTransferTerm
      C σ hSmooth P A j a b hab hBj eps k) f) n =
    if n.natAbs = k.succ then
      (transferAbsWeight eps k : ℂ) *
        coeff (complexFibreExteriorContinuationFullComplexHaar
          C σ hSmooth P A j a b hab hBj f) n
    else 0 := by
  change coeff
    (signedTwoModeTransfer eps k
      (complexFibreExteriorContinuationFullComplexHaar
        C σ hSmooth P A j a b hab hBj f)) n = _
  exact signedTwoModeTransfer_coeff eps k _ n

/-- The COMPLETE original geometric signed-Haar transfer series
has exactly the expected Fourier weight in BOTH original
positive and negative frequency sectors. The harmonic outer
restriction is applied FIRST and is not assumed diagonal. -/
theorem complexFibreGeometricSignedHaarTransferOperator_coeff_nonzero
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a ≤ b)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (eps : ℝ) (heps0 : 0 ≤ eps) (heps1 : eps < 1)
    (f : HC) (n : ℤ) (hn : n ≠ 0) :
    coeff (complexFibreGeometricSignedHaarTransferOperator
      C σ hSmooth P A j a b hab hBj eps f) n =
    (transferAbsWeight eps (n.natAbs-1) : ℂ) *
      coeff (complexFibreExteriorContinuationFullComplexHaar
        C σ hSmooth P A j a b hab hBj f) n := by
  have hOp :=
    complexFibreGeometricSignedHaarTransfer_summable
      C σ hSmooth P A j a b hab hBj eps heps0 heps1
  calc
    coeff (complexFibreGeometricSignedHaarTransferOperator
      C σ hSmooth P A j a b hab hBj eps f) n =
      ∑' k : ℕ,
        coeff ((complexFibreGeometricSignedHaarTransferTerm
          C σ hSmooth P A j a b hab hBj eps k) f) n :=
      signedHaar_coeff_operator_tsum
        (complexFibreGeometricSignedHaarTransferTerm
          C σ hSmooth P A j a b hab hBj eps) hOp f n
    _ = ∑' k : ℕ, if n.natAbs = k.succ then
        (transferAbsWeight eps k : ℂ) *
          coeff (complexFibreExteriorContinuationFullComplexHaar
            C σ hSmooth P A j a b hab hBj f) n
        else 0 := by
      apply tsum_congr
      intro k
      exact complexFibreGeometricSignedHaarTransferTerm_coeff
        C σ hSmooth P A j a b hab hBj eps k f n
    _ = _ := signedHaar_tsum_unique_nonzero_mode n hn _

end ArithCoh.Archimedean
end
