module

public import RequestProject.Archimedean.WentworthTruePhysicalSignedTransferCoefficient
public import RequestProject.Archimedean.WentworthGeometricSignedHaarTransferFourierIdentification
public import RequestProject.Archimedean.WentworthGeometricSignedHaarRankOneMass
public import RequestProject.Archimedean.WentworthGeometricSignedHaarZeroMode
public import RequestProject.Archimedean.ComplexFibreGeometricExteriorDtNComplexMean
public import RequestProject.Archimedean.WentworthGeometricPhysicalCollarTransfer

set_option autoImplicit false

/-!
# Actual original geometric exterior DtN correction = TWO rank-one series

This is the single-cap operator-level mathematical frontier
for Wentworth Proposition 3.5.

Using the original physical two-circle Wronskian, original
compact-fibre harmonic continuation, real-core density,
canonical complexification, and exact two-signed operator-valued
Fourier selection, we identify the ACTUAL ORIGINAL bounded
geometric exterior normal defect Q_geom,C with

  Q_geom,C = A_epsilon - T_epsilon,

where epsilon=exp(a-b), A_epsilon is the genuine signed-Haar
annulus diagonal with mass O(epsilon²), and T_epsilon is the
previously constructed ORIGINAL geometry-linked signed rank-one
transfer V(U^-)^{-1} E_R^{-1} with mass O(epsilon).

The equality is proved on ALL of H=L²(S¹,C) by Fourier
coefficient extensionality. The n=0 proof uses the independently
proved ORIGINAL compact-exterior Stokes law plus the genuine
zero-mode law for each signed-Haar series.

This is a substantial step beyond constructing a candidate
operator sum: the source-level theorem IDENTIFIES that sum with
the original geometric DtN correction. It is NOT yet the
two-sided global plumbing NEUMANN JUMP: the second cap,
plumbing angular reversal, gluing collar orientation and
length-normalized primed determinant remain independent gates.

No Schatten ideal in the kernel has been asserted, and no
Lean/lake compilation or recursive axiom audit was run.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology InnerProductSpace

namespace ArithCoh.Archimedean

open WentworthCircle WentworthForward

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "HC" => WentworthCircle.H

local instance actualRankOneDecompositionTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)

/-- A GENUINE operator equality on the original entire
two-sided complex Haar boundary L²:

 ORIGINAL bounded exterior DtN normal defect
  = full signed-Haar annulus diagonal (extra epsilon^|n|)
    - original geometry-linked two-sided nuclear transfer.

The original exterior normal is not defined to be this RHS.
It was independently constructed from compact-fibre Green
geometry and harmonic exterior representatives, and the
comparison is obtained through the exact physical two-circle
Fourier identity on the dense ORIGINAL smooth domain. -/
theorem complexFibreActualExteriorBoundedFourierDefectComplex_eq_rankOne_annulus_sub_transfer
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a < b)
    (hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    complexFibreActualExteriorBoundedFourierDefectComplex
      C σ hSmooth P A j a b hab hAj hBj =
    signedHaarAnnulusDiagonalTotal (Real.exp (a-b)) -
      complexFibreGeometricSignedHaarTransferOperator
        C σ hSmooth P A j a b hab.le hBj (Real.exp (a-b)) := by
  let eps : ℝ := Real.exp (a-b)
  have hpos : 0 ≤ eps := (Real.exp_pos _).le
  have hlt : eps < 1 :=
    Real.exp_lt_one_iff.mpr (sub_neg.mpr hab)
  apply ContinuousLinearMap.ext
  intro x
  apply coeff_ext
  intro n
  by_cases hn : n = 0
  · subst n
    have hQ :=
      complexFibreActualExteriorBoundedFourierDefectComplex_coeff_zero
        C σ hSmooth P A j a b hab hAj hBj x
    have hD :=
      signedHaarAnnulusDiagonalTotal_coeff_zero eps hpos hlt x
    have hT :=
      complexFibreGeometricSignedHaarTransferOperator_coeff_zero
        C σ hSmooth P A j a b hab.le hBj eps hpos hlt x
    change
      coeff (complexFibreActualExteriorBoundedFourierDefectComplex
        C σ hSmooth P A j a b hab hAj hBj x) 0 =
      coeff (signedHaarAnnulusDiagonalTotal eps x -
        complexFibreGeometricSignedHaarTransferOperator
          C σ hSmooth P A j a b hab.le hBj eps x) 0
    rw [coeff_sub_genuine, hQ, hD, hT, sub_self]
  · have hQ :=
      complexFibreActualExteriorBoundedFourierDefectComplex_signedHaarWeight
        C σ hSmooth P A j a b hab hAj hBj x n hn
    have hD :=
      signedHaarAnnulusDiagonalTotal_coeff_nonzero
        eps hpos hlt x n hn
    have hT :=
      complexFibreGeometricSignedHaarTransferOperator_coeff_nonzero
        C σ hSmooth P A j a b hab.le hBj
          eps hpos hlt x n hn
    change
      coeff (complexFibreActualExteriorBoundedFourierDefectComplex
        C σ hSmooth P A j a b hab hAj hBj x) n =
      coeff (signedHaarAnnulusDiagonalTotal eps x -
        complexFibreGeometricSignedHaarTransferOperator
          C σ hSmooth P A j a b hab.le hBj eps x) n
    rw [coeff_sub_genuine, hD, hT]
    exact hQ

/-- The equality now identifies the actual original geometric Q
as an explicit difference of TWO norm-summable signed-Haar
operator series. Neither term is a generic abstract nuclear
operator: the first is the genuine annular rank-one projector
series and the second is the original geometric continuation
composed rank-one operator series. -/
theorem complexFibreActualExteriorBoundedFourierDefectComplex_eq_two_rankOne_tsums
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a < b)
    (hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    complexFibreActualExteriorBoundedFourierDefectComplex
      C σ hSmooth P A j a b hab hAj hBj =
    (∑' n : ℕ, signedHaarAnnulusDiagonalTerm
      (Real.exp (a-b)) n) -
    (∑' n : ℕ,
      (complexFibreGeometricSignedHaarRankOnePlus
        C σ hSmooth P A j a b hab.le hBj
          (Real.exp (a-b)) n +
       complexFibreGeometricSignedHaarRankOneMinus
        C σ hSmooth P A j a b hab.le hBj
          (Real.exp (a-b)) n)) := by
  rw [complexFibreActualExteriorBoundedFourierDefectComplex_eq_rankOne_annulus_sub_transfer
    C σ hSmooth P A j a b hab hAj hBj]
  unfold signedHaarAnnulusDiagonalTotal
  rw [complexFibreGeometricSignedHaarRankOne_tsum_eq_operator]

/-- The ORIGINAL geometric exterior bounded correction is
quantitatively O(epsilon), and its leading nuclear transfer
is accompanied by the strictly smaller O(epsilon²) annulus
diagonal, with both signs counted. This is a derived estimate
for the ACTUAL ORIGINAL geometry, not for an arbitrary Q. -/
theorem complexFibreActualExteriorBoundedFourierDefectComplex_rankOne_opNorm_le
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a < b)
    (hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    ‖complexFibreActualExteriorBoundedFourierDefectComplex
      C σ hSmooth P A j a b hab hAj hBj‖ ≤
    4 * (Real.exp (a-b))^2/(1-Real.exp (a-b))^3 +
      (2 * ‖haarRealPartToE‖) *
        (4 * Real.exp (a-b)/(1-Real.exp (a-b))^3) := by
  let eps : ℝ := Real.exp (a-b)
  have hpos : 0 ≤ eps := (Real.exp_pos _).le
  have hlt : eps < 1 :=
    Real.exp_lt_one_iff.mpr (sub_neg.mpr hab)
  rw [complexFibreActualExteriorBoundedFourierDefectComplex_eq_rankOne_annulus_sub_transfer
    C σ hSmooth P A j a b hab hAj hBj]
  calc
    ‖signedHaarAnnulusDiagonalTotal eps -
        complexFibreGeometricSignedHaarTransferOperator
          C σ hSmooth P A j a b hab.le hBj eps‖ ≤
      ‖signedHaarAnnulusDiagonalTotal eps‖ +
      ‖complexFibreGeometricSignedHaarTransferOperator
          C σ hSmooth P A j a b hab.le hBj eps‖ :=
      norm_sub_le _ _
    _ ≤ 4*eps^2/(1-eps)^3 +
          (2 * ‖haarRealPartToE‖) *
            (4*eps/(1-eps)^3) :=
      add_le_add
        (signedHaarAnnulusDiagonalTotal_norm_le eps hpos hlt)
        (complexFibreGeometricSignedHaarTransferOperator_norm_le
          C σ hSmooth P A j a b hab.le hBj eps hpos hlt)

end ArithCoh.Archimedean
end
