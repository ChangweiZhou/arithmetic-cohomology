module

public import RequestProject.Archimedean.WentworthGeometricTransferRankOneAdjoint
public import RequestProject.Archimedean.WentworthGeometricSignedHaarTransferOperator
public import Mathlib.Analysis.Normed.Group.InfiniteSum

set_option autoImplicit false

/-!
# Full original geometric signed-Haar transfer: explicit ℓ¹ RANK-ONE mass

The existing two-sign operator-valued series has a small total
norm. A Schatten-1 argument requires something stronger: a
presentation as a sum of *individual* finite-rank operators with
summable trace-nuclear mass, not just an unnamed compact operator.

Each physical sign m=±(n+1) is now literally

  w_eps(n) rankOne(e_m, E_R^(-1)† e_m),

where E_R^(-1) is the ORIGINAL complexified geometric outer
restriction. Since |e_m|=1 and ||E_R^(-1)|| is uniformly bounded,
the sum of the two INDIVIDUAL rank-one norms is dominated by
||E_R^(-1)|| times the known two-sign scalar weight.

We prove summability and a uniform O(eps) mass bound of this
literal rank-one presentation. Its operator-valued sum equals
the preceding actual geometry-linked transfer operator. No
unproved Schatten ideal coercion or determinant-limit theorem
is inserted.

Source-only proof candidate; no Lean/lake compilation/axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology InnerProductSpace

namespace ArithCoh.Archimedean

open WentworthCircle WentworthForward InnerProductSpace

variable {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "HC" => WentworthCircle.H

local instance genuineSignedRankOneTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)

/-- ONE actual geometric rank-one piece for the positive physical
nonzero signed Haar Fourier mode n+1. -/
def complexFibreGeometricSignedHaarRankOnePlus
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a ≤ b)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (eps : ℝ) (n : ℕ) : HC →L[ℂ] HC :=
  let Eop := complexFibreExteriorContinuationFullComplexHaar
    C σ hSmooth P A j a b hab hBj
  (transferAbsWeight eps n : ℂ) •
    rankOne ℂ (mode (n.succ : ℤ))
      (Eop.adjoint (mode (n.succ : ℤ)))

/-- Its separately retained NEGATIVE signed counterpart. -/
def complexFibreGeometricSignedHaarRankOneMinus
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a ≤ b)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (eps : ℝ) (n : ℕ) : HC →L[ℂ] HC :=
  let Eop := complexFibreExteriorContinuationFullComplexHaar
    C σ hSmooth P A j a b hab hBj
  (transferAbsWeight eps n : ℂ) •
    rankOne ℂ (mode (-(n.succ : ℤ)))
      (Eop.adjoint (mode (-(n.succ : ℤ))))

/-- Exact operator identity: the actual two-sign geometric transfer
block is the sum of these specific two TRUE rank-one Hilbert
operators, with the adjoint of original outer continuation. -/
theorem complexFibreGeometricSignedHaarTerm_eq_rankOne_pair
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a ≤ b)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (eps : ℝ) (n : ℕ) :
    complexFibreGeometricSignedHaarTransferTerm
      C σ hSmooth P A j a b hab hBj eps n =
    complexFibreGeometricSignedHaarRankOnePlus
      C σ hSmooth P A j a b hab hBj eps n +
    complexFibreGeometricSignedHaarRankOneMinus
      C σ hSmooth P A j a b hab hBj eps n := by
  rw [complexFibreGeometricSignedHaarTransferTerm,
    signedHaarTransferComposed_rankOne_adjoint, smul_add]
  rfl

/-- Explicit ℓ¹ bound for the SUM OF THE TWO SEPARATE RANK-ONE
operator norms, rather than just the norm of their sum. -/
theorem complexFibreGeometricSignedHaarRankOnePair_norm_le
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a ≤ b)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (eps : ℝ) (heps0 : 0 ≤ eps) (heps1 : eps < 1)
    (n : ℕ) :
    ‖complexFibreGeometricSignedHaarRankOnePlus
      C σ hSmooth P A j a b hab hBj eps n‖ +
    ‖complexFibreGeometricSignedHaarRankOneMinus
      C σ hSmooth P A j a b hab hBj eps n‖ ≤
      ‖complexFibreExteriorContinuationFullComplexHaar
        C σ hSmooth P A j a b hab hBj‖ *
          twoSidedTransferSymbolWeight eps n := by
  let Eop := complexFibreExteriorContinuationFullComplexHaar
    C σ hSmooth P A j a b hab hBj
  obtain ⟨hp, hm⟩ :=
    signedHaarRankOneAdjoint_norm_le eps heps0 heps1 Eop n
  have hWeight :
      twoSidedTransferSymbolWeight eps n =
        2 * transferAbsWeight eps n := by
    unfold twoSidedTransferSymbolWeight transferAbsWeight
    ring
  calc
    _ ≤ transferAbsWeight eps n * ‖Eop‖ +
      transferAbsWeight eps n * ‖Eop‖ :=
      add_le_add hp hm
    _ = ‖Eop‖ * twoSidedTransferSymbolWeight eps n := by
      rw [hWeight]
      ring

/-- Literal two-sign rank-ONE nuclear presentation mass is
summable on the complete complex Haar L² operator algebra. -/
theorem complexFibreGeometricSignedHaarRankOne_mass_summable
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a ≤ b)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (eps : ℝ) (heps0 : 0 ≤ eps) (heps1 : eps < 1) :
    Summable (fun n : ℕ =>
      ‖complexFibreGeometricSignedHaarRankOnePlus
        C σ hSmooth P A j a b hab hBj eps n‖ +
      ‖complexFibreGeometricSignedHaarRankOneMinus
        C σ hSmooth P A j a b hab hBj eps n‖) := by
  let Eop := complexFibreExteriorContinuationFullComplexHaar
    C σ hSmooth P A j a b hab hBj
  apply Summable.of_nonneg_of_le
    (fun n => add_nonneg (norm_nonneg _) (norm_nonneg _))
    (complexFibreGeometricSignedHaarRankOnePair_norm_le
      C σ hSmooth P A j a b hab hBj eps heps0 heps1)
    ((twoSidedTransferSymbolWeight_summable
      eps heps0 heps1).mul_left ‖Eop‖)

/-- The actual geometric rank-one mass has the correct
radius-independent O(eps) estimate, now with the two
INDIVIDUAL Hilbert rank-one factors retained explicitly. -/
theorem complexFibreGeometricSignedHaarRankOne_mass_le
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a ≤ b)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (eps : ℝ) (heps0 : 0 ≤ eps) (heps1 : eps < 1) :
    (∑' n : ℕ,
      (‖complexFibreGeometricSignedHaarRankOnePlus
          C σ hSmooth P A j a b hab hBj eps n‖ +
       ‖complexFibreGeometricSignedHaarRankOneMinus
          C σ hSmooth P A j a b hab hBj eps n‖)) ≤
      (2 * ‖haarRealPartToE‖) *
        (4 * eps / (1 - eps) ^ 3) := by
  let Eop := complexFibreExteriorContinuationFullComplexHaar
    C σ hSmooth P A j a b hab hBj
  have hB :=
    complexFibreExteriorContinuationFullComplexHaar_opNorm_le
      C σ hSmooth P A j a b hab hBj
  have hFactor : 0 ≤ (4 * eps / (1 - eps) ^ 3) := by positivity
  calc
    _ ≤ ∑' n : ℕ, ‖Eop‖ *
        twoSidedTransferSymbolWeight eps n :=
      (complexFibreGeometricSignedHaarRankOne_mass_summable
        C σ hSmooth P A j a b hab hBj eps heps0 heps1).tsum_le_tsum
          (complexFibreGeometricSignedHaarRankOnePair_norm_le
            C σ hSmooth P A j a b hab hBj eps heps0 heps1)
          ((twoSidedTransferSymbolWeight_summable
            eps heps0 heps1).mul_left ‖Eop‖)
    _ = ‖Eop‖ * (∑' n : ℕ,
        twoSidedTransferSymbolWeight eps n) := by rw [tsum_mul_left]
    _ ≤ ‖Eop‖ * (4 * eps / (1 - eps) ^ 3) :=
      mul_le_mul_of_nonneg_left
        (twoSidedTransferSymbolWeight_tsum_bound eps heps0 heps1).2
        (norm_nonneg _)
    _ ≤ (2 * ‖haarRealPartToE‖) *
          (4 * eps / (1 - eps) ^ 3) :=
      mul_le_mul_of_nonneg_right hB hFactor

/-- The literal rank-one-series sum coincides with the already
defined original geometric composed transfer operator. -/
theorem complexFibreGeometricSignedHaarRankOne_tsum_eq_operator
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a ≤ b)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (eps : ℝ) :
    (∑' n : ℕ,
      (complexFibreGeometricSignedHaarRankOnePlus
          C σ hSmooth P A j a b hab hBj eps n +
       complexFibreGeometricSignedHaarRankOneMinus
          C σ hSmooth P A j a b hab hBj eps n)) =
    complexFibreGeometricSignedHaarTransferOperator
      C σ hSmooth P A j a b hab hBj eps := by
  unfold complexFibreGeometricSignedHaarTransferOperator
  apply tsum_congr
  intro n
  exact (complexFibreGeometricSignedHaarTerm_eq_rankOne_pair
    C σ hSmooth P A j a b hab hBj eps n).symm

end ArithCoh.Archimedean
end
