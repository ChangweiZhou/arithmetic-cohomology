module

public import RequestProject.Archimedean.WentworthActualGeometricDtNRankOneDecomposition
public import RequestProject.Archimedean.WentworthActualAnnulusRankOneNuclearMass

set_option autoImplicit false

/-!
# Four ACTUAL signed rank-one geometric DtN series: explicit nuclear witness

The ORIGINAL complex compact-exterior bounded normal correction
Q_geom,C was constructed from the global harmonic Green problem
and, independently, identified with A_epsilon - T_epsilon.

Both A_epsilon and T_epsilon are now decomposed into distinct
positive and negative Hilbert rank-one operators on the SAME
physical two-sided probability-Haar complex L² circle.

This file states the LITERAL four-family rank-one decomposition,
and proves the sum of their INDIVIDUAL operator norms is bounded
by

  4 eps²/(1-eps)³ +
  2||Re_H|| * 4 eps/(1-eps)³.

Unlike the norm estimate of an arbitrary bounded correction,
this is a concrete nuclear witness for the ACTUAL original
geometric normal defect. It is not yet an API-level Schatten-1
operator nor a construction of a Fredholm/zeta determinant;
the physical two-sided plumbing jump is also distinct.

No assumptions replace the geometric Q or original continuation.
SOURCE ONLY; no compilation, CI, or recursive axiom audit.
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

local instance originalNuclearWitnessTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)

/-- Source-level LITERAL rank-one-series representation of the
ORIGINAL compact-exterior complex DtN normal-minus-|D|,
not an abstract Hilbert-space operator selected by fiat. -/
theorem complexFibreActualExteriorBoundedFourierDefectComplex_eq_four_rankOne_families
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a < b)
    (hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    complexFibreActualExteriorBoundedFourierDefectComplex
      C σ hSmooth P A j a b hab hAj hBj =
    (∑' n : ℕ,
      (signedHaarAnnulusRankOnePlus (Real.exp (a-b)) n +
       signedHaarAnnulusRankOneMinus (Real.exp (a-b)) n)) -
    (∑' n : ℕ,
      (complexFibreGeometricSignedHaarRankOnePlus
        C σ hSmooth P A j a b hab.le hBj
          (Real.exp (a-b)) n +
       complexFibreGeometricSignedHaarRankOneMinus
        C σ hSmooth P A j a b hab.le hBj
          (Real.exp (a-b)) n)) := by
  rw [complexFibreActualExteriorBoundedFourierDefectComplex_eq_rankOne_annulus_sub_transfer
    C σ hSmooth P A j a b hab hAj hBj]
  rw [signedHaarAnnulusRankOne_tsum_eq_operator]
  rw [complexFibreGeometricSignedHaarRankOne_tsum_eq_operator]

/-- A fully concrete ℓ¹ nuclear presentation MASS BOUND for
the original geometric Q, summing the FOUR separate signed
rank-one operator families rather than just a norm of their
difference. No Schatten-1 norm is silently introduced. -/
theorem complexFibreActualExteriorDtN_four_rankOne_nuclear_mass_le
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a < b)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    (∑' n : ℕ,
      (‖signedHaarAnnulusRankOnePlus (Real.exp (a-b)) n‖ +
       ‖signedHaarAnnulusRankOneMinus (Real.exp (a-b)) n‖)) +
    (∑' n : ℕ,
      (‖complexFibreGeometricSignedHaarRankOnePlus
         C σ hSmooth P A j a b hab.le hBj
           (Real.exp (a-b)) n‖ +
       ‖complexFibreGeometricSignedHaarRankOneMinus
         C σ hSmooth P A j a b hab.le hBj
           (Real.exp (a-b)) n‖)) ≤
    4*(Real.exp (a-b))^2/(1-Real.exp (a-b))^3 +
      (2*‖haarRealPartToE‖) *
        (4*Real.exp (a-b)/(1-Real.exp (a-b))^3) := by
  let eps : ℝ := Real.exp (a-b)
  have hpos : 0 ≤ eps := (Real.exp_pos _).le
  have hlt : eps < 1 :=
    Real.exp_lt_one_iff.mpr (sub_neg.mpr hab)
  exact add_le_add
    (signedHaarAnnulusRankOne_mass_le eps hpos hlt)
    (complexFibreGeometricSignedHaarRankOne_mass_le
      C σ hSmooth P A j a b hab.le hBj eps hpos hlt)

end ArithCoh.Archimedean
end
