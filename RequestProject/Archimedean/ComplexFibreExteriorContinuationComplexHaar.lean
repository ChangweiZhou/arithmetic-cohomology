module

public import RequestProject.Archimedean.ComplexFibreExteriorContinuationRealRange
public import RequestProject.Archimedean.WentworthHaarRealOperatorComplexificationReality

set_option autoImplicit false

/-!
# True geometric outer harmonic restriction on COMPLEX signed Haar L²

The previous actual real-Haar outer restriction E_R^(-1) is extended
canonically, using real and imaginary Haar projection on the ORIGINAL
complex L² circle. This defines a complex-linear operator that agrees
with the real geometric map, is unique with that property, and
preserves the complete zero-frequency Fourier coefficient.

Its uniform norm is bounded by 2 times the fixed norm of the real
part projection. Sharp norm one is unnecessary for the O(epsilon)
rank-one nuclear estimate. This source does NOT yet establish an
identity with the original geometric jump remainder.

Source-only; no Lean/lake compilation or recursive axiom audit.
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

local instance complexFullExteriorTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)

/-- Canonical complex extension of the actual bounded original
real harmonic continuation from the smaller disk to the larger. -/
def complexFibreExteriorContinuationFullComplexHaar
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a ≤ b)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    HC →L[ℂ] HC :=
  realHaarOperatorComplexification
    (complexFibreExteriorContinuationFullRealEndomorphism
      C σ hSmooth P A j a b hab hBj)

theorem complexFibreExteriorContinuationFullComplexHaar_on_real
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a ≤ b)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (v : E) :
    complexFibreExteriorContinuationFullComplexHaar
        C σ hSmooth P A j a b hab hBj (v : HC) =
      ((complexFibreExteriorContinuationFullRealEndomorphism
        C σ hSmooth P A j a b hab hBj v : E) : HC) :=
  realHaarOperatorComplexification_of_real
    (complexFibreExteriorContinuationFullRealEndomorphism
      C σ hSmooth P A j a b hab hBj) v

/-- A complex-linear map agreeing with the actual real geometric
continuation is this one and no other. -/
theorem complexFibreExteriorContinuationFullComplexHaar_unique
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a ≤ b)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (T : HC →L[ℂ] HC)
    (hT : ∀ v : E,
      T (v : HC) =
        ((complexFibreExteriorContinuationFullRealEndomorphism
          C σ hSmooth P A j a b hab hBj v : E) : HC)) :
    T = complexFibreExteriorContinuationFullComplexHaar
      C σ hSmooth P A j a b hab hBj :=
  realHaarOperatorComplexification_unique
    (complexFibreExteriorContinuationFullRealEndomorphism
      C σ hSmooth P A j a b hab hBj) T hT

/-- Uniform norm on the full COMPLEX two-sided Haar circle,
independent of both radii. -/
theorem complexFibreExteriorContinuationFullComplexHaar_opNorm_le
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a ≤ b)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    ‖complexFibreExteriorContinuationFullComplexHaar
      C σ hSmooth P A j a b hab hBj‖ ≤
      2 * ‖haarRealPartToE‖ := by
  let R := complexFibreExteriorContinuationFullRealEndomorphism
    C σ hSmooth P A j a b hab hBj
  have hR : ‖R‖ ≤ 1 := by
    apply R.opNorm_le_bound (by norm_num : (0 : ℝ) ≤ 1)
    intro v
    simpa only [one_mul] using
      complexFibreExteriorContinuationFullRealEndomorphism_norm_le
        C σ hSmooth P A j a b hab hBj v
  calc
    ‖complexFibreExteriorContinuationFullComplexHaar
      C σ hSmooth P A j a b hab hBj‖ ≤
      2 * ‖haarRealPartToE‖ * ‖R‖ :=
        realHaarOperatorComplexification_opNorm_le R
    _ ≤ 2 * ‖haarRealPartToE‖ * 1 :=
        mul_le_mul_of_nonneg_left hR (by positivity)
    _ = 2 * ‖haarRealPartToE‖ := by ring

/-- Preservation of the COMPLETE complex constant Fourier coefficient,
not just its real part. The real contraction previously preserved its
real coefficient; the complexification preserves both components. -/
theorem complexFibreExteriorContinuationFullComplexHaar_coeff_zero
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a ≤ b)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (v : HC) :
    coeff (complexFibreExteriorContinuationFullComplexHaar
      C σ hSmooth P A j a b hab hBj v) 0 = coeff v 0 := by
  let R := complexFibreExteriorContinuationFullRealEndomorphism
    C σ hSmooth P A j a b hab hBj
  have hRe :=
    complexFibreExteriorContinuationFullReal_coeff_zero_eq
      C σ hSmooth P A j a b hab hBj (haarRealPartToE v)
  have hIm :=
    complexFibreExteriorContinuationFullReal_coeff_zero_eq
      C σ hSmooth P A j a b hab hBj (haarImagPartToE v)
  have hv := congrArg (fun x : HC => coeff x 0)
    (haarReal_add_I_im v)
  rw [coeff_add, coeff_smul] at hv
  rw [complexFibreExteriorContinuationFullComplexHaar,
    realHaarOperatorComplexification_apply, coeff_add, coeff_smul,
    hRe, hIm]
  exact hv

theorem complexFibreExteriorContinuationFullComplexHaar_mean_zero
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a ≤ b)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (v : HC) (hv : coeff v 0 = 0) :
    coeff (complexFibreExteriorContinuationFullComplexHaar
      C σ hSmooth P A j a b hab hBj v) 0 = 0 := by
  rw [complexFibreExteriorContinuationFullComplexHaar_coeff_zero
    C σ hSmooth P A j a b hab hBj v, hv]

end ArithCoh.Archimedean
end
