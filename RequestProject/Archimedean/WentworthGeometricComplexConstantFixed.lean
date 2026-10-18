module

public import RequestProject.Archimedean.ComplexFibreExteriorContinuationComplexHaar
public import RequestProject.Archimedean.ComplexFibreGeometricExteriorDtNConstantHarmonic
public import RequestProject.Archimedean.WentworthCircleAbsDRealModes
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.Module

set_option autoImplicit false

/-!
# Exact ORIGINAL geometric zero-mode normalization

For a bounded real-Haar outer continuation B, preservation of the
zero-frequency Fourier coefficient is stronger than mean-zero
invariance. A genuine contraction B fixing that coefficient MUST
fix the entire physical constant-one Haar vector: by Cauchy–Schwarz
and the law of cosines, a vector of norm <=1 with constant
Fourier coefficient 1 is exactly the unit constant vector.

Therefore the actual original complexified exterior restriction
E_R^(-1) fixes mode(0) exactly, not merely its Fourier mean.
The new two-sign transfer correction independently kills that
same mode. These two results isolate the constant/mean-zero
normalization used by Wentworth Corollary 3.6.

This is the TRUE Haar Fourier mode zero. No model replacement or
additional harmonic Poisson inverse is introduced.

Source-only. No Lean/lake compilation or axioms audit.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthCircle

local notation "E" => realBoundarySubspace

/-- Original probability-Haar constant vector has unit norm. -/
theorem haar_mode_zero_norm_one : ‖mode 0‖ = 1 :=
  fourierBasis.orthonormal.norm_eq_one 0

/-- The real-valued Haar boundary space contains the GENUINE
constant Fourier mode. The proof uses the actual cosine
projection of mode zero, not a newly chosen constant model. -/
theorem haar_mode_zero_real : mode 0 ∈ E := by
  rw [mem_realBoundarySubspace_iff, realPartH_mode,
    modePartH_re_eq_half_modes]
  simp only [neg_zero]
  have hx : ((2 : ℂ)⁻¹) • (mode 0 + mode 0) = mode 0 := by
    module
  exact hx

/-- A true real-Haar contraction preserving the zeroth signed
Fourier coefficient fixes the original UNIT constant boundary
mode exactly. This rules out mixing the constant into mean-zero
components even though coefficient preservation alone would
not rule it out. -/
theorem realHaarContraction_fixed_physical_constant
    (B : E →L[ℝ] E)
    (hContract : ∀ x : E, ‖B x‖ ≤ ‖x‖)
    (hMean : ∀ x : E,
      coeff ((B x : E) : H) 0 = coeff (x : H) 0) :
    B ⟨mode 0, haar_mode_zero_real⟩ =
      (⟨mode 0, haar_mode_zero_real⟩ : E) := by
  let v : H := (B ⟨mode 0, haar_mode_zero_real⟩ : E)
  have hNorm : ‖v‖ ≤ 1 := by
    have hh := hContract ⟨mode 0, haar_mode_zero_real⟩
    simpa only [haar_mode_zero_norm_one] using hh
  have hCoeff : coeff v 0 = 1 := by
    simpa only [v, coeff_mode, ite_true] using
      hMean ⟨mode 0, haar_mode_zero_real⟩
  have hInner : inner ℂ (mode 0) v = 1 := by
    exact (HilbertBasis.repr_apply_apply fourierBasis v 0).symm.trans hCoeff
  have hInnerRe : (inner ℂ v (mode 0)).re = 1 := by
    rw [inner_re_symm, hInner]
    rfl
  have hSq : ‖v - mode 0‖ ^ 2 = ‖v‖ ^ 2 - 1 := by
    rw [norm_sub_sq, hInnerRe, haar_mode_zero_norm_one]
    ring
  have hNormSq : ‖v‖ ^ 2 ≤ 1 :=
    (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).mpr
      hNorm
  have hZero : ‖v - mode 0‖ = 0 := by
    nlinarith [sq_nonneg ‖v - mode 0‖]
  apply Subtype.ext
  exact sub_eq_zero.mp (norm_eq_zero.mp hZero)

end ArithCoh.Archimedean.WentworthCircle

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology InnerProductSpace

namespace ArithCoh.Archimedean

open WentworthCircle

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf

local instance constantContinuationTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)

/-- The full COMPLEX canonical outer continuation of the ORIGINAL
Riemann-surface harmonic problem fixes mode(0) pointwise.
This upgrades the previously proved zeroth-coefficient law
using its original geometric contraction, with no extra
complex-Haar normalizing assumption. -/
theorem complexFibreExteriorContinuationFullComplexHaar_mode_zero
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a ≤ b)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    complexFibreExteriorContinuationFullComplexHaar
      C σ hSmooth P A j a b hab hBj (mode 0) = mode 0 := by
  let B := complexFibreExteriorContinuationFullRealEndomorphism
    C σ hSmooth P A j a b hab hBj
  have hFix : B ⟨mode 0, haar_mode_zero_real⟩ =
      (⟨mode 0, haar_mode_zero_real⟩ : realBoundarySubspace) :=
    realHaarContraction_fixed_physical_constant B
      (complexFibreExteriorContinuationFullRealEndomorphism_norm_le
        C σ hSmooth P A j a b hab hBj)
      (complexFibreExteriorContinuationFullReal_coeff_zero_eq
        C σ hSmooth P A j a b hab hBj)
  have hAmbient := congrArg
    (fun z : realBoundarySubspace => (z : WentworthCircle.H)) hFix
  change ((B ⟨mode 0, haar_mode_zero_real⟩ : realBoundarySubspace) :
    WentworthCircle.H) = mode 0 at hAmbient
  rw [← complexFibreExteriorContinuationFullComplexHaar_on_real
      C σ hSmooth P A j a b hab hBj
        ⟨mode 0, haar_mode_zero_real⟩] at hAmbient
  exact hAmbient

end ArithCoh.Archimedean
end
