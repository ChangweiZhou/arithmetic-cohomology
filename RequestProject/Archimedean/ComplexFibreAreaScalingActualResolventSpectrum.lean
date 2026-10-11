module

public import RequestProject.Archimedean.ComplexFibreAreaScalingActualSpectrum

/-!
# M2: actual compact-resolvent eigenvalues of the accepted transported basis

The input is the genuine complete geometric scaled Laplacian eigenbasis
already checked and merged in main. It is NOT redefined or reproved.
Only the resolvent shift and actual (1 + T*T)^(-1) eigen-equation remain.
No spectral model, assumed heat comparison, GAGA or Quillen bridge.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped Topology InnerProductSpace

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance areaActualResolventPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
  (c : ℝ) (hc : 0 < c)

local notation "A1" => complexFibreSmoothAreaDensityScale C σ hSmooth L A c hc
local notation "BT" => complexFibreAreaScaleTransportedResolventHilbertBasis
  C σ hSmooth L P A H c hc
local notation "I" => ComplexFibreIntegratedResolventBasisIndex C σ hSmooth L P A H
local notation "ev" => complexFibreIntegratedResolventBasisLaplacianEigenvalue
  C σ hSmooth L P A H

/-- Real nonnegative eigenvalues remain away from the resolvent singularity
under positive constant area scaling. -/
theorem realAreaScale_laplacianShift_ne_zero
    (c0 : ℝ) (hc0 : 0 < c0) (lam : ℝ) (hlam : 0 ≤ lam) :
    (1 : ℂ) + (c0 : ℂ)⁻¹ * (lam : ℂ) ≠ 0 := by
  have hpos : 0 < (1 : ℝ) + c0⁻¹ * lam := by
    apply add_pos_of_pos_of_nonneg zero_lt_one
    exact mul_nonneg (inv_nonneg.mpr hc0.le) hlam
  have hz : (((1 : ℝ) + c0⁻¹ * lam : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt hpos)
  simpa only [Complex.ofReal_add, Complex.ofReal_one,
    Complex.ofReal_mul, Complex.ofReal_inv] using hz

/-- The complete transported basis vectors belong to the eigenspaces of
the ACTUAL scaled compact resolvent, for the exactly transformed eigenvalues.
No arbitrary Hilbert-index identification or spectral premise is introduced. -/
theorem complexFibreAreaScaleTransportedBasis_mem_originalScaledResolvent
    (i : I) :
    BT i ∈ complexFibreIntegratedResolventEigenspace
      C σ hSmooth L P A1 H
      ((1 + ((c : ℂ)⁻¹) * ((ev i : ℝ) : ℂ))⁻¹) := by
  have hshift :
      (1 : ℂ) + ((c : ℂ)⁻¹) * ((ev i : ℝ) : ℂ) ≠ 0 :=
    realAreaScale_laplacianShift_ne_zero c hc (ev i)
      (complexFibreIntegratedResolventBasisLaplacianEigenvalue_nonneg
        C σ hSmooth L P A H i)
  rw [← complexFibreIntegratedWeakLaplacianEigenspace_eq_resolvent
    C σ hSmooth L P A1 H
    (((c : ℂ)⁻¹) * ((ev i : ℝ) : ℂ)) hshift]
  exact complexFibreAreaScaleTransportedBasis_mem_originalScaledLaplacian
    C σ hSmooth L P A H c hc i

end ArithCoh.Archimedean
