module

public import RequestProject.Archimedean.ComplexFibreIntegratedH0Metric
public import RequestProject.Archimedean.ComplexFibreAreaScalingEnergy

/-! Constant-area transport of the actual degree-zero cohomology metric.

The canonical map preserves the original Dolbeault class and its smooth
representative. Its norm scales by sqrt c, as proved from the actual A H
pairing. Multiplication by the reciprocal square root then supplies a
separate linear isometry. No metric compatibility is assumed.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped InnerProductSpace

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance integratedH0AreaScalingPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
  (c : ℝ) (hc : 0 < c)

local notation "Ac" => complexFibreSmoothAreaDensityScale C σ hSmooth L A c hc
local notation "H0" => ComplexFibreIntegratedH0 C σ hSmooth L P A H
local notation "H0c" => ComplexFibreIntegratedH0 C σ hSmooth L P Ac H

/-- Canonical transport is the identity on the original Dolbeault class. -/
def complexFibreIntegratedH0AreaScaleEquiv : H0 ≃ₗ[ℂ] H0c :=
  LinearEquiv.refl ℂ ((complexFibreLineDolbeaultComplex C σ hSmooth L).homology 0)

local notation "e" => complexFibreIntegratedH0AreaScaleEquiv C σ hSmooth L P A H c hc

/-- The actual smooth representative is unchanged by canonical transport. -/
theorem complexFibreIntegratedH0AreaScaleEquiv_representative (u : H0) :
    complexFibreIntegratedH0EquivSmoothKernel C σ hSmooth L P Ac H (e u) =
      complexFibreIntegratedH0EquivSmoothKernel C σ hSmooth L P A H u := rfl

theorem complexFibreIntegratedH0AreaScaleEquiv_inner (u v : H0) :
    ⟪e u, e v⟫_ℂ = (c : ℂ) * ⟪u, v⟫_ℂ := by
  rw [complexFibreIntegratedH0_inner, complexFibreIntegratedH0_inner,
    complexFibreIntegratedH0AreaScaleEquiv_representative,
    complexFibreIntegratedH0AreaScaleEquiv_representative]
  exact complexFibreIntegratedLinePairing_areaScale C σ hSmooth L P A H c hc _ _

theorem complexFibreIntegratedH0AreaScaleEquiv_norm_sq (u : H0) :
    ‖e u‖ ^ 2 = c * ‖u‖ ^ 2 := by
  rw [complexFibreIntegratedH0_norm_sq, complexFibreIntegratedH0_norm_sq,
    complexFibreIntegratedH0AreaScaleEquiv_representative]
  exact complexFibreIntegratedScalarEnergy_areaScale C σ hSmooth L P A H c hc _

theorem complexFibreIntegratedH0AreaScaleEquiv_norm (u : H0) :
    ‖e u‖ = Real.sqrt c * ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt hc.le]
  exact complexFibreIntegratedH0AreaScaleEquiv_norm_sq C σ hSmooth L P A H c hc u

/-- The normalized transport is proved isometric using the preceding actual
cohomology norm computation. It differs from the canonical identity by c^-1/2. -/
def complexFibreIntegratedH0AreaScaleUnitary : H0 ≃ₗᵢ[ℂ] H0c where
  toLinearEquiv := (e).trans
    (LinearEquiv.smulOfNeZero ℂ H0c (Real.sqrt c : ℂ)⁻¹
      (inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hc).ne')))
  norm_map' u := by
    change ‖(Real.sqrt c : ℂ)⁻¹ • e u‖ = ‖u‖
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _),
      complexFibreIntegratedH0AreaScaleEquiv_norm C σ hSmooth L P A H c hc u,
      ← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.2 hc).ne', one_mul]

theorem complexFibreIntegratedH0AreaScaleUnitary_apply (u : H0) :
    complexFibreIntegratedH0AreaScaleUnitary C σ hSmooth L P A H c hc u =
      (Real.sqrt c : ℂ)⁻¹ • e u := rfl

/-- This explicit scalar relation is the input for the top-exterior norm
factor of the genuine determinant line. -/
theorem complexFibreIntegratedH0AreaScaleEquiv_eq_sqrt_smul (u : H0) :
    e u = (Real.sqrt c : ℂ) •
      complexFibreIntegratedH0AreaScaleUnitary C σ hSmooth L P A H c hc u := by
  rw [complexFibreIntegratedH0AreaScaleUnitary_apply, smul_smul,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hc).ne'), one_smul]

end ArithCoh.Archimedean
