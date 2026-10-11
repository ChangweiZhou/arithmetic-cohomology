module

public import RequestProject.Archimedean.ComplexFibreIntegratedH0Metric
public import RequestProject.Archimedean.ComplexFibreLineMetricScalingPairing

/-! Constant line-metric transport of the actual degree-zero cohomology metric.

The canonical map preserves the original Dolbeault class and its smooth
representative. Its norm scales by sqrt d, as proved from the actual A H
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

local instance integratedH0LineMetricScalingPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
  (d : ℝ) (hd : 0 < d)

local notation "Hd" => complexFibreSmoothLineCoefficientMetricScale C σ hSmooth L H d hd
local notation "H0" => ComplexFibreIntegratedH0 C σ hSmooth L P A H
local notation "H0d" => ComplexFibreIntegratedH0 C σ hSmooth L P A Hd

/-- Canonical transport is the identity on the original Dolbeault class. -/
def complexFibreIntegratedH0LineMetricScaleEquiv : H0 ≃ₗ[ℂ] H0d :=
  LinearEquiv.refl ℂ ((complexFibreLineDolbeaultComplex C σ hSmooth L).homology 0)

local notation "e" => complexFibreIntegratedH0LineMetricScaleEquiv C σ hSmooth L P A H d hd

/-- The actual smooth representative is unchanged by canonical transport. -/
theorem complexFibreIntegratedH0LineMetricScaleEquiv_representative (u : H0) :
    complexFibreIntegratedH0EquivSmoothKernel C σ hSmooth L P A Hd (e u) =
      complexFibreIntegratedH0EquivSmoothKernel C σ hSmooth L P A H u := rfl

theorem complexFibreIntegratedH0LineMetricScaleEquiv_inner (u v : H0) :
    ⟪e u, e v⟫_ℂ = (d : ℂ) * ⟪u, v⟫_ℂ := by
  rw [complexFibreIntegratedH0_inner, complexFibreIntegratedH0_inner,
    complexFibreIntegratedH0LineMetricScaleEquiv_representative,
    complexFibreIntegratedH0LineMetricScaleEquiv_representative]
  exact complexFibreIntegratedLinePairing_lineMetricScale C σ hSmooth L P A H d hd _ _

theorem complexFibreIntegratedH0LineMetricScaleEquiv_norm_sq (u : H0) :
    ‖e u‖ ^ 2 = d * ‖u‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ),
    complexFibreIntegratedH0LineMetricScaleEquiv_inner]
  exact RCLike.re_ofReal_mul d ⟪u, u⟫_ℂ

theorem complexFibreIntegratedH0LineMetricScaleEquiv_norm (u : H0) :
    ‖e u‖ = Real.sqrt d * ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt hd.le]
  exact complexFibreIntegratedH0LineMetricScaleEquiv_norm_sq C σ hSmooth L P A H d hd u

/-- The normalized transport is proved isometric using the preceding actual
cohomology norm computation. It differs from the canonical identity by d^-1/2. -/
def complexFibreIntegratedH0LineMetricScaleUnitary : H0 ≃ₗᵢ[ℂ] H0d where
  toLinearEquiv := (e).trans
    (LinearEquiv.smulOfNeZero ℂ H0d (Real.sqrt d : ℂ)⁻¹
      (inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hd).ne')))
  norm_map' u := by
    change ‖(Real.sqrt d : ℂ)⁻¹ • e u‖ = ‖u‖
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _),
      complexFibreIntegratedH0LineMetricScaleEquiv_norm C σ hSmooth L P A H d hd u,
      ← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.2 hd).ne', one_mul]

theorem complexFibreIntegratedH0LineMetricScaleUnitary_apply (u : H0) :
    complexFibreIntegratedH0LineMetricScaleUnitary C σ hSmooth L P A H d hd u =
      (Real.sqrt d : ℂ)⁻¹ • e u := rfl

/-- This explicit scalar relation is the input for the top-exterior norm
factor of the genuine determinant line. -/
theorem complexFibreIntegratedH0LineMetricScaleEquiv_eq_sqrt_smul (u : H0) :
    e u = (Real.sqrt d : ℂ) •
      complexFibreIntegratedH0LineMetricScaleUnitary C σ hSmooth L P A H d hd u := by
  rw [complexFibreIntegratedH0LineMetricScaleUnitary_apply, smul_smul,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hd).ne'), one_smul]

end ArithCoh.Archimedean
