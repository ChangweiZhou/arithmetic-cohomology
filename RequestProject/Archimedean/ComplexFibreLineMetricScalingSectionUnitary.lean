module

public import RequestProject.Archimedean.ComplexFibreLineMetricScalingPairing
public import Mathlib.Analysis.Normed.Operator.Extend

/-! Normalized transport of the original degree-zero Hilbert completion
under H ↦ d H, with area density A fixed. The actual pairing scaling proves
the smooth norm factor. The normalized coefficient map extends along the
existing dense isometric embeddings; no continuity or isometry is assumed.
This file makes no operator, spectral or determinant assertion. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped InnerProductSpace

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance lineMetricScalingSectionPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
  (d : ℝ) (hd : 0 < d)

local notation "Hd" => complexFibreSmoothLineCoefficientMetricScale C σ hSmooth L H d hd
local notation "E0" => ComplexFibreLineEnergySection C σ hSmooth L P A H
local notation "E1" => ComplexFibreLineEnergySection C σ hSmooth L P A Hd
local notation "s0" => complexFibreLineEnergySectionEquiv C σ hSmooth L P A H
local notation "s1" => complexFibreLineEnergySectionEquiv C σ hSmooth L P A Hd
local notation "j0" => complexFibreLineL2Embedding C σ hSmooth L P A H
local notation "j1" => complexFibreLineL2Embedding C σ hSmooth L P A Hd

/-- Retain exactly the original smooth section while changing its metric. -/
def complexFibreLineEnergySectionLineMetricScaleEquiv : E0 ≃ₗ[ℂ] E1 :=
  (s0).trans (s1).symm

local notation "e" => complexFibreLineEnergySectionLineMetricScaleEquiv C σ hSmooth L P A H d hd

theorem complexFibreLineEnergySectionLineMetricScaleEquiv_coefficient (f : E0) :
    s1 (e f) = s0 f := rfl

theorem complexFibreLineEnergySectionLineMetricScaleEquiv_inner (f g : E0) :
    ⟪e f, e g⟫_ℂ = (d : ℂ) * ⟪f, g⟫_ℂ := by
  rw [complexFibreLineEnergySection_inner, complexFibreLineEnergySection_inner,
    complexFibreLineEnergySectionLineMetricScaleEquiv_coefficient,
    complexFibreLineEnergySectionLineMetricScaleEquiv_coefficient]
  exact complexFibreIntegratedLinePairing_lineMetricScale C σ hSmooth L P A H d hd _ _

theorem complexFibreLineEnergySectionLineMetricScaleEquiv_norm_sq (f : E0) :
    ‖e f‖ ^ 2 = d * ‖f‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ),
    complexFibreLineEnergySectionLineMetricScaleEquiv_inner]
  exact RCLike.re_ofReal_mul d ⟪f, f⟫_ℂ

theorem complexFibreLineEnergySectionLineMetricScaleEquiv_norm (f : E0) :
    ‖e f‖ = Real.sqrt d * ‖f‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt hd.le]
  exact complexFibreLineEnergySectionLineMetricScaleEquiv_norm_sq C σ hSmooth L P A H d hd f

/-- The normalization is derived from the original integrated A H pairing. -/
def complexFibreLineEnergySectionLineMetricScaleUnitary : E0 ≃ₗᵢ[ℂ] E1 where
  toLinearEquiv := (e).trans
    (LinearEquiv.smulOfNeZero ℂ E1 (Real.sqrt d : ℂ)⁻¹
      (inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hd).ne')))
  norm_map' f := by
    change ‖(Real.sqrt d : ℂ)⁻¹ • e f‖ = ‖f‖
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _),
      complexFibreLineEnergySectionLineMetricScaleEquiv_norm,
      ← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.2 hd).ne', one_mul]

local notation "u" => complexFibreLineEnergySectionLineMetricScaleUnitary C σ hSmooth L P A H d hd

theorem complexFibreLineEnergySectionLineMetricScaleUnitary_apply (f : E0) :
    u f = (Real.sqrt d : ℂ)⁻¹ • e f := rfl

theorem complexFibreLineMetricScaledSectionEmbeddings_norm (f : E0) :
    ‖j1 (u f)‖ = ‖j0 f‖ := by
  rw [(j1).norm_map, (u).norm_map, (j0).norm_map]

/-- Extend the actual normalized smooth map to the original completions. -/
def complexFibreLineL2LineMetricScaleUnitary :
    ComplexFibreLineL2 C σ hSmooth L P A H ≃ₗᵢ[ℂ]
      ComplexFibreLineL2 C σ hSmooth L P A Hd :=
  (u).toLinearEquiv.extendOfIsometry (j0).toLinearMap (j1).toLinearMap
    (complexFibreLineL2Embedding_denseRange C σ hSmooth L P A H)
    (complexFibreLineL2Embedding_denseRange C σ hSmooth L P A Hd)
    (complexFibreLineMetricScaledSectionEmbeddings_norm C σ hSmooth L P A H d hd)

theorem complexFibreLineL2LineMetricScaleUnitary_onSmooth (f : E0) :
    complexFibreLineL2LineMetricScaleUnitary C σ hSmooth L P A H d hd (j0 f) =
      (Real.sqrt d : ℂ)⁻¹ • j1 (e f) := by
  have he := LinearEquiv.extendOfIsometry_eq (u).toLinearEquiv
    (j0).toLinearMap (j1).toLinearMap
    (complexFibreLineL2Embedding_denseRange C σ hSmooth L P A H)
    (complexFibreLineL2Embedding_denseRange C σ hSmooth L P A Hd)
    (complexFibreLineMetricScaledSectionEmbeddings_norm C σ hSmooth L P A H d hd) f
  change complexFibreLineL2LineMetricScaleUnitary C σ hSmooth L P A H d hd (j0 f) = j1 (u f) at he
  rw [he, complexFibreLineEnergySectionLineMetricScaleUnitary_apply, map_smul]

/-- On every original smooth coefficient section the completed map is
exactly multiplication by (sqrt d)⁻¹ followed by its target embedding. -/
theorem complexFibreLineL2LineMetricScaleUnitary_onOriginal
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤) :
    complexFibreLineL2LineMetricScaleUnitary C σ hSmooth L P A H d hd
      (j0 ((s0).symm f)) = (Real.sqrt d : ℂ)⁻¹ • j1 ((s1).symm f) := by
  rw [complexFibreLineL2LineMetricScaleUnitary_onSmooth]
  rfl

end ArithCoh.Archimedean
