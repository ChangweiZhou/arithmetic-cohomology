module

public import RequestProject.Archimedean.ComplexFibreLineMetricScalingPairing
public import Mathlib.Analysis.Normed.Operator.Extend

/-! Normalized line-metric transport of the original degree-one Hilbert
completion. Both pre-Hilbert carriers retain the original smooth (0,1)-forms.
The actual form pairing gives the sqrt(d) norm factor and hence the normalized
unitary. Its extension has the specified action on every original smooth form.
No cohomology, operator, spectral or determinant comparison is asserted. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped InnerProductSpace

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance lineMetricScalingFormPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

/-- Express the existing pre-Hilbert inner product on the current original
top-open forms, using the already proved coefficient comparison. -/
theorem complexFibreFormEnergySectionOfSmooth_inner
    (alpha beta : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤) :
    ⟪complexFibreFormEnergySectionOfSmooth C σ hSmooth L P H alpha,
      complexFibreFormEnergySectionOfSmooth C σ hSmooth L P H beta⟫_ℂ =
      complexFibreIntegratedFormPairing C σ hSmooth L P H alpha beta := by
  rw [complexFibreIntegratedFormPairing_eq_lineOne]
  exact complexFibreLineOneL2OfSmooth_inner C σ hSmooth L P H
    (complexFibreOpenLineOneTopEquiv C σ hSmooth L alpha)
    (complexFibreOpenLineOneTopEquiv C σ hSmooth L beta)

variable (d : ℝ) (hd : 0 < d)

local notation "Hd" => complexFibreSmoothLineCoefficientMetricScale C σ hSmooth L H d hd
local notation "F0" => ComplexFibreFormEnergySection C σ hSmooth L P H
local notation "F1" => ComplexFibreFormEnergySection C σ hSmooth L P Hd
local notation "s0" => complexFibreFormEnergySectionOfSmooth C σ hSmooth L P H
local notation "s1" => complexFibreFormEnergySectionOfSmooth C σ hSmooth L P Hd
local notation "j0" => complexFibreFormL2Embedding C σ hSmooth L P H
local notation "j1" => complexFibreFormL2Embedding C σ hSmooth L P Hd

/-- Change only the metric on the same actual smooth form coefficients. -/
def complexFibreFormEnergySectionLineMetricScaleEquiv : F0 ≃ₗ[ℂ] F1 :=
  (s0).symm.trans s1

local notation "e" => complexFibreFormEnergySectionLineMetricScaleEquiv C σ hSmooth L P H d hd

theorem complexFibreFormEnergySectionLineMetricScaleEquiv_onOriginal
    (alpha : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤) :
    e (s0 alpha) = s1 alpha := by
  change s1 ((s0).symm (s0 alpha)) = s1 alpha
  rw [LinearEquiv.symm_apply_apply]

theorem complexFibreFormEnergySectionLineMetricScaleEquiv_inner (f g : F0) :
    ⟪e f, e g⟫_ℂ = (d : ℂ) * ⟪f, g⟫_ℂ := by
  obtain ⟨alpha, rfl⟩ := (s0).surjective f
  obtain ⟨beta, rfl⟩ := (s0).surjective g
  rw [complexFibreFormEnergySectionLineMetricScaleEquiv_onOriginal,
    complexFibreFormEnergySectionLineMetricScaleEquiv_onOriginal,
    complexFibreFormEnergySectionOfSmooth_inner, complexFibreFormEnergySectionOfSmooth_inner]
  exact complexFibreIntegratedFormPairing_lineMetricScale C σ hSmooth L P H d hd alpha beta

theorem complexFibreFormEnergySectionLineMetricScaleEquiv_norm_sq (f : F0) :
    ‖e f‖ ^ 2 = d * ‖f‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ),
    complexFibreFormEnergySectionLineMetricScaleEquiv_inner]
  exact RCLike.re_ofReal_mul d ⟪f, f⟫_ℂ

theorem complexFibreFormEnergySectionLineMetricScaleEquiv_norm (f : F0) :
    ‖e f‖ = Real.sqrt d * ‖f‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt hd.le]
  exact complexFibreFormEnergySectionLineMetricScaleEquiv_norm_sq C σ hSmooth L P H d hd f

/-- Normalize the actual smooth form map using its proved pairing factor. -/
def complexFibreFormEnergySectionLineMetricScaleUnitary : F0 ≃ₗᵢ[ℂ] F1 where
  toLinearEquiv := (e).trans
    (LinearEquiv.smulOfNeZero ℂ F1 (Real.sqrt d : ℂ)⁻¹
      (inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hd).ne')))
  norm_map' f := by
    change ‖(Real.sqrt d : ℂ)⁻¹ • e f‖ = ‖f‖
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _),
      complexFibreFormEnergySectionLineMetricScaleEquiv_norm,
      ← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.2 hd).ne', one_mul]

local notation "u" => complexFibreFormEnergySectionLineMetricScaleUnitary C σ hSmooth L P H d hd

theorem complexFibreFormEnergySectionLineMetricScaleUnitary_apply (f : F0) :
    u f = (Real.sqrt d : ℂ)⁻¹ • e f := rfl

theorem complexFibreLineMetricScaledFormEmbeddings_norm (f : F0) :
    ‖j1 (u f)‖ = ‖j0 f‖ := by
  rw [(j1).norm_map, (u).norm_map, (j0).norm_map]

/-- Extend to the existing Hilbert completions using their actual dense embeddings. -/
def complexFibreFormL2LineMetricScaleUnitary :
    ComplexFibreFormL2 C σ hSmooth L P H ≃ₗᵢ[ℂ]
      ComplexFibreFormL2 C σ hSmooth L P Hd :=
  (u).toLinearEquiv.extendOfIsometry (j0).toLinearMap (j1).toLinearMap
    (complexFibreLineOneL2ToHilbert_denseRange C σ hSmooth L P H)
    (complexFibreLineOneL2ToHilbert_denseRange C σ hSmooth L P Hd)
    (complexFibreLineMetricScaledFormEmbeddings_norm C σ hSmooth L P H d hd)

theorem complexFibreFormL2LineMetricScaleUnitary_onSmooth (f : F0) :
    complexFibreFormL2LineMetricScaleUnitary C σ hSmooth L P H d hd (j0 f) =
      (Real.sqrt d : ℂ)⁻¹ • j1 (e f) := by
  have he := LinearEquiv.extendOfIsometry_eq (u).toLinearEquiv
    (j0).toLinearMap (j1).toLinearMap
    (complexFibreLineOneL2ToHilbert_denseRange C σ hSmooth L P H)
    (complexFibreLineOneL2ToHilbert_denseRange C σ hSmooth L P Hd)
    (complexFibreLineMetricScaledFormEmbeddings_norm C σ hSmooth L P H d hd) f
  change complexFibreFormL2LineMetricScaleUnitary C σ hSmooth L P H d hd (j0 f) = j1 (u f) at he
  rw [he, complexFibreFormEnergySectionLineMetricScaleUnitary_apply, map_smul]

/-- On every original smooth form, the completed map is exactly the target
embedding of that form multiplied by (sqrt d)⁻¹. -/
theorem complexFibreFormL2LineMetricScaleUnitary_onOriginal
    (alpha : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤) :
    complexFibreFormL2LineMetricScaleUnitary C σ hSmooth L P H d hd
      (complexFibreSmoothFormToL2 C σ hSmooth L P H alpha) =
      (Real.sqrt d : ℂ)⁻¹ • complexFibreSmoothFormToL2 C σ hSmooth L P Hd alpha := by
  change complexFibreFormL2LineMetricScaleUnitary C σ hSmooth L P H d hd
      (j0 (s0 alpha)) = (Real.sqrt d : ℂ)⁻¹ • j1 (s1 alpha)
  rw [complexFibreFormL2LineMetricScaleUnitary_onSmooth,
    complexFibreFormEnergySectionLineMetricScaleEquiv_onOriginal]

end ArithCoh.Archimedean
