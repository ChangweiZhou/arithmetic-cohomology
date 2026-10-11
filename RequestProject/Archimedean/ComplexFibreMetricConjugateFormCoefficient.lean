module

public import RequestProject.Archimedean.ComplexFibreIntegratedFormCompletion
public import RequestProject.Archimedean.ComplexFibreSmoothLineMetric

/-!
# Metric conjugation of original smooth line-valued one-forms

The actual Hermitian coefficient metric sends an original (0,1)-form
coefficient a_i to H_i * conj(a_i). This map is conjugate-linear. The original
form descent, metric transition, and inverse-frame identity prove the
complementary overlap law with the holomorphic chart derivative.

This is a coefficient-level construction on the original atlas. It does not
identify the adjunction line omegaAdj with the analytic cotangent bundle.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ComplexConjugate

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance metricConjugateFormPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

/-- The original anti-complex form descent, evaluated at the coordinate vector
one, on every genuine chart overlap. -/
theorem complexFibreOriginalFormCoefficient_transition
    (ω : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤)
    (i j : ComplexFibreLineFrameChartIndex C σ L) {z : ℂ}
    (hz : z ∈ ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
      (complexFibreLineFrameChart C σ hSmooth L j)).source) :
    complexFibreOriginalFormCoefficient C σ hSmooth L ω i z =
      complexFibreLineFrameCoefficient C σ hSmooth L i j z *
        (complexFibreOriginalFormCoefficient C σ hSmooth L ω j
          (((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
            (complexFibreLineFrameChart C σ hSmooth L j)) z) *
          star (deriv ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
            (complexFibreLineFrameChart C σ hSmooth L j)) z)) := by
  classical
  let φ := complexFibreLineFrameChart C σ hSmooth L
  let T := (φ i).symm.trans (φ j)
  have hi : z ∈ (φ i).target := hz.1
  have ht : T z ∈ (φ j).target := (φ j).map_source hz.2
  rw [complexFibreOriginalFormCoefficient, dif_pos hi,
    complexFibreOriginalFormCoefficient, dif_pos ht]
  have hform := ω.property.2.2 i j z
    ⟨⟨hz.1, mem_univ _⟩, ⟨hz.2, mem_univ _⟩⟩
  have h := congrArg (fun F : ℂ →L[ℝ] ℂ => F 1) hform
  change ω.val i ⟨z, hz.1, mem_univ _⟩ 1 =
    complexFibreLineFrameCoefficient C σ hSmooth L i j z *
      (ω.val j ⟨T z, ht, mem_univ _⟩ ((fderiv ℝ T z) 1)) at h
  rw [(complexFibreFrameTransition_hasDerivAt C σ hSmooth L i j hz).complexToReal_fderiv.fderiv] at h
  change ω.val i ⟨z, hz.1, mem_univ _⟩ 1 =
    complexFibreLineFrameCoefficient C σ hSmooth L i j z *
      (ω.val j ⟨T z, ht, mem_univ _⟩ (deriv T z * 1)) at h
  rw [ω.property.2.1 j ⟨T z, ht, mem_univ _⟩ (deriv T z) 1] at h
  simpa only [mul_comm (star (deriv T z))] using h

variable (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

/-- Literal metric conjugation of the zero-extended original form coefficient. -/
def complexFibreMetricConjugateFormCoefficient
    (ω : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤)
    (i : ComplexFibreLineFrameChartIndex C σ L) (z : ℂ) : ℂ :=
  (H.weight i z : ℂ) * conj (complexFibreOriginalFormCoefficient C σ hSmooth L ω i z)

theorem complexFibreMetricConjugateFormCoefficient_add
    (ω η : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤)
    (i : ComplexFibreLineFrameChartIndex C σ L) (z : ℂ) :
    complexFibreMetricConjugateFormCoefficient C σ hSmooth L H (ω + η) i z =
      complexFibreMetricConjugateFormCoefficient C σ hSmooth L H ω i z +
      complexFibreMetricConjugateFormCoefficient C σ hSmooth L H η i z := by
  classical
  have h : complexFibreOriginalFormCoefficient C σ hSmooth L (ω + η) i z =
      complexFibreOriginalFormCoefficient C σ hSmooth L ω i z +
      complexFibreOriginalFormCoefficient C σ hSmooth L η i z := by
    unfold complexFibreOriginalFormCoefficient
    split_ifs
    · rfl
    · simp
  simp only [complexFibreMetricConjugateFormCoefficient, h, map_add, mul_add]

theorem complexFibreMetricConjugateFormCoefficient_smul
    (a : ℂ) (ω : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤)
    (i : ComplexFibreLineFrameChartIndex C σ L) (z : ℂ) :
    complexFibreMetricConjugateFormCoefficient C σ hSmooth L H (a • ω) i z =
      conj a * complexFibreMetricConjugateFormCoefficient C σ hSmooth L H ω i z := by
  classical
  have h : complexFibreOriginalFormCoefficient C σ hSmooth L (a • ω) i z =
      a * complexFibreOriginalFormCoefficient C σ hSmooth L ω i z := by
    unfold complexFibreOriginalFormCoefficient
    split_ifs
    · rfl
    · simp
  simp only [complexFibreMetricConjugateFormCoefficient, h, map_mul]
  ring

/-- The coefficient family is explicitly conjugate-linear over the original
complex form space. -/
def complexFibreMetricConjugateFormCoefficientMap :
    complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤ →ₗ⋆[ℂ]
      (ComplexFibreLineFrameChartIndex C σ L → ℂ → ℂ) where
  toFun := complexFibreMetricConjugateFormCoefficient C σ hSmooth L H
  map_add' := by
    intro ω η
    funext i z
    exact complexFibreMetricConjugateFormCoefficient_add C σ hSmooth L H ω η i z
  map_smul' := by
    intro a ω
    funext i z
    exact complexFibreMetricConjugateFormCoefficient_smul C σ hSmooth L H a ω i z

private theorem metricConjugate_covariance_algebra
    (g r h a d : ℂ) (hgr : g * r = 1) :
    (Complex.normSq r : ℂ) * h * conj (g * (a * star d)) =
      g⁻¹ * (h * conj a) * d := by
  have hc : conj r * conj g = 1 := by
    simpa only [map_mul, map_one, mul_comm] using congrArg conj hgr
  rw [Complex.normSq_eq_conj_mul_self]
  simp only [map_mul, Complex.star_def, Complex.conj_conj]
  calc
    conj r * r * h * (conj g * (conj a * d)) =
        (conj r * conj g) * (r * (h * conj a) * d) := by ring
    _ = r * (h * conj a) * d := by rw [hc, one_mul]
    _ = g⁻¹ * (h * conj a) * d := by
      rw [eq_inv_of_mul_eq_one_right hgr]

/-- Metric conjugation converts the genuine anti-holomorphic form transition
into the inverse line-frame transition times the holomorphic chart derivative. -/
theorem complexFibreMetricConjugateFormCoefficient_transition
    (ω : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤)
    (i j : ComplexFibreLineFrameChartIndex C σ L) {z : ℂ}
    (hz : z ∈ ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
      (complexFibreLineFrameChart C σ hSmooth L j)).source) :
    complexFibreMetricConjugateFormCoefficient C σ hSmooth L H ω i z =
      (complexFibreLineFrameCoefficient C σ hSmooth L i j z)⁻¹ *
        complexFibreMetricConjugateFormCoefficient C σ hSmooth L H ω j
          (((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
            (complexFibreLineFrameChart C σ hSmooth L j)) z) *
        deriv ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
          (complexFibreLineFrameChart C σ hSmooth L j)) z := by
  unfold complexFibreMetricConjugateFormCoefficient
  rw [complexFibreOriginalFormCoefficient_transition C σ hSmooth L ω i j hz,
    H.transition i j z hz, Complex.ofReal_mul]
  exact metricConjugate_covariance_algebra _ _ _ _ _
    (complexFibreLineFrameCoefficient_mul_reverse_transport C σ hSmooth L i j z hz)

end ArithCoh.Archimedean

