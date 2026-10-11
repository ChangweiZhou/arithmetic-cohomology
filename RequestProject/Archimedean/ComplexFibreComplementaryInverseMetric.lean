module

public import RequestProject.Archimedean.ComplexFibreComplementaryHolomorphicSections

/-!
# Original smooth forms from actual complementary holomorphic sections

The literal inverse of metric conjugation is conj(t_i) / H_i. Its smoothness
and original form descent follow from holomorphy, the positive smooth metric,
and the genuine inverse-frame and chart-derivative transition identities.
The construction is conjugate-linear and recovers every complementary
coefficient exactly. It is independent of a partition or area density.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff ComplexConjugate

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance complementaryInverseMetricPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

/-- The original coefficient obtained by inverse metric conjugation. -/
def complexFibreComplementaryInverseMetricCoefficient
    (t : ComplexFibreComplementaryHolomorphicSections C σ hSmooth L)
    (i : ComplexFibreLineFrameChartIndex C σ L) (z : ℂ) : ℂ :=
  conj (t.val i z) / (H.weight i z : ℂ)

theorem complexFibreComplementaryInverseMetricCoefficient_contDiffOn
    (t : ComplexFibreComplementaryHolomorphicSections C σ hSmooth L)
    (i : ComplexFibreLineFrameChartIndex C σ L) :
    ContDiffOn ℝ ∞ (complexFibreComplementaryInverseMetricCoefficient C σ hSmooth L H t i)
      (complexFibreLineFrameChart C σ hSmooth L i).target := by
  have ht := ((t.property.1 i).contDiffOn_of_completeSpace (n := ∞)).restrict_scalars ℝ
  have hconj : ContDiffOn ℝ ∞ (fun z => conj (t.val i z))
      (complexFibreLineFrameChart C σ hSmooth L i).target :=
    Complex.conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn ht
  have hweight : ContDiffOn ℝ ∞ (fun z => (H.weight i z : ℂ))
      (complexFibreLineFrameChart C σ hSmooth L i).target :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (H.smooth i)
  simpa only [complexFibreComplementaryInverseMetricCoefficient, div_eq_mul_inv] using
    hconj.mul (hweight.inv
      (fun z hz => Complex.ofReal_ne_zero.mpr (ne_of_gt (H.positive i z hz))))

private theorem complementaryInverseMetric_covariance_algebra
    (g r : ℂ) (hj : ℝ) (t d : ℂ) (hgr : g * r = 1) (hhj : hj ≠ 0) :
    conj (g⁻¹ * t * d) / ((Complex.normSq r : ℂ) * (hj : ℂ)) =
      g * (conj t / (hj : ℂ) * star d) := by
  have hg : g ≠ 0 := left_ne_zero_of_mul_eq_one hgr
  have hr : r = g⁻¹ := eq_inv_of_mul_eq_one_right hgr
  have hcg : conj g ≠ 0 := by
    intro hzero
    have hz := congrArg conj hzero
    simp only [Complex.conj_conj, map_zero] at hz
    exact hg hz
  have hHj : (hj : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hhj
  rw [hr, Complex.normSq_eq_conj_mul_self]
  simp only [map_mul, map_inv₀, Complex.star_def]
  field_simp [hg, hcg, hHj] <;> ring

/-- Inverse metric conjugation satisfies the actual original (0,1)-form
coefficient transition on every original chart overlap. -/
theorem complexFibreComplementaryInverseMetricCoefficient_transition
    (t : ComplexFibreComplementaryHolomorphicSections C σ hSmooth L)
    (i j : ComplexFibreLineFrameChartIndex C σ L) {z : ℂ}
    (hz : z ∈ ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
      (complexFibreLineFrameChart C σ hSmooth L j)).source) :
    complexFibreComplementaryInverseMetricCoefficient C σ hSmooth L H t i z =
      complexFibreLineFrameCoefficient C σ hSmooth L i j z *
        (complexFibreComplementaryInverseMetricCoefficient C σ hSmooth L H t j
          (((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
            (complexFibreLineFrameChart C σ hSmooth L j)) z) *
          star (deriv ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
            (complexFibreLineFrameChart C σ hSmooth L j)) z)) := by
  unfold complexFibreComplementaryInverseMetricCoefficient
  rw [t.property.2.1 i j z hz, H.transition i j z hz, Complex.ofReal_mul]
  exact complementaryInverseMetric_covariance_algebra _ _ _ _ _
    (complexFibreLineFrameCoefficient_mul_reverse_transport C σ hSmooth L i j z hz)
    (ne_of_gt (H.positive j _ ((complexFibreLineFrameChart C σ hSmooth L j).map_source hz.2)))

/-- The inverse coefficient family defines an original global smooth form,
with its original anti-complex linearity and frame descent proved directly. -/
def complexFibreComplementaryInverseMetricForm
    (t : ComplexFibreComplementaryHolomorphicSections C σ hSmooth L) :
    complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤ := by
  let a := complexFibreComplementaryInverseMetricCoefficient C σ hSmooth L H t
  refine ⟨fun i z => form01 (a i z.val), ?_, ?_, ?_⟩
  · intro i
    refine ⟨fun z => form01 (a i z), ?_, fun _ => rfl⟩
    change ContDiffOn ℝ ∞ (fun z => a i z • dbarz) _
    exact ((complexFibreComplementaryInverseMetricCoefficient_contDiffOn
      C σ hSmooth L H t i).smul contDiffOn_const).mono (fun _ hz => hz.1)
  · intro i z b v
    change a i z.val * star (b * v) = star b * (a i z.val * star v)
    rw [star_mul']
    ring
  · intro i j z hz
    let T := (complexFibreLineFrameChart C σ hSmooth L i).symm.trans
      (complexFibreLineFrameChart C σ hSmooth L j)
    have hij : z ∈ T.source := ⟨hz.1.1, hz.2.1⟩
    ext v
    change a i z * star v =
      complexFibreLineFrameCoefficient C σ hSmooth L i j z *
        (a j (T z) * star ((fderiv ℝ T z) v))
    rw [(complexFibreFrameTransition_hasDerivAt C σ hSmooth L i j hij).complexToReal_fderiv.fderiv]
    change a i z * star v =
      complexFibreLineFrameCoefficient C σ hSmooth L i j z *
        (a j (T z) * star (deriv T z * v))
    dsimp only [a]
    rw [complexFibreComplementaryInverseMetricCoefficient_transition C σ hSmooth L H t i j hij]
    rw [star_mul']
    ring

/-- The zero-extended original coefficient is exactly the prescribed inverse
metric coefficient, including outside the chart target. -/
theorem complexFibreComplementaryInverseMetricForm_coefficient
    (t : ComplexFibreComplementaryHolomorphicSections C σ hSmooth L)
    (i : ComplexFibreLineFrameChartIndex C σ L) (z : ℂ) :
    complexFibreOriginalFormCoefficient C σ hSmooth L
      (complexFibreComplementaryInverseMetricForm C σ hSmooth L H t) i z =
        conj (t.val i z) / (H.weight i z : ℂ) := by
  classical
  by_cases hz : z ∈ (complexFibreLineFrameChart C σ hSmooth L i).target
  · rw [complexFibreOriginalFormCoefficient, dif_pos hz]
    change (conj (t.val i z) / (H.weight i z : ℂ)) * star (1 : ℂ) = _
    rw [star_one, mul_one]
  · rw [complexFibreOriginalFormCoefficient, dif_neg hz, t.property.2.2 i z hz]
    simp

/-- Actual metric conjugation recovers the given complementary section on
every original chart, without an assumed representation theorem. -/
theorem complexFibreComplementaryInverseMetricForm_metricConjugate
    (t : ComplexFibreComplementaryHolomorphicSections C σ hSmooth L)
    (i : ComplexFibreLineFrameChartIndex C σ L) (z : ℂ) :
    complexFibreMetricConjugateFormCoefficient C σ hSmooth L H
      (complexFibreComplementaryInverseMetricForm C σ hSmooth L H t) i z = t.val i z := by
  rw [complexFibreMetricConjugateFormCoefficient,
    complexFibreComplementaryInverseMetricForm_coefficient]
  by_cases hz : z ∈ (complexFibreLineFrameChart C σ hSmooth L i).target
  · have hH : (H.weight i z : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (H.positive i z hz))
    simp only [map_div₀, Complex.conj_conj, Complex.conj_ofReal]
    field_simp
  · rw [t.property.2.2 i z hz]
    simp

/-- The actual inverse construction is conjugate-linear. -/
def complexFibreComplementaryInverseMetricFormMap :
    ComplexFibreComplementaryHolomorphicSections C σ hSmooth L →ₗ⋆[ℂ]
      complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤ where
  toFun := complexFibreComplementaryInverseMetricForm C σ hSmooth L H
  map_add' := by
    intro t u
    apply Subtype.ext
    funext i z
    ext v
    change (conj (t.val i z.val + u.val i z.val) / (H.weight i z.val : ℂ)) * star v =
      (conj (t.val i z.val) / (H.weight i z.val : ℂ)) * star v +
        (conj (u.val i z.val) / (H.weight i z.val : ℂ)) * star v
    rw [map_add, add_div, add_mul]
  map_smul' := by
    intro b t
    apply Subtype.ext
    funext i z
    ext v
    change (conj (b * t.val i z.val) / (H.weight i z.val : ℂ)) * star v =
      conj b * ((conj (t.val i z.val) / (H.weight i z.val : ℂ)) * star v)
    rw [map_mul]
    ring

end ArithCoh.Archimedean
