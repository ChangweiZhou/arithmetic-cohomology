module

public import RequestProject.Jorgenson.Surface.HodgeStarConjExtension
public import RequestProject.Jorgenson.Surface.AtlasPort.IntegratedDbarOperator

/-!
# The conjugate-linear Hodge star on a spin line atlas

A `LineAtlas` is *spin* (`IsSpinLine`) when its line cocycle squares to the derivative of the
coordinate changes, `g_ij² = (φ_j ∘ φ_i⁻¹)'`: the line `S` then satisfies `S ⊗ S ≅ K`, so
`K ⊗ S⁻¹ ≅ S` and the Serre-dual line is `S` itself.

For an area density `A` and two line metrics `H₁, H₂` with `H₂ A H₁ = 1` on the chart targets,
the chart formula `α ↦ H₁ · conj α` sends smooth `S`-valued `(0,1)`-forms to smooth sections of
`S` (`hodgeSection`), with inverse `s ↦ A H₂ conj s` (`hodgeForm`), and

  `⟪⋆α, ⋆β⟫_{L²(A, H₂)} = ⟪β, α⟫_{L²(H₁)}`.

It extends to a star-linear equivalence `hodgeStar : L²-forms(H₁) ≃ₗ⋆[ℂ] L²-sections(A, H₂)`
of the actual Hilbert completions (`hodgeStar_inner`, `hodgeStar_smooth`).
-/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped InnerProductSpace ComplexConjugate ContDiff

set_option linter.unusedSectionVars false

namespace ArithCoh.Archimedean.AtlasPort.HodgeStar

open ArithCoh.Archimedean.AtlasPort

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

/-- The line of `𝔛` is a square root of the canonical line. -/
def IsSpinLine : Prop :=
  ∀ i j z, z ∈ ((complexFibreLineFrameChart 𝔛 i).symm.trans
      (complexFibreLineFrameChart 𝔛 j)).source →
    complexFibreLineFrameCoefficient 𝔛 i j z ^ 2 =
      deriv ((complexFibreLineFrameChart 𝔛 i).symm.trans (complexFibreLineFrameChart 𝔛 j)) z

variable {𝔛}

/-- Top-open transition membership gives the original transition membership. -/
theorem top_source {i j : 𝔛.ι} {z : ℂ}
    (hz : z ∈ ((complexFibreOpenLineFrameChart 𝔛 ⊤ i).symm.trans
      (complexFibreOpenLineFrameChart 𝔛 ⊤ j)).source) :
    z ∈ ((complexFibreLineFrameChart 𝔛 i).symm.trans (complexFibreLineFrameChart 𝔛 j)).source :=
  ⟨hz.1.1, hz.2.1⟩

theorem form_apply (fm : complexFibreOpenSmoothLineOneSubmodule 𝔛 ⊤) (i : 𝔛.ι)
    (z : {z : ℂ // z ∈ (complexFibreOpenLineFrameChart 𝔛 ⊤ i).target}) (v : ℂ) :
    fm.val i z v = star v * fm.val i z 1 := by
  simpa only [mul_one] using fm.property.2.1 i z v 1

/-- The coefficient transformation law of a top-open form. -/
theorem form_transition (fm : complexFibreOpenSmoothLineOneSubmodule 𝔛 ⊤) (i j : 𝔛.ι) {z : ℂ}
    (hz : z ∈ ((complexFibreOpenLineFrameChart 𝔛 ⊤ i).symm.trans
      (complexFibreOpenLineFrameChart 𝔛 ⊤ j)).source) :
    fm.val i ⟨z, hz.1⟩ 1 = complexFibreLineFrameCoefficient 𝔛 i j z *
      (star (deriv ((complexFibreLineFrameChart 𝔛 i).symm.trans
        (complexFibreLineFrameChart 𝔛 j)) z) *
        fm.val j ⟨((complexFibreOpenLineFrameChart 𝔛 ⊤ i).symm.trans
          (complexFibreOpenLineFrameChart 𝔛 ⊤ j)) z,
          (complexFibreOpenLineFrameChart 𝔛 ⊤ j).map_source hz.2⟩ 1) := by
  have hT := complexFibreFrameTransition_hasDerivAt 𝔛 i j (top_source hz)
  rw [fm.property.2.2 i j z hz]
  change complexFibreLineFrameCoefficient 𝔛 i j z *
    fm.val j _ ((fderiv ℝ ((complexFibreOpenLineFrameChart 𝔛 ⊤ i).symm.trans
      (complexFibreOpenLineFrameChart 𝔛 ⊤ j)) z) 1) = _
  have hfd : (fderiv ℝ (((complexFibreOpenLineFrameChart 𝔛 ⊤ i).symm.trans
      (complexFibreOpenLineFrameChart 𝔛 ⊤ j) : ℂ → ℂ)) z) 1 =
      deriv ((complexFibreLineFrameChart 𝔛 i).symm.trans (complexFibreLineFrameChart 𝔛 j)) z := by
    change (fderiv ℝ (((complexFibreLineFrameChart 𝔛 i).symm.trans
      (complexFibreLineFrameChart 𝔛 j) : ℂ → ℂ)) z) 1 = _
    rw [hT.complexToReal_fderiv.fderiv]
    simp
  rw [hfd, form_apply]

/-- The inverse-coefficient identity on an overlap. -/
theorem coeff_reverse {i j : 𝔛.ι} {z : ℂ}
    (hz : z ∈ ((complexFibreLineFrameChart 𝔛 i).symm.trans
      (complexFibreLineFrameChart 𝔛 j)).source) :
    complexFibreLineFrameCoefficient 𝔛 j i
        (((complexFibreLineFrameChart 𝔛 i).symm.trans (complexFibreLineFrameChart 𝔛 j)) z) *
      complexFibreLineFrameCoefficient 𝔛 i j z = 1 := by
  rw [mul_comm]
  exact complexFibreLineFrameCoefficient_mul_reverse_transport 𝔛 i j z hz

theorem spin_alg {a g d w : ℂ} {h : ℝ} (hr : a * g = 1) (hsq : g ^ 2 = d) :
    ((Complex.normSq a * h : ℝ) : ℂ) * star (g * (star d * w)) = g * ((h : ℂ) * star w) := by
  have hc : (starRingEnd ℂ) a * (starRingEnd ℂ) g = 1 := by rw [← map_mul, hr, map_one]
  rw [Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self, ← hsq]
  simp only [star_mul', Complex.star_def, map_pow, Complex.conj_conj]
  linear_combination ((h : ℂ) * (starRingEnd ℂ) w * g * ((starRingEnd ℂ) a * (starRingEnd ℂ) g)) * hr +
    ((h : ℂ) * (starRingEnd ℂ) w * g) * hc

variable (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H H₁ H₂ : ComplexFibreSmoothLineCoefficientMetric 𝔛)

/-- The smooth Hodge star of a form, `α ↦ H · conj α`, as a family of chart coefficients. -/
def hodgeSectionVal (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (fm : complexFibreOpenSmoothLineOneSubmodule 𝔛 ⊤) :
    ComplexFibreOpenLineTargetScalarFamily 𝔛 ⊤ :=
  fun i z => (H.weight i z.val : ℂ) * star (fm.val i z 1)

theorem hodgeSectionVal_mem (hS : IsSpinLine 𝔛) (fm : complexFibreOpenSmoothLineOneSubmodule 𝔛 ⊤) :
    hodgeSectionVal H fm ∈ complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤ := by
  refine ⟨?_, ?_⟩
  · intro i
    obtain ⟨F, hF, hFfm⟩ := fm.property.1 i
    refine ⟨fun z => (H.weight i z : ℂ) * star (F z 1), ?_, ?_⟩
    · have hH : ContDiffOn ℝ ∞ (fun z => (H.weight i z : ℂ))
          (complexFibreOpenLineFrameChart 𝔛 ⊤ i).target :=
        Complex.ofRealCLM.contDiff.comp_contDiffOn ((H.smooth i).mono (fun _ hz => hz.1))
      have hF1 : ContDiffOn ℝ ∞ (fun z => F z 1)
          (complexFibreOpenLineFrameChart 𝔛 ⊤ i).target := hF.clm_apply contDiffOn_const
      exact hH.mul (Complex.conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn hF1)
    · intro z
      change (H.weight i z.val : ℂ) * star (F z.val 1) = (H.weight i z.val : ℂ) * star (fm.val i z 1)
      rw [hFfm z]
  · intro i j z hz
    have hz' := top_source hz
    change (H.weight i z : ℂ) * star (fm.val i ⟨z, hz.1⟩ 1) =
      complexFibreLineFrameCoefficient 𝔛 i j z *
        ((H.weight j (((complexFibreOpenLineFrameChart 𝔛 ⊤ i).symm.trans
          (complexFibreOpenLineFrameChart 𝔛 ⊤ j)) z) : ℂ) * star (fm.val j _ 1))
    rw [form_transition fm i j hz, H.transition i j z hz']
    exact spin_alg (coeff_reverse hz') (hS i j z hz')

/-- The smooth Hodge star of a form, as an actual smooth section. -/
def hodgeSection (hS : IsSpinLine 𝔛) (fm : complexFibreOpenSmoothLineOneSubmodule 𝔛 ⊤) :
    complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤ :=
  ⟨hodgeSectionVal H fm, hodgeSectionVal_mem H hS fm⟩

theorem spin_alg2 {a g d s v : ℂ} {x y : ℝ} (hr : a * g = 1) (hsq : g ^ 2 = d) :
    ((Complex.normSq d * x * (Complex.normSq a * y) : ℝ) : ℂ) * star (g * s) * star v =
      g * (((x * y : ℝ) : ℂ) * star s * star (d * v)) := by
  have hc : (starRingEnd ℂ) a * (starRingEnd ℂ) g = 1 := by rw [← map_mul, hr, map_one]
  subst hsq
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.normSq_eq_conj_mul_self, star_mul',
    Complex.star_def, map_pow]
  linear_combination ((x : ℂ) * y * (starRingEnd ℂ) s * (starRingEnd ℂ) v * g *
      (starRingEnd ℂ) g ^ 2 * ((starRingEnd ℂ) a * (starRingEnd ℂ) g)) * hr +
    ((x : ℂ) * y * (starRingEnd ℂ) s * (starRingEnd ℂ) v * g * (starRingEnd ℂ) g ^ 2) * hc

/-- The inverse chart formula `s ↦ A H₂ conj s`, as a family of `(0,1)`-covectors. -/
def hodgeFormVal (s : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) :
    ComplexFibreOpenLineTargetFormFamily 𝔛 ⊤ :=
  fun i z => (((A.weight i z.val * H.weight i z.val : ℝ) : ℂ) * star (s.val i z)) •
    (Complex.conjCLE.toContinuousLinearMap : ℂ →L[ℝ] ℂ)

theorem hodgeFormVal_apply (s : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) (i : 𝔛.ι)
    (z : {z : ℂ // z ∈ (complexFibreOpenLineFrameChart 𝔛 ⊤ i).target}) (v : ℂ) :
    hodgeFormVal A H s i z v =
      ((A.weight i z.val * H.weight i z.val : ℝ) : ℂ) * star (s.val i z) * star v := rfl

theorem hodgeFormVal_mem (hS : IsSpinLine 𝔛) (s : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) :
    hodgeFormVal A H s ∈ complexFibreOpenSmoothLineOneSubmodule 𝔛 ⊤ := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    obtain ⟨F, hF, hFs⟩ := s.property.1 i
    refine ⟨fun z => (((A.weight i z * H.weight i z : ℝ) : ℂ) * star (F z)) •
      (Complex.conjCLE.toContinuousLinearMap : ℂ →L[ℝ] ℂ), ?_, ?_⟩
    · have hAH : ContDiffOn ℝ ∞ (fun z => ((A.weight i z * H.weight i z : ℝ) : ℂ))
          (complexFibreOpenLineFrameChart 𝔛 ⊤ i).target :=
        Complex.ofRealCLM.contDiff.comp_contDiffOn
          (((A.smooth i).mul (H.smooth i)).mono (fun _ hz => hz.1))
      exact (hAH.mul (Complex.conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn hF)).smul
        contDiffOn_const
    · intro z
      change (((A.weight i z.val * H.weight i z.val : ℝ) : ℂ) * star (F z.val)) • _ =
        (((A.weight i z.val * H.weight i z.val : ℝ) : ℂ) * star (s.val i z)) • _
      rw [hFs z]
  · intro i z a v
    rw [hodgeFormVal_apply, hodgeFormVal_apply, star_mul']
    ring
  · intro i j z hz
    have hz' := top_source hz
    have hT := complexFibreFrameTransition_hasDerivAt 𝔛 i j hz'
    ext1 v
    have hfd : (fderiv ℝ (((complexFibreOpenLineFrameChart 𝔛 ⊤ i).symm.trans
        (complexFibreOpenLineFrameChart 𝔛 ⊤ j) : ℂ → ℂ)) z) v =
        deriv ((complexFibreLineFrameChart 𝔛 i).symm.trans (complexFibreLineFrameChart 𝔛 j)) z
          * v := by
      change (fderiv ℝ (((complexFibreLineFrameChart 𝔛 i).symm.trans
        (complexFibreLineFrameChart 𝔛 j) : ℂ → ℂ)) z) v = _
      rw [hT.complexToReal_fderiv.fderiv]
      simp [mul_comm]
    change hodgeFormVal A H s i ⟨z, hz.1⟩ v = complexFibreLineFrameCoefficient 𝔛 i j z *
      hodgeFormVal A H s j _ ((fderiv ℝ (((complexFibreOpenLineFrameChart 𝔛 ⊤ i).symm.trans
        (complexFibreOpenLineFrameChart 𝔛 ⊤ j) : ℂ → ℂ)) z) v)
    rw [hfd, hodgeFormVal_apply, hodgeFormVal_apply, s.property.2 i j z hz,
      A.transition i j z hz', H.transition i j z hz']
    exact spin_alg2 (coeff_reverse hz') (hS i j z hz')

/-- The inverse Hodge star of a section, as an actual smooth form. -/
def hodgeForm (hS : IsSpinLine 𝔛) (s : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) :
    complexFibreOpenSmoothLineOneSubmodule 𝔛 ⊤ :=
  ⟨hodgeFormVal A H s, hodgeFormVal_mem A H hS s⟩


theorem hodgeSection_coeff (hS : IsSpinLine 𝔛) (fm : complexFibreOpenSmoothLineOneSubmodule 𝔛 ⊤)
    (i : 𝔛.ι) (z : ℂ) :
    complexFibreOriginalLineCoefficient 𝔛 (hodgeSection H hS fm) i z =
      (H.weight i z : ℂ) * star (complexFibreOriginalFormCoefficient 𝔛 fm i z) := by
  classical
  by_cases hz : z ∈ (complexFibreLineFrameChart 𝔛 i).target
  · simp only [complexFibreOriginalLineCoefficient, complexFibreOriginalFormCoefficient,
      dif_pos hz]
    rfl
  · simp [complexFibreOriginalLineCoefficient, complexFibreOriginalFormCoefficient, dif_neg hz]

theorem hodgeForm_coeff (hS : IsSpinLine 𝔛) (s : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤)
    (i : 𝔛.ι) (z : ℂ) :
    complexFibreOriginalFormCoefficient 𝔛 (hodgeForm A H hS s) i z =
      ((A.weight i z * H.weight i z : ℝ) : ℂ) *
        star (complexFibreOriginalLineCoefficient 𝔛 s i z) := by
  classical
  by_cases hz : z ∈ (complexFibreLineFrameChart 𝔛 i).target
  · simp only [complexFibreOriginalLineCoefficient, complexFibreOriginalFormCoefficient,
      dif_pos hz]
    change hodgeFormVal A H s i _ 1 = _
    rw [hodgeFormVal_apply, star_one, mul_one]
  · simp [complexFibreOriginalLineCoefficient, complexFibreOriginalFormCoefficient, dif_neg hz]

theorem hodgeSection_add (hS : IsSpinLine 𝔛) (a b : complexFibreOpenSmoothLineOneSubmodule 𝔛 ⊤) :
    hodgeSection H hS (a + b) = hodgeSection H hS a + hodgeSection H hS b := by
  apply Subtype.ext
  funext i z
  change (H.weight i z.val : ℂ) * star (a.val i z 1 + b.val i z 1) =
    (H.weight i z.val : ℂ) * star (a.val i z 1) + (H.weight i z.val : ℂ) * star (b.val i z 1)
  rw [star_add, mul_add]

theorem hodgeSection_smul (hS : IsSpinLine 𝔛) (c : ℂ)
    (a : complexFibreOpenSmoothLineOneSubmodule 𝔛 ⊤) :
    hodgeSection H hS (c • a) = conj c • hodgeSection H hS a := by
  apply Subtype.ext
  funext i z
  change (H.weight i z.val : ℂ) * star (c * a.val i z 1) =
    conj c * ((H.weight i z.val : ℂ) * star (a.val i z 1))
  rw [star_mul', Complex.star_def]
  ring

theorem hodgeForm_add (hS : IsSpinLine 𝔛) (a b : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) :
    hodgeForm A H hS (a + b) = hodgeForm A H hS a + hodgeForm A H hS b := by
  apply Subtype.ext
  funext i z
  ext1 v
  change hodgeFormVal A H (a + b) i z v = hodgeFormVal A H a i z v + hodgeFormVal A H b i z v
  rw [hodgeFormVal_apply, hodgeFormVal_apply, hodgeFormVal_apply]
  change _ * star (a.val i z + b.val i z) * _ = _
  rw [star_add]
  ring

theorem hodgeForm_smul (hS : IsSpinLine 𝔛) (c : ℂ)
    (a : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) :
    hodgeForm A H hS (c • a) = conj c • hodgeForm A H hS a := by
  apply Subtype.ext
  funext i z
  ext1 v
  change hodgeFormVal A H (c • a) i z v = conj c * hodgeFormVal A H a i z v
  rw [hodgeFormVal_apply, hodgeFormVal_apply]
  change _ * star (c * a.val i z) * _ = _
  rw [star_mul', Complex.star_def]
  ring

section Dual

variable (hdual : ∀ i z, z ∈ (complexFibreLineFrameChart 𝔛 i).target →
  H₂.weight i z * (A.weight i z * H₁.weight i z) = 1)
include hdual

theorem hodgeForm_hodgeSection (hS : IsSpinLine 𝔛)
    (fm : complexFibreOpenSmoothLineOneSubmodule 𝔛 ⊤) :
    hodgeForm A H₂ hS (hodgeSection H₁ hS fm) = fm := by
  apply Subtype.ext
  funext i z
  ext1 v
  change hodgeFormVal A H₂ (hodgeSection H₁ hS fm) i z v = fm.val i z v
  rw [hodgeFormVal_apply, form_apply fm i z v]
  change _ * star ((H₁.weight i z.val : ℂ) * star (fm.val i z 1)) * _ = _
  have h := hdual i z.val z.property.1
  have h' : ((A.weight i z.val * H₂.weight i z.val : ℝ) : ℂ) * (H₁.weight i z.val : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_one]
    congr 1
    linarith [h]
  rw [star_mul', star_star, Complex.star_def, Complex.conj_ofReal]
  linear_combination ((starRingEnd ℂ) v * fm.val i z 1) * h'

theorem hodgeSection_hodgeForm (hS : IsSpinLine 𝔛)
    (s : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) :
    hodgeSection H₁ hS (hodgeForm A H₂ hS s) = s := by
  apply Subtype.ext
  funext i z
  change (H₁.weight i z.val : ℂ) * star (hodgeFormVal A H₂ s i z 1) = s.val i z
  rw [hodgeFormVal_apply]
  have h := hdual i z.val z.property.1
  have h' : ((A.weight i z.val * H₂.weight i z.val : ℝ) : ℂ) * (H₁.weight i z.val : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_one]
    congr 1
    linarith [h]
  rw [star_one, mul_one, star_mul', star_star, Complex.star_def, Complex.conj_ofReal]
  linear_combination (s.val i z) * h'

/-- The pointwise identity behind the isometry, on and off the chart target. -/
theorem dual_weight_eq (i : 𝔛.ι) (z : ℂ) (a b : ℂ)
    (ha : z ∉ (complexFibreLineFrameChart 𝔛 i).target → a = 0) :
    ((A.weight i z * H₂.weight i z : ℝ) : ℂ) * star ((H₁.weight i z : ℂ) * star a) *
        ((H₁.weight i z : ℂ) * star b) =
      (H₁.weight i z : ℂ) * star b * a := by
  by_cases hz : z ∈ (complexFibreLineFrameChart 𝔛 i).target
  · have h := hdual i z hz
    have h' : ((A.weight i z * H₂.weight i z : ℝ) : ℂ) * (H₁.weight i z : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_one]
      congr 1
      linarith [h]
    rw [star_mul', star_star, Complex.star_def, Complex.conj_ofReal]
    linear_combination ((H₁.weight i z : ℂ) * (starRingEnd ℂ) b * a) * h'
  · rw [ha hz]
    simp

theorem linePairing_hodgeSection (P : ComplexFibreFiniteFramePartition 𝔛) (hS : IsSpinLine 𝔛)
    (a b : complexFibreOpenSmoothLineOneSubmodule 𝔛 ⊤) :
    complexFibreIntegratedLinePairing 𝔛 P A H₂ (hodgeSection H₁ hS a) (hodgeSection H₁ hS b) =
      complexFibreIntegratedFormPairing 𝔛 P H₁ b a := by
  classical
  unfold complexFibreIntegratedLinePairing complexFibreIntegratedFormPairing
  apply Finset.sum_congr rfl
  intro k _
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun z => ?_
  simp only [complexFibreSupportedLinePairingDensity, complexFibreSupportedFormPairingDensity,
    hodgeSection_coeff, Complex.real_smul]
  congr 1
  have e := dual_weight_eq A H₁ H₂ hdual k.val z (complexFibreOriginalFormCoefficient 𝔛 a k.val z)
    (complexFibreOriginalFormCoefficient 𝔛 b k.val z) (fun hz => by
      simp [complexFibreOriginalFormCoefficient, dif_neg hz])
  simp only [Complex.star_def] at e ⊢
  rw [← e]

theorem formPairing_hodgeForm (P : ComplexFibreFiniteFramePartition 𝔛) (hS : IsSpinLine 𝔛)
    (s t : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) :
    complexFibreIntegratedFormPairing 𝔛 P H₁ (hodgeForm A H₂ hS s) (hodgeForm A H₂ hS t) =
      complexFibreIntegratedLinePairing 𝔛 P A H₂ t s := by
  have hs : s = hodgeSection H₁ hS (hodgeForm A H₂ hS s) :=
    (hodgeSection_hodgeForm A H₁ H₂ hdual hS s).symm
  have ht : t = hodgeSection H₁ hS (hodgeForm A H₂ hS t) :=
    (hodgeSection_hodgeForm A H₁ H₂ hdual hS t).symm
  conv_rhs => rw [hs, ht]
  rw [linePairing_hodgeSection A H₁ H₂ hdual P hS]


variable (P : ComplexFibreFiniteFramePartition 𝔛)

/-- The smooth Hodge star between the actual pre-Hilbert spaces. -/
def hodgeSectionIsom (hS : IsSpinLine 𝔛) :
    ConjIsom (ComplexFibreFormEnergySection 𝔛 P H₁) (ComplexFibreLineEnergySection 𝔛 P A H₂) where
  toFun x := (complexFibreLineEnergySectionEquiv 𝔛 P A H₂).symm
    (hodgeSection H₁ hS ((complexFibreFormEnergySectionOfSmooth 𝔛 P H₁).symm x))
  map_add a b := by
    rw [map_add, hodgeSection_add, map_add]
  map_smul c a := by
    rw [LinearEquiv.map_smul, hodgeSection_smul, LinearEquiv.map_smul]
  inner_map a b := by
    rw [complexFibreLineEnergySection_inner, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply, linePairing_hodgeSection A H₁ H₂ hdual P hS,
      complexFibreIntegratedFormPairing_eq_lineOne]
    rfl

/-- The smooth inverse Hodge star between the actual pre-Hilbert spaces. -/
def hodgeFormIsom (hS : IsSpinLine 𝔛) :
    ConjIsom (ComplexFibreLineEnergySection 𝔛 P A H₂) (ComplexFibreFormEnergySection 𝔛 P H₁) where
  toFun x := complexFibreFormEnergySectionOfSmooth 𝔛 P H₁
    (hodgeForm A H₂ hS (complexFibreLineEnergySectionEquiv 𝔛 P A H₂ x))
  map_add a b := by
    rw [map_add, hodgeForm_add, map_add]
  map_smul c a := by
    rw [LinearEquiv.map_smul, hodgeForm_smul, LinearEquiv.map_smul]
  inner_map a b := by
    have h := formPairing_hodgeForm A H₁ H₂ hdual P hS
      (complexFibreLineEnergySectionEquiv 𝔛 P A H₂ a)
      (complexFibreLineEnergySectionEquiv 𝔛 P A H₂ b)
    rw [complexFibreIntegratedFormPairing_eq_lineOne] at h
    rw [complexFibreLineEnergySection_inner, ← h]
    rfl

/-- **The Hodge star** `L²(0,1)-forms (H₁) ≃ L²-sections (A, H₂)`, `α ↦ H₁ conj α`, on the
actual Hilbert completions of a spin line atlas, for `H₂ A H₁ = 1`. -/
def hodgeStar (hS : IsSpinLine 𝔛) :
    ComplexFibreFormL2 𝔛 P H₁ ≃ₗ⋆[ℂ] ComplexFibreLineL2 𝔛 P A H₂ :=
  conjEquivOfInverse (hodgeSectionIsom A H₁ H₂ hdual P hS) (hodgeFormIsom A H₁ H₂ hdual P hS)
    (fun x => by
      change complexFibreFormEnergySectionOfSmooth 𝔛 P H₁
        (hodgeForm A H₂ hS (complexFibreLineEnergySectionEquiv 𝔛 P A H₂
          ((complexFibreLineEnergySectionEquiv 𝔛 P A H₂).symm
            (hodgeSection H₁ hS ((complexFibreFormEnergySectionOfSmooth 𝔛 P H₁).symm x))))) = x
      rw [LinearEquiv.apply_symm_apply, hodgeForm_hodgeSection A H₁ H₂ hdual,
        LinearEquiv.apply_symm_apply])
    (fun y => by
      change (complexFibreLineEnergySectionEquiv 𝔛 P A H₂).symm
        (hodgeSection H₁ hS ((complexFibreFormEnergySectionOfSmooth 𝔛 P H₁).symm
          (complexFibreFormEnergySectionOfSmooth 𝔛 P H₁
            (hodgeForm A H₂ hS (complexFibreLineEnergySectionEquiv 𝔛 P A H₂ y))))) = y
      rw [LinearEquiv.symm_apply_apply, hodgeSection_hodgeForm A H₁ H₂ hdual,
        LinearEquiv.symm_apply_apply])

theorem hodgeStar_inner (hS : IsSpinLine 𝔛) (a b : ComplexFibreFormL2 𝔛 P H₁) :
    ⟪hodgeStar A H₁ H₂ hdual P hS a, hodgeStar A H₁ H₂ hdual P hS b⟫_ℂ = ⟪b, a⟫_ℂ :=
  conjEquivOfInverse_inner _ _ _ _ a b

theorem hodgeStar_smooth (hS : IsSpinLine 𝔛) (fm : complexFibreOpenSmoothLineOneSubmodule 𝔛 ⊤) :
    hodgeStar A H₁ H₂ hdual P hS (complexFibreSmoothFormToL2 𝔛 P H₁ fm) =
      complexFibreLineL2Embedding 𝔛 P A H₂
        ((complexFibreLineEnergySectionEquiv 𝔛 P A H₂).symm (hodgeSection H₁ hS fm)) := by
  change hodgeStar A H₁ H₂ hdual P hS
    ((complexFibreFormEnergySectionOfSmooth 𝔛 P H₁ fm : ComplexFibreFormEnergySection 𝔛 P H₁) :
      ComplexFibreFormL2 𝔛 P H₁) = _
  rw [hodgeStar, conjEquivOfInverse_coe]
  change ((complexFibreLineEnergySectionEquiv 𝔛 P A H₂).symm
    (hodgeSection H₁ hS ((complexFibreFormEnergySectionOfSmooth 𝔛 P H₁).symm
      (complexFibreFormEnergySectionOfSmooth 𝔛 P H₁ fm))) : ComplexFibreLineL2 𝔛 P A H₂) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

theorem hodgeStar_symm_smooth (hS : IsSpinLine 𝔛)
    (s : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) :
    (hodgeStar A H₁ H₂ hdual P hS).symm
        (complexFibreLineL2Embedding 𝔛 P A H₂ ((complexFibreLineEnergySectionEquiv 𝔛 P A H₂).symm s)) =
      complexFibreSmoothFormToL2 𝔛 P H₁ (hodgeForm A H₂ hS s) := by
  change (hodgeStar A H₁ H₂ hdual P hS).symm
    (((complexFibreLineEnergySectionEquiv 𝔛 P A H₂).symm s : ComplexFibreLineEnergySection 𝔛 P A H₂) :
      ComplexFibreLineL2 𝔛 P A H₂) = _
  rw [hodgeStar, conjEquivOfInverse_symm_coe]
  change ((complexFibreFormEnergySectionOfSmooth 𝔛 P H₁
    (hodgeForm A H₂ hS (complexFibreLineEnergySectionEquiv 𝔛 P A H₂
      ((complexFibreLineEnergySectionEquiv 𝔛 P A H₂).symm s))) :
        ComplexFibreFormEnergySection 𝔛 P H₁) : ComplexFibreFormL2 𝔛 P H₁) = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

end Dual

end ArithCoh.Archimedean.AtlasPort.HodgeStar
