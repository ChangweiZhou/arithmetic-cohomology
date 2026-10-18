module

public import RequestProject.Archimedean.WentworthCollarDifferential
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

set_option autoImplicit false

/-! Passing actual smooth directional identities to a common restricted L2
limit. The original closed-graph approximation and the proved coordinate maps
must supply this lemma's sequence; the lemma alone is not boundary regularity. -/
@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace ArithCoh.Archimedean.WentworthCollar

private theorem real_L2_pairing {s : Set Plane} (u v : Lp ℝ 2 (volume.restrict s))
    (f g : Plane → ℝ) (hu : u =ᵐ[volume.restrict s] f)
    (hv : v =ᵐ[volume.restrict s] g) :
    inner ℝ u v = ∫ p in s, f p * g p := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu, hv] with p hup hvp
  simp [hup, hvp, RCLike.inner_apply, mul_comm]

/-- One actual smooth function and one compact test satisfy the literal
restricted weak identity whenever the test is supported in the region. -/
theorem smooth_plane_test_restricted_integration_by_parts
    (s : Set Plane) (f φ : Plane → ℝ) (v : Plane)
    (hf : ContDiff ℝ ∞ f) (hφ : ContDiff ℝ ∞ φ) (hC : HasCompactSupport φ)
    (hS : tsupport φ ⊆ s) :
    (∫ p in s, fderiv ℝ f p v * φ p) =
      -(∫ p in s, f p * fderiv ℝ φ p v) := by
  letI : (volume : Measure Plane).IsAddHaarMeasure := by
    change ((volume : Measure ℝ).prod (volume : Measure ℝ)).IsAddHaarMeasure
    infer_instance
  have hD : Integrable (fun p => fderiv ℝ f p v * φ p) volume :=
    (((contDiff_infty_iff_fderiv.mp hf).2.continuous.clm_apply continuous_const).mul
      hφ.continuous).integrable_of_hasCompactSupport hC.mul_left
  have hT : Integrable (fun p => f p * fderiv ℝ φ p v) volume :=
    (hf.continuous.mul
      ((contDiff_infty_iff_fderiv.mp hφ).2.continuous.clm_apply continuous_const)).integrable_of_hasCompactSupport
        (hC.fderiv_apply ℝ v).mul_left
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := (volume : Measure Plane)) (f := f) (g := φ) (v := v) hD hT
    ((hf.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hC.mul_left)
    (hf.differentiable (by simp)) (hφ.differentiable (by simp))
  have hleft : (∫ p in s, fderiv ℝ f p v * φ p) = ∫ p, fderiv ℝ f p v * φ p := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro p hp
    have hnot : p ∉ tsupport φ := fun ht => hp (hS ht)
    simp [image_eq_zero_of_notMem_tsupport hnot]
  have hright : (∫ p in s, f p * fderiv ℝ φ p v) = ∫ p, f p * fderiv ℝ φ p v := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro p hp
    have hnot : p ∉ tsupport φ := fun ht => hp (hS ht)
    rw [fderiv_of_notMem_tsupport ℝ hnot]
    simp
  rw [hleft, hright]
  linarith

/-- A common smooth sequence converging with its actual derivative gives the
literal weak derivative identity. No weak identity is assumed for the limit. -/
theorem plane_weak_directional_of_smooth_L2_limit
    (s : Set Plane) (v : Plane) (f : ℕ → Plane → ℝ)
    (hf : ∀ n, ContDiff ℝ ∞ (f n))
    (U G : ℕ → Lp ℝ 2 (volume.restrict s)) (u g : Lp ℝ 2 (volume.restrict s))
    (hU : ∀ n, U n =ᵐ[volume.restrict s] f n)
    (hG : ∀ n, G n =ᵐ[volume.restrict s] fun p => fderiv ℝ (f n) p v)
    (hu : Tendsto U atTop (𝓝 u)) (hg : Tendsto G atTop (𝓝 g))
    (φ : Plane → ℝ) (hφ : ContDiff ℝ ∞ φ) (hC : HasCompactSupport φ)
    (hS : tsupport φ ⊆ s) :
    (∫ p in s, g p * φ p) = -(∫ p in s, u p * fderiv ℝ φ p v) := by
  have hm : MemLp φ 2 (volume.restrict s) :=
    (hφ.continuous.memLp_of_hasCompactSupport hC).restrict s
  have hdm : MemLp (fun p => fderiv ℝ φ p v) 2 (volume.restrict s) :=
    (((contDiff_infty_iff_fderiv.mp hφ).2.continuous.clm_apply continuous_const).memLp_of_hasCompactSupport
      (hC.fderiv_apply ℝ v)).restrict s
  let t := hm.toLp φ
  let dt := hdm.toLp (fun p => fderiv ℝ φ p v)
  have hweak (n : ℕ) : inner ℝ (G n) t = -inner ℝ (U n) dt := by
    rw [real_L2_pairing (G n) t _ φ (hG n) hm.coeFn_toLp,
      real_L2_pairing (U n) dt (f n) _ (hU n) hdm.coeFn_toLp]
    exact smooth_plane_test_restricted_integration_by_parts s (f n) φ v (hf n) hφ hC hS
  have hl := hg.inner (𝕜 := ℝ) (tendsto_const_nhds (x := t))
  have hr := (hu.inner (𝕜 := ℝ) (tendsto_const_nhds (x := dt))).neg
  have he : inner ℝ g t = -inner ℝ u dt :=
    tendsto_nhds_unique hl (hr.congr (fun n => (hweak n).symm))
  simpa only [real_L2_pairing g t _ φ Filter.EventuallyEq.rfl hm.coeFn_toLp,
    real_L2_pairing u dt _ _ Filter.EventuallyEq.rfl hdm.coeFn_toLp] using he

end ArithCoh.Archimedean.WentworthCollar
end
