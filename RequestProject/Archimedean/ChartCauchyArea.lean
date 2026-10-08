module

public import RequestProject.Archimedean.ChartCauchyAnnulus
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-! # Ordinary complex area and shrinking-square integrals -/

@[expose] public noncomputable section

open Complex MeasureTheory Set Filter
open scoped Topology

namespace ArithCoh.Archimedean

/-- The actual integrand in real product coordinates. -/
def complexToProduct (f : ℂ → ℂ) (p : ℝ × ℝ) : ℂ := f (p.1 + p.2 * I)

/-- The coordinate change preserves ordinary Lebesgue integrability. -/
theorem integrable_complexToProduct {f : ℂ → ℂ} (hf : Integrable f volume) :
    Integrable (complexToProduct f) (volume.prod volume) := by
  convert volume_preserving_equiv_real_prod.symm.integrable_comp_of_integrable hf using 1
  ext p
  simp only [complexToProduct, Function.comp_apply,
    measurableEquivRealProd_symm_apply, mk_eq_add_mul_I]

/-- No normalization factor occurs in the real-coordinate area change. -/
theorem integral_complexToProduct (f : ℂ → ℂ) :
    ∫ p : ℝ × ℝ, complexToProduct f p ∂(volume.prod volume) = ∫ z : ℂ, f z := by
  convert volume_preserving_equiv_real_prod.symm.integral_comp
    measurableEquivRealProd.symm.measurableEmbedding f using 1
  congr 1
  ext p
  simp only [complexToProduct, measurableEquivRealProd_symm_apply, mk_eq_add_mul_I]

/-- The area of the half-open square tends to zero with its radius. -/
theorem tendsto_volume_product_square :
    Tendsto (fun r : ℝ => (volume.prod volume) (Ioc (-r) r ×ˢ Ioc (-r) r))
      (𝓝 (0 : ℝ)) (𝓝 0) := by
  simp only [Measure.prod_prod, Real.volume_Ioc]
  have h : Tendsto (fun r : ℝ => ENNReal.ofReal (r - -r)) (𝓝 0) (𝓝 0) := by
    simpa using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_id.sub tendsto_id.neg : Tendsto (fun r : ℝ => r - -r) (𝓝 0) (𝓝 (0 - -0)))
  simpa using ENNReal.Tendsto.mul h (Or.inr (by simp)) h (Or.inr (by simp))

/-- Absolute continuity of the Lebesgue integral controls the omitted inner square. -/
theorem tendsto_rectAreaIntegral_square_zero {g : ℝ × ℝ → ℂ}
    (hg : Integrable g (volume.prod volume)) :
    Tendsto (fun r => rectAreaIntegral (-r) r (-r) r g)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have ht := hg.tendsto_setIntegral_nhds_zero (l := 𝓝[>] (0 : ℝ))
    (tendsto_volume_product_square.mono_left nhdsWithin_le_nhds)
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr' : 0 < r := hr
  exact (rectAreaIntegral_eq_setIntegral (by linarith) (by linarith)
    hg.integrableOn).symm

/-- A containing square captures the full product integral. -/
theorem rectAreaIntegral_square_eq_integral {g : ℝ × ℝ → ℂ} {R : ℝ}
    (hR : 0 ≤ R) (hg : Integrable g (volume.prod volume))
    (hs : ∀ p, p ∉ Ioc (-R) R ×ˢ Ioc (-R) R → g p = 0) :
    rectAreaIntegral (-R) R (-R) R g = ∫ p, g p ∂(volume.prod volume) := by
  rw [rectAreaIntegral_eq_setIntegral (by linarith) (by linarith) hg.integrableOn]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero hs

end ArithCoh.Archimedean
