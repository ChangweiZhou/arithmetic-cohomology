module

public import RequestProject.Archimedean.ChartFrozenHeatGaussianDerivatives
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! New actual Gaussian producer, 2026-10-10; requires fresh Lean validation.
A genuine compact source/target scalar pairing can be differentiated at
positive times. The common derivative dominator is constructed by compactness
on a positive time strip; no differentiation-under-integral premise is used. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology

namespace ArithCoh.Archimedean

def chartFrozenCompactScalarIntegral (A : ℂ → ℝ) (w g : ℂ → ℂ) (t : ℝ) : ℂ :=
  ∫ p : ℂ × ℂ, (w p.1 * g p.2) * (chartFrozenHeatGaussian (A p.2) t (p.1-p.2) : ℂ)

private theorem compactScalarFactors_zero (w g : ℂ → ℂ) (p : ℂ × ℂ)
    (hp : p ∉ (tsupport w) ×ˢ (tsupport g)) : w p.1 * g p.2 = 0 := by
  by_cases hw : p.1 ∈ tsupport w
  · have hg : p.2 ∉ tsupport g := fun hg => hp ⟨hw,hg⟩
    have hz : g p.2 = 0 := image_eq_zero_of_notMem_tsupport hg
    rw [hz, mul_zero]
  · have hz : w p.1 = 0 := image_eq_zero_of_notMem_tsupport hw
    rw [hz, zero_mul]

/-- The literal time derivative of the compact scalar frozen Gaussian integral. -/
theorem chartFrozenCompactScalarIntegral_hasDerivAt
    {A : ℂ → ℝ} {w g : ℂ → ℂ}
    (hA : Continuous A) (hw : Continuous w) (hg : Continuous g)
    (hwc : HasCompactSupport w) (hgc : HasCompactSupport g)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (chartFrozenCompactScalarIntegral A w g)
      (∫ p : ℂ × ℂ, (w p.1 * g p.2) *
        ((chartFrozenHeatGaussian (A p.2) t (p.1-p.2) *
          (-1/t + A p.2 * ‖p.1-p.2‖^2/t^2) : ℝ) : ℂ)) t := by
  let S : Set (ℂ × ℂ) := (tsupport w) ×ˢ (tsupport g)
  have hS : IsCompact S := hwc.isCompact.prod hgc.isCompact
  let F : ℝ → ℂ × ℂ → ℂ := fun τ p =>
    (w p.1 * g p.2) * (chartFrozenHeatGaussian (A p.2) τ (p.1-p.2) : ℂ)
  let F' : ℝ → ℂ × ℂ → ℂ := fun τ p =>
    (w p.1 * g p.2) * ((chartFrozenHeatGaussian (A p.2) τ (p.1-p.2) *
      (-1/τ + A p.2 * ‖p.1-p.2‖^2/τ^2) : ℝ) : ℂ)
  have hFc (τ : ℝ) : Continuous (F τ) := by
    dsimp only [F, chartFrozenHeatGaussian]
    fun_prop
  have hF'c (τ : ℝ) : Continuous (F' τ) := by
    dsimp only [F', chartFrozenHeatGaussian]
    fun_prop
  have hstrip : ContinuousOn (fun p : ℝ × (ℂ × ℂ) => F' p.1 p.2)
      ((Icc (t/2) (2*t)) ×ˢ S) := by
    apply continuousOn_of_forall_continuousAt
    intro p hp
    have hpt : 0 < p.1 := lt_of_lt_of_le (by positivity : 0 < t/2) hp.1.1
    have hn : p.1 ≠ 0 := hpt.ne'
    have hn2 : p.1^2 ≠ 0 := pow_ne_zero _ hn
    have hnπ : Real.pi * p.1 ≠ 0 := mul_ne_zero Real.pi_ne_zero hn
    dsimp only [F', chartFrozenHeatGaussian]
    fun_prop (disch := assumption)
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod hS).exists_bound_of_continuousOn hstrip
  have hpos : Ioo (t/2) (2*t) ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
  have hderiv (p : ℂ × ℂ) (τ : ℝ) (hτ : τ ∈ Ioo (t/2) (2*t)) :
      HasDerivAt (fun u => F u p) (F' τ p) τ := by
    have hτpos : 0 < τ := lt_of_lt_of_le (by positivity : 0 < t/2) hτ.1.le
    have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt τ
      (chartFrozenHeatGaussian_hasDerivAt_time (A p.2) hτpos.ne' (p.1-p.2))
    simpa only [F, F', Complex.ofRealCLM_apply] using h.const_mul (w p.1 * g p.2)
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict S) (F := F) (F' := F') (bound := fun _ => M) hpos
    (Filter.Eventually.of_forall fun τ => (hFc τ).aestronglyMeasurable)
    ((hFc t).continuousOn.integrableOn_compact hS)
    (hF'c t).aestronglyMeasurable
    (ae_restrict_of_forall_mem hS.measurableSet fun p hp τ hτ =>
      hM (τ,p) ⟨⟨hτ.1.le,hτ.2.le⟩,hp⟩)
    (integrableOn_const hS.measure_lt_top.ne)
    (Filter.Eventually.of_forall hderiv)).2
  have he (τ : ℝ) : (∫ p in S, F τ p) = ∫ p, F τ p := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro p hp
    change (w p.1 * g p.2) * _ = 0
    rw [compactScalarFactors_zero w g p hp, zero_mul]
  have he' : (∫ p in S, F' t p) = ∫ p, F' t p := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro p hp
    change (w p.1 * g p.2) * _ = 0
    rw [compactScalarFactors_zero w g p hp, zero_mul]
  simp_rw [he, he'] at hmain
  exact hmain

end ArithCoh.Archimedean
