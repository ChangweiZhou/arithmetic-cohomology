module

public import RequestProject.Jorgenson.Degeneration.ComplexDiskPeriods

/-! # Anchored disk primitives and quantitative radial integral bounds

Primitives are obtained from the proved disk primitive theorem and anchored at
zero. Their actual radial integral formula gives uniform bounds and will control
the regular terms in the neck-crossing period.
-/

@[expose] public noncomputable section

open Set Topology Complex

namespace ArithCoh.Jorgenson.Degeneration.Plumbing

def diskPrimitive (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (z : ℂ) : ℂ :=
  Classical.choose hf.isExactOn_ball z - Classical.choose hf.isExactOn_ball 0

@[simp] theorem diskPrimitive_zero (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) :
    diskPrimitive f hf 0 = 0 := sub_self _

theorem diskPrimitive_hasDerivAt (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    {z : ℂ} (hz : z ∈ Metric.ball 0 1) : HasDerivAt (diskPrimitive f hf) (f z) z := by
  simpa only [sub_zero] using (Classical.choose_spec hf.isExactOn_ball z hz).sub_const
    (Classical.choose hf.isExactOn_ball 0)

theorem diskPrimitive_integral (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (γ : ℝ → ℂ) (hγ : ContDiff ℝ 1 γ)
    (hmem : MapsTo γ (uIcc (0 : ℝ) 1) (Metric.ball 0 1)) :
    (∫ t in (0 : ℝ)..1, f (γ t) * deriv γ t) =
      diskPrimitive f hf (γ 1) - diskPrimitive f hf (γ 0) := by
  have hc : ContinuousOn (fun t => f (γ t) * deriv γ t) (uIcc (0 : ℝ) 1) :=
    (hf.continuousOn.comp hγ.continuous.continuousOn hmem).mul hγ.continuous_deriv_one.continuousOn
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (diskPrimitive f hf ∘ γ) (f (γ t) * deriv γ t) t := by
    intro t ht
    simpa only [smul_eq_mul, mul_comm] using
      (diskPrimitive_hasDerivAt f hf (hmem ht)).scomp t
        ((hγ.differentiable (by norm_num)) t).hasDerivAt
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable

theorem radial_norm_le {z : ℂ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖(t : ℂ) * z‖ ≤ ‖z‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
  exact mul_le_of_le_one_left (norm_nonneg z) ht.2

theorem radial_mem_unit {z : ℂ} (hz : ‖z‖ < 1) {t : ℝ} (ht : t ∈ uIcc (0 : ℝ) 1) :
    (t : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := by
  rw [Metric.mem_ball, dist_zero_right]
  exact (radial_norm_le (by simpa only [uIcc_of_le zero_le_one] using ht)).trans_lt hz

theorem diskPrimitive_radial (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    {z : ℂ} (hz : ‖z‖ < 1) :
    diskPrimitive f hf z = ∫ t in (0 : ℝ)..1, f ((t : ℂ) * z) * z := by
  let γ : ℝ → ℂ := fun t => (t : ℂ) * z
  have hc : ContDiff ℝ 1 (fun t : ℝ => (t : ℂ)) := Complex.ofRealCLM.contDiff
  have hd (t : ℝ) : deriv γ t = z := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using
      ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const z).deriv
  have h := diskPrimitive_integral f hf γ (hc.mul contDiff_const) (fun _ ht => radial_mem_unit hz ht)
  simp_rw [hd] at h
  simpa only [γ, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul,
    diskPrimitive_zero, sub_zero] using h.symm

theorem diskPrimitive_norm (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    {r M : ℝ} (hr : r < 1) (hbound : ∀ w : ℂ, ‖w‖ ≤ r → ‖f w‖ ≤ M)
    {z : ℂ} (hz : ‖z‖ ≤ r) : ‖diskPrimitive f hf z‖ ≤ M * ‖z‖ := by
  rw [diskPrimitive_radial f hf (hz.trans_lt hr)]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := 1) (C := M * ‖z‖) (f := fun t : ℝ => f ((t : ℂ) * z) * z) (by
      intro t ht
      have ht' : t ∈ Ioc (0 : ℝ) 1 := by simpa only [uIoc_of_le zero_le_one] using ht
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hbound _ ((radial_norm_le ⟨ht'.1.le, ht'.2⟩).trans hz))
        (norm_nonneg z))
  simpa using h

theorem diskPrimitive_sub (f g : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) {z : ℂ} (hz : ‖z‖ < 1) :
    diskPrimitive (fun w => f w - g w) (hf.sub hg) z =
      diskPrimitive f hf z - diskPrimitive g hg z := by
  have hc : Continuous (fun t : ℝ => (t : ℂ) * z) :=
    Complex.ofRealCLM.continuous.mul continuous_const
  have hi₁ : IntervalIntegrable (fun t : ℝ => f ((t : ℂ) * z) * z) MeasureTheory.volume 0 1 :=
    ((hf.continuousOn.comp hc.continuousOn (fun _ ht => radial_mem_unit hz ht)).mul
      continuousOn_const).intervalIntegrable
  have hi₂ : IntervalIntegrable (fun t : ℝ => g ((t : ℂ) * z) * z) MeasureTheory.volume 0 1 :=
    ((hg.continuousOn.comp hc.continuousOn (fun _ ht => radial_mem_unit hz ht)).mul
      continuousOn_const).intervalIntegrable
  rw [diskPrimitive_radial (fun w => f w - g w) (hf.sub hg) hz, diskPrimitive_radial f hf hz,
    diskPrimitive_radial g hg hz]
  simp_rw [sub_mul]
  exact intervalIntegral.integral_sub hi₁ hi₂

theorem diskPrimitive_difference_bound (f g : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    {r M : ℝ} (hr : r < 1) (hbound : ∀ w : ℂ, ‖w‖ ≤ r → ‖f w - g w‖ ≤ M)
    {z : ℂ} (hz : ‖z‖ ≤ r) :
    ‖diskPrimitive f hf z - diskPrimitive g hg z‖ ≤ M * ‖z‖ := by
  rw [← diskPrimitive_sub f g hf hg (hz.trans_lt hr)]
  exact diskPrimitive_norm _ (hf.sub hg) hr hbound hz

end ArithCoh.Jorgenson.Degeneration.Plumbing
