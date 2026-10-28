module

public import RequestProject.Jorgenson.Degeneration.PlumbingNeckCrossing
public import RequestProject.Jorgenson.Degeneration.ComplexDiskPrimitive

/-! # Exact crossing period of the actual sewn neck differential

The residue contributes log τ - 2 log r. The regular tails contribute endpoint
differences of anchored disk primitives, leaving no unestimated integral along
a path whose logarithmic length diverges.
-/

@[expose] public noncomputable section

open Set Topology Complex

namespace ArithCoh.Jorgenson.Degeneration.Plumbing

def reflectedCrossing (τ : Parameter) (r t : ℝ) : ℂ := neckSwap τ (neckCrossing τ r t)

theorem reflectedCrossing_smooth (τ : Parameter) (r : ℝ) : ContDiff ℝ 1 (reflectedCrossing τ r) := by
  simpa only [reflectedCrossing, neckSwap, div_eq_mul_inv] using
    (contDiff_const.mul ((neckCrossing_smooth τ r).inv (neckCrossing_ne_zero τ r)))

theorem reflectedCrossing_hasDerivAt (τ : Parameter) (r t : ℝ) :
    HasDerivAt (reflectedCrossing τ r)
      ((-τ.value / neckCrossing τ r t ^ 2) * deriv (neckCrossing τ r) t) t := by
  simpa only [reflectedCrossing, Function.comp_def, smul_eq_mul, mul_comm] using
    (neckSwap_hasDerivAt τ (neckCrossing_ne_zero τ r t)).scomp t
      (neckCrossing_hasDerivAt τ r t).differentiableAt.hasDerivAt

theorem reflectedCrossing_zero (τ : Parameter) (r : ℝ) (hr : 0 < r) :
    reflectedCrossing τ r 0 = τ.value / r := by
  rw [reflectedCrossing, neckCrossing_zero τ r hr]
  rfl

theorem reflectedCrossing_one (τ : Parameter) (r : ℝ) (hr : 0 < r) :
    reflectedCrossing τ r 1 = r := by
  rw [reflectedCrossing, neckCrossing_one τ r hr, neckSwap]
  field_simp [τ.nonzero, Complex.ofReal_ne_zero.mpr hr.ne']

theorem sewnDifferential_crossing_pullback (τ : Parameter) (r : ℝ) (residue : ℂ)
    (f₁ f₂ : ℂ → ℂ) (t : ℝ) :
    sewnDifferential τ residue f₁ f₂ (neckCrossing τ r t) * deriv (neckCrossing τ r) t =
      (residue / neckCrossing τ r t) * deriv (neckCrossing τ r) t +
        f₁ (neckCrossing τ r t) * deriv (neckCrossing τ r) t +
        f₂ (reflectedCrossing τ r t) * deriv (reflectedCrossing τ r) t := by
  rw [(reflectedCrossing_hasDerivAt τ r t).deriv]
  unfold sewnDifferential reflectedCrossing
  ring

theorem sewnDifferential_crossing_period (τ : Parameter) (r : ℝ) (hr : 0 < r) (hr1 : r < 1)
    (hτ : ‖τ.value‖ < r) (residue : ℂ) (f₁ f₂ : ℂ → ℂ)
    (h₁ : DifferentiableOn ℂ f₁ (Metric.ball 0 1))
    (h₂ : DifferentiableOn ℂ f₂ (Metric.ball 0 1)) :
    (∫ t in (0 : ℝ)..1, sewnDifferential τ residue f₁ f₂ (neckCrossing τ r t) *
      deriv (neckCrossing τ r) t) = residue * crossingLog τ r +
        (diskPrimitive f₁ h₁ (τ.value / r) - diskPrimitive f₁ h₁ r) +
        (diskPrimitive f₂ h₂ r - diskPrimitive f₂ h₂ (τ.value / r)) := by
  have hm (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) : neckCrossing τ r t ∈ Metric.ball (0 : ℂ) 1 := by
    have hn := neckCrossing_mem τ r hr hr1 hτ (by simpa only [uIcc_of_le zero_le_one] using ht)
    simpa only [Metric.mem_ball, dist_zero_right] using hn.2
  have hm' (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) : reflectedCrossing τ r t ∈ Metric.ball (0 : ℂ) 1 := by
    have hn := neckSwap_mem τ (neckCrossing_mem τ r hr hr1 hτ
      (by simpa only [uIcc_of_le zero_le_one] using ht))
    simpa only [Metric.mem_ball, dist_zero_right, reflectedCrossing] using hn.2
  have hF₁ := diskPrimitive_integral f₁ h₁ (neckCrossing τ r) (neckCrossing_smooth τ r) hm
  have hF₂ := diskPrimitive_integral f₂ h₂ (reflectedCrossing τ r) (reflectedCrossing_smooth τ r) hm'
  have hi₁ : IntervalIntegrable (fun t => f₁ (neckCrossing τ r t) * deriv (neckCrossing τ r) t)
      MeasureTheory.volume 0 1 :=
    ((h₁.continuousOn.comp (neckCrossing_smooth τ r).continuous.continuousOn hm).mul
      (neckCrossing_smooth τ r).continuous_deriv_one.continuousOn).intervalIntegrable
  have hi₂ : IntervalIntegrable (fun t => f₂ (reflectedCrossing τ r t) * deriv (reflectedCrossing τ r) t)
      MeasureTheory.volume 0 1 :=
    ((h₂.continuousOn.comp (reflectedCrossing_smooth τ r).continuous.continuousOn hm').mul
      (reflectedCrossing_smooth τ r).continuous_deriv_one.continuousOn).intervalIntegrable
  have he (t : ℝ) : (residue / neckCrossing τ r t) * deriv (neckCrossing τ r) t =
      residue * crossingLog τ r := by
    rw [(neckCrossing_hasDerivAt τ r t).deriv]
    field_simp [neckCrossing_ne_zero τ r t]
  have hi₀ : IntervalIntegrable
      (fun t => (residue / neckCrossing τ r t) * deriv (neckCrossing τ r) t)
      MeasureTheory.volume 0 1 := by
    simp_rw [he]
    exact intervalIntegrable_const
  simp_rw [sewnDifferential_crossing_pullback]
  rw [intervalIntegral.integral_add (hi₀.add hi₁) hi₂,
    intervalIntegral.integral_add hi₀ hi₁, neckCrossing_logarithmic_period, hF₁, hF₂,
    neckCrossing_one τ r hr, neckCrossing_zero τ r hr,
    reflectedCrossing_one τ r hr, reflectedCrossing_zero τ r hr]

end ArithCoh.Jorgenson.Degeneration.Plumbing
