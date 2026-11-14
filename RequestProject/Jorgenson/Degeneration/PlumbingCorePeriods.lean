module

public import RequestProject.Jorgenson.Degeneration.PlumbingLaurentDifferential
public import RequestProject.Jorgenson.Degeneration.ComplexDiskPeriods
public import RequestProject.Jorgenson.Degeneration.PlumbingCoreGeodesic

/-! # Exact A-period of the local sewn differential on the actual core

Both regular branch terms have primitives on their disks. Their periods
vanish on the actual core and its reflected closed curve. The remaining
period is exactly 2πi times the residue, independently of the regular tails.
This is a local normalization result; global Fay differentials still require
the global sewing equation.
-/

@[expose] public noncomputable section

open Set Topology

namespace ArithCoh.Jorgenson.Degeneration.Plumbing

def reflectedCore (τ : Parameter) (t : ℝ) : ℂ := neckSwap τ (corePoint τ t)

theorem reflectedCore_smooth (τ : Parameter) : ContDiff ℝ 1 (reflectedCore τ) := by
  have hc : ContDiff ℝ 1 (corePoint τ) := (corePoint_smooth τ).of_le (by norm_num)
  simpa only [reflectedCore, neckSwap, div_eq_mul_inv] using
    (contDiff_const.mul (hc.inv (fun t => corePoint_ne_zero τ t)))

theorem reflectedCore_hasDerivAt (τ : Parameter) (t : ℝ) :
    HasDerivAt (reflectedCore τ) ((-τ.value / corePoint τ t ^ 2) * deriv (corePoint τ) t) t := by
  have hc := (corePoint_hasDerivAt τ t).differentiableAt.hasDerivAt
  simpa only [reflectedCore, Function.comp_def, smul_eq_mul, mul_comm] using
    (neckSwap_hasDerivAt τ (corePoint_ne_zero τ t)).scomp t hc

theorem corePoint_mem_unit (τ : Parameter) (t : ℝ) : corePoint τ t ∈ Metric.ball 0 1 := by
  rw [Metric.mem_ball, dist_zero_right, corePoint_norm]
  linarith [τ.coreRadius_lt_quarter]

theorem reflectedCore_mem_unit (τ : Parameter) (t : ℝ) : reflectedCore τ t ∈ Metric.ball 0 1 := by
  rw [Metric.mem_ball, dist_zero_right, reflectedCore, corePoint_swap_norm]
  linarith [τ.coreRadius_lt_quarter]

theorem reflectedCore_closed (τ : Parameter) : reflectedCore τ 1 = reflectedCore τ 0 := by
  unfold reflectedCore
  rw [show (1 : ℝ) = 0 + 1 by norm_num, corePoint_periodic]

theorem sewnDifferential_core_pullback (τ : Parameter) (r : ℂ) (f₁ f₂ : ℂ → ℂ) (t : ℝ) :
    sewnDifferential τ r f₁ f₂ (corePoint τ t) * deriv (corePoint τ) t =
      r * ((2 * Real.pi : ℝ) * Complex.I) + f₁ (corePoint τ t) * deriv (corePoint τ) t +
        f₂ (reflectedCore τ t) * deriv (reflectedCore τ) t := by
  have hlog : (r / corePoint τ t) * deriv (corePoint τ) t = r * ((2 * Real.pi : ℝ) * Complex.I) := by
    rw [(corePoint_hasDerivAt τ t).deriv]
    field_simp [corePoint_ne_zero τ t]
  rw [(reflectedCore_hasDerivAt τ t).deriv, ← hlog]
  unfold sewnDifferential reflectedCore
  ring

/-- The local sewn differential's period on the actual pinching circle is
exactly its logarithmic residue contribution; regular tails cancel by proof. -/
theorem sewnDifferential_core_period (τ : Parameter) (r : ℂ) (f₁ f₂ : ℂ → ℂ)
    (h₁ : DifferentiableOn ℂ f₁ (Metric.ball 0 1))
    (h₂ : DifferentiableOn ℂ f₂ (Metric.ball 0 1)) :
    (∫ t in (0 : ℝ)..1, sewnDifferential τ r f₁ f₂ (corePoint τ t) * deriv (corePoint τ) t) =
      r * ((2 * Real.pi : ℝ) * Complex.I) := by
  have hc : ContDiff ℝ 1 (corePoint τ) := (corePoint_smooth τ).of_le (by norm_num)
  have hp : corePoint τ 1 = corePoint τ 0 := by
    simpa only [zero_add] using corePoint_periodic τ 0
  have hreg₁ := regular_disk_period_zero f₁ h₁ (corePoint τ) hc
    (fun t _ => corePoint_mem_unit τ t) hp
  have hreg₂ := regular_disk_period_zero f₂ h₂ (reflectedCore τ) (reflectedCore_smooth τ)
    (fun t _ => reflectedCore_mem_unit τ t) (reflectedCore_closed τ)
  have hi₁ : IntervalIntegrable (fun t => f₁ (corePoint τ t) * deriv (corePoint τ) t)
      MeasureTheory.volume 0 1 :=
    ((h₁.continuousOn.comp hc.continuous.continuousOn (fun t _ => corePoint_mem_unit τ t)).mul
      hc.continuous_deriv_one.continuousOn).intervalIntegrable
  have hi₂ : IntervalIntegrable (fun t => f₂ (reflectedCore τ t) * deriv (reflectedCore τ) t)
      MeasureTheory.volume 0 1 :=
    ((h₂.continuousOn.comp (reflectedCore_smooth τ).continuous.continuousOn
      (fun t _ => reflectedCore_mem_unit τ t)).mul
      (reflectedCore_smooth τ).continuous_deriv_one.continuousOn).intervalIntegrable
  have hi₀ : IntervalIntegrable (fun _ : ℝ => r * ((2 * Real.pi : ℝ) * Complex.I))
      MeasureTheory.volume 0 1 := intervalIntegrable_const
  simp_rw [sewnDifferential_core_pullback]
  rw [intervalIntegral.integral_add (hi₀.add hi₁) hi₂,
    intervalIntegral.integral_add hi₀ hi₁, hreg₁, hreg₂]
  simp

/-- With the standard residue 1/(2πi), the actual core A-period is one. -/
theorem sewnDifferential_core_normalized (τ : Parameter) (f₁ f₂ : ℂ → ℂ)
    (h₁ : DifferentiableOn ℂ f₁ (Metric.ball 0 1))
    (h₂ : DifferentiableOn ℂ f₂ (Metric.ball 0 1)) :
    (∫ t in (0 : ℝ)..1, sewnDifferential τ (1 / ((2 * Real.pi : ℝ) * Complex.I)) f₁ f₂
      (corePoint τ t) * deriv (corePoint τ) t) = 1 := by
  rw [sewnDifferential_core_period τ _ f₁ f₂ h₁ h₂]
  have h : ((2 * Real.pi : ℝ) : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (mul_pos (by norm_num) Real.pi_pos).ne') Complex.I_ne_zero
  field_simp

end ArithCoh.Jorgenson.Degeneration.Plumbing
