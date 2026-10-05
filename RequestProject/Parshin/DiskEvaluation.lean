module

public import Mathlib.Analysis.Complex.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Topology.TietzeExtension
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Analytic foundation of the primitive evaluation estimate

The holomorphic mean-value input is Mathlib's proved Cauchy integral theorem.
We derive the square-norm circle estimate by integrating the nonnegative
variance. No desired norm estimate is included as a hypothesis.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open Complex Metric Real
open scoped RealInnerProductSpace

local notation "⟪" x ", " y "⟫_ℝ" => inner ℝ x y

namespace ArithCoh.Parshin

/-- Jensen's square-norm inequality on a circle, proved from the nonnegative
variance; continuity is used to establish all integrability obligations. -/
theorem circle_mean_square {f : ℂ → ℂ} {c : ℂ} {r : ℝ}
    (hf : ContinuousOn f (sphere c |r|)) :
    ‖circleAverage f c r‖ ^ 2 ≤ circleAverage (fun z => ‖f z‖ ^ 2) c r := by
  let v := circleAverage f c r
  have hi : CircleIntegrable f c r := hf.circleIntegrable'
  have hn : CircleIntegrable (fun z => ‖f z‖ ^ 2) c r :=
    (hf.norm.pow 2).circleIntegrable'
  have hb : CircleIntegrable (fun z => ⟪v, f z⟫_ℝ) c r :=
    (continuousOn_const.inner hf).circleIntegrable'
  have hv : CircleIntegrable (fun _z : ℂ => ‖v‖ ^ 2) c r := circleIntegrable_const _ _ _
  have hb2 : CircleIntegrable (fun z => 2 * ⟪v, f z⟫_ℝ) c r := by
    exact hb.const_mul 2
  have hsub : CircleIntegrable (fun z => ‖f z‖ ^ 2 - 2 * ⟪v, f z⟫_ℝ) c r :=
    hn.sub hb2
  have hbmean : circleAverage (fun z => ⟪v, f z⟫_ℝ) c r = ‖v‖ ^ 2 := by
    have h := ((innerSL ℝ v).restrictScalars ℝ).circleAverage_comp_comm hi
    simpa [Function.comp_def, v, real_inner_self_eq_norm_sq] using h
  have hnon : 0 ≤ circleAverage (fun z => ‖f z - v‖ ^ 2) c r :=
    circleAverage_nonneg_of_nonneg (fun z _ => sq_nonneg _)
  have hvariance : circleAverage (fun z => ‖f z - v‖ ^ 2) c r =
      circleAverage (fun z => ‖f z‖ ^ 2) c r - ‖v‖ ^ 2 := by
    have hid : (fun z => ‖f z - v‖ ^ 2) =
        (fun z => ‖f z‖ ^ 2 - 2 * ⟪v, f z⟫_ℝ + ‖v‖ ^ 2) := by
      funext z
      rw [norm_sub_sq_real, real_inner_comm]
    rw [hid, circleAverage_fun_add (f₁ := fun z => ‖f z‖ ^ 2 - 2 * ⟪v, f z⟫_ℝ)
      (f₂ := fun _z => ‖v‖ ^ 2) hsub hv,
      circleAverage_fun_sub (f₁ := fun z => ‖f z‖ ^ 2)
        (f₂ := fun z => 2 * ⟪v, f z⟫_ℝ) hn hb2]
    have hmul : circleAverage (fun z => 2 * ⟪v, f z⟫_ℝ) c r =
        2 * circleAverage (fun z => ⟪v, f z⟫_ℝ) c r := by
      simpa only [smul_eq_mul] using
        (circleAverage_fun_smul (a := (2 : ℝ)) (f := fun z => ⟪v, f z⟫_ℝ) (c := c) (R := r))
    rw [hmul, hbmean, circleAverage_const]
    ring
  rw [hvariance] at hnon
  exact sub_nonneg.mp hnon

/-- The circular part of the holomorphic `L²` evaluation proof, with all
analytic input discharged by Cauchy's formula and the preceding variance lemma. -/
theorem holomorphic_circle_mean_square {f : ℂ → ℂ} {c : ℂ} {r : ℝ}
    (hr : 0 < r) (hf : DiffContOnCl ℂ f (ball c r)) :
    ‖f c‖ ^ 2 ≤ circleAverage (fun z => ‖f z‖ ^ 2) c r := by
  have hc : ContinuousOn f (sphere c |r|) := by
    rw [abs_of_pos hr]
    apply hf.2.mono
    rw [closure_ball c hr.ne']
    exact sphere_subset_closedBall
  have hm : circleAverage f c r = f c := by
    apply DiffContOnCl.circleAverage
    simpa [abs_of_pos hr] using hf
  simpa [hm] using circle_mean_square hc

/-- Radial energy of a disk, prior to the polar-coordinate identification with
the ordinary area integral. This is a concrete integral of the function. -/
def radialDiskEnergy (f : ℂ → ℂ) (c : ℂ) (r : ℝ) : ℝ :=
  ∫ t in 0..r, 2 * Real.pi * t * circleAverage (fun z => ‖f z‖ ^ 2) c t

theorem continuous_circle_energy {f : ℂ → ℂ} (hf : Continuous f) (c : ℂ) :
    Continuous (fun t => circleAverage (fun z => ‖f z‖ ^ 2) c t) := by
  have hc : Continuous (fun p : ℝ × ℝ => ‖f (circleMap c p.1 p.2)‖ ^ 2) := by
    unfold circleMap
    fun_prop
  have hi := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := MeasureTheory.volume) (f := fun t θ => ‖f (circleMap c t θ)‖ ^ 2)
    hc 0 (2 * Real.pi)
  exact continuous_const.smul hi

/-- The genuine radial `L²` estimate, obtained by integrating the proved
circular inequality. Global continuity is currently required to establish
radial integrability; holomorphicity is needed only on this disk. -/
theorem holomorphic_radial_energy {f : ℂ → ℂ} {c : ℂ} {r : ℝ}
    (hr : 0 < r) (hf : Continuous f) (hhol : DiffContOnCl ℂ f (ball c r)) :
    Real.pi * r ^ 2 * ‖f c‖ ^ 2 ≤ radialDiskEnergy f c r := by
  have hcont : Continuous (fun t => 2 * Real.pi * t *
      circleAverage (fun z => ‖f z‖ ^ 2) c t) :=
    (continuous_const.mul continuous_id).mul (continuous_circle_energy hf c)
  have hbase : Continuous (fun t : ℝ => 2 * Real.pi * t * ‖f c‖ ^ 2) := by fun_prop
  have hle : (∫ t in 0..r, 2 * Real.pi * t * ‖f c‖ ^ 2) ≤ radialDiskEnergy f c r := by
    apply intervalIntegral.integral_mono_on hr.le
      (hbase.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
    intro t ht
    by_cases ht0 : t = 0
    · simp [ht0]
    have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
    have hm := holomorphic_circle_mean_square htpos
      (hhol.mono (ball_subset_ball ht.2))
    exact mul_le_mul_of_nonneg_left hm (by positivity)
  have hid : (∫ t in 0..r, 2 * Real.pi * t * ‖f c‖ ^ 2) =
      Real.pi * r ^ 2 * ‖f c‖ ^ 2 := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul, integral_id]
    ring
  rwa [hid] at hle

/-- A continuous function on a closed disk admits a global continuous
extension. We extend its two real components by Tietze. -/
theorem continuous_extension_closed_disk {f : ℂ → ℂ} {c : ℂ} {r : ℝ}
    (hf : ContinuousOn f (closedBall c r)) :
    ∃ F : ℂ → ℂ, Continuous F ∧ Set.EqOn F f (closedBall c r) := by
  let fp : C(closedBall c r, ℝ × ℝ) :=
    ⟨fun z => Complex.equivRealProdCLM (f z),
      Complex.equivRealProdCLM.continuous.comp hf.restrict⟩
  obtain ⟨G, hG⟩ := fp.exists_restrict_eq isClosed_closedBall
  refine ⟨fun z => Complex.equivRealProdCLM.symm (G z),
    Complex.equivRealProdCLM.symm.continuous.comp G.continuous, ?_⟩
  intro z hz
  have h := congrArg (fun k : C(closedBall c r, ℝ × ℝ) => k ⟨z, hz⟩) hG
  have h' : G z = Complex.equivRealProdCLM (f z) := h
  change Complex.equivRealProdCLM.symm (G z) = f z
  rw [h', ContinuousLinearEquiv.symm_apply_apply]

/-- The radial `L²` bound with only the local analytic assumptions from the
paper; global continuity of the original function is no longer required. -/
theorem holomorphic_radial_energy_local {f : ℂ → ℂ} {c : ℂ} {r : ℝ}
    (hr : 0 < r) (hhol : DiffContOnCl ℂ f (ball c r)) :
    Real.pi * r ^ 2 * ‖f c‖ ^ 2 ≤ radialDiskEnergy f c r := by
  have hf : ContinuousOn f (closedBall c r) := by
    simpa [closure_ball c hr.ne'] using hhol.2
  obtain ⟨F, hF, heq⟩ := continuous_extension_closed_disk hf
  have hFH : DiffContOnCl ℂ F (ball c r) := by
    refine ⟨hhol.1.congr (fun z hz => heq (ball_subset_closedBall hz)), hF.continuousOn⟩
  have hbound := holomorphic_radial_energy hr hF hFH
  have hE : radialDiskEnergy F c r = radialDiskEnergy f c r := by
    unfold radialDiskEnergy
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hr.le] at ht
    change 2 * Real.pi * t * circleAverage (fun z => ‖F z‖ ^ 2) c t =
      2 * Real.pi * t * circleAverage (fun z => ‖f z‖ ^ 2) c t
    congr 1
    apply circleAverage_congr_sphere
    intro z hz
    have hz' : z ∈ closedBall c r := by
      apply closedBall_subset_closedBall ht.2
      simpa [abs_of_nonneg ht.1] using sphere_subset_closedBall hz
    change ‖F z‖ ^ 2 = ‖f z‖ ^ 2
    rw [heq hz']
  rw [heq (mem_closedBall_self hr.le), hE] at hbound
  exact hbound

/-- The exact Jacobian-weighted iterated-integral expression of radial energy.
The identification with Lebesgue area is a subsequent polar-coordinate step. -/
theorem radialDiskEnergy_eq_iterated (f : ℂ → ℂ) (c : ℂ) (r : ℝ) :
    radialDiskEnergy f c r =
      ∫ t in 0..r, ∫ θ in 0..2 * Real.pi, t * ‖f (circleMap c t θ)‖ ^ 2 := by
  unfold radialDiskEnergy circleAverage
  apply intervalIntegral.integral_congr
  intro t _
  change 2 * Real.pi * t * ((2 * Real.pi)⁻¹ *
    (∫ θ in 0..2 * Real.pi, ‖f (circleMap c t θ)‖ ^ 2)) =
      ∫ θ in 0..2 * Real.pi, t * ‖f (circleMap c t θ)‖ ^ 2
  rw [intervalIntegral.integral_const_mul]
  field_simp [Real.pi_ne_zero]

/-- The square-root form of the local evaluation estimate. Energy still has
the concrete radial-integral definition above. -/
theorem holomorphic_radial_evaluation {f : ℂ → ℂ} {c : ℂ} {r : ℝ}
    (hr : 0 < r) (hhol : DiffContOnCl ℂ f (ball c r)) :
    ‖f c‖ ≤ Real.sqrt (radialDiskEnergy f c r) / (Real.sqrt Real.pi * r) := by
  have hsq := holomorphic_radial_energy_local hr hhol
  have hp : 0 < Real.sqrt Real.pi * r := mul_pos (Real.sqrt_pos.mpr Real.pi_pos) hr
  apply (le_div_iff₀ hp).2
  apply Real.le_sqrt_of_sq_le
  calc
    (‖f c‖ * (Real.sqrt Real.pi * r)) ^ 2 = Real.pi * r ^ 2 * ‖f c‖ ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le]
      ring
    _ ≤ radialDiskEnergy f c r := hsq

end ArithCoh.Parshin
