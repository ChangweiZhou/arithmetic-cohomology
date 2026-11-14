module

public import RequestProject.Jorgenson.Degeneration.PlumbingNeckMetric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-! # The actual collar metric converges to the punctured-disk cusp metric

This is a pointwise geometric limit, not the full C∞/area family theorem.
-/

@[expose] public noncomputable section

open Set Topology Filter

namespace ArithCoh.Jorgenson.Degeneration.Plumbing

/-- Regularization of the actual collar coefficient at zero pinching scale. -/
def regularCollarLam (a s : ℝ) : ℝ := 1 / (-s * Real.sinc (-a * s))

theorem regularCollarLam_zero (s : ℝ) : regularCollarLam 0 s = -1 / s := by
  simp [regularCollarLam, div_eq_mul_inv]

theorem collarLam_eq_regular {a s : ℝ} (ha : a ≠ 0) (hs : s ≠ 0) :
    Collar.lam a s = regularCollarLam a s := by
  unfold Collar.lam regularCollarLam
  rw [Real.sinc_of_ne_zero (mul_ne_zero (neg_ne_zero.mpr ha) hs)]
  by_cases hsin : Real.sin (-a * s) = 0
  · have hsin' : Real.sin (a * s) = 0 := by
      simpa only [neg_mul, Real.sin_neg, neg_eq_zero] using hsin
    simp [hsin']
  · field_simp

theorem regularCollarLam_continuousAt_zero {s : ℝ} (hs : s ≠ 0) :
    ContinuousAt (fun a => regularCollarLam a s) 0 := by
  unfold regularCollarLam
  apply continuousAt_const.div
    (continuousAt_const.mul (Real.continuous_sinc.continuousAt.comp
      (continuousAt_id.neg.mul_const s)))
  simpa using neg_ne_zero.mpr hs

theorem collarLam_tendsto_cusp {α : Type*} {F : Filter α} {a : α → ℝ}
    (ha : Tendsto a F (𝓝 0)) (hne : ∀ᶠ t in F, a t ≠ 0) {s : ℝ} (hs : s ≠ 0) :
    Tendsto (fun t => Collar.lam (a t) s) F (𝓝 (-1 / s)) := by
  have h := (regularCollarLam_continuousAt_zero hs).tendsto.comp ha
  rw [regularCollarLam_zero] at h
  apply h.congr'
  filter_upwards [hne] with t ht
  exact (collarLam_eq_regular ht hs).symm

theorem parameterLogLength_tendsto {α : Type*} {F : Filter α}
    (τ : α → Parameter) (hτ : Tendsto (fun t => ‖(τ t).value‖) F (𝓝 0)) :
    Tendsto (fun t => (τ t).logLength) F atTop := by
  have hn : Tendsto (fun t => ‖(τ t).value‖) F (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hτ, Eventually.of_forall fun t => norm_pos_iff.mpr (τ t).nonzero⟩
  exact tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hn)

/-- The genuine model metric density on the fixed punctured coordinate disk. -/
def cuspDensity (z : ℂ) : ℝ := 1 / (‖z‖ ^ 2 * (Real.log ‖z‖) ^ 2)

theorem neckModelDensity_tendsto_cusp {α : Type*} {F : Filter α}
    (τ : α → Parameter) (hτ : Tendsto (fun t => ‖(τ t).value‖) F (𝓝 0))
    {z : ℂ} (hz : z ≠ 0) (hz1 : ‖z‖ < 1) :
    Tendsto (fun t => neckModelDensity (τ t) z) F (𝓝 (cuspDensity z)) := by
  have hs : Real.log ‖z‖ ≠ 0 := (Real.log_neg (norm_pos_iff.mpr hz) hz1).ne
  have ha := (parameterLogLength_tendsto τ hτ).const_div_atTop Real.pi
  have h := (collarLam_tendsto_cusp ha (Eventually.of_forall fun t =>
    div_ne_zero Real.pi_ne_zero (τ t).logLength_pos.ne') hs).pow 2
  have hd := h.div_const (‖z‖ ^ 2)
  convert hd using 1
  unfold cuspDensity
  ring

end ArithCoh.Jorgenson.Degeneration.Plumbing
