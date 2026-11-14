module

public import RequestProject.Jorgenson.Degeneration.AnnularCauchyFormula
public import RequestProject.Jorgenson.Degeneration.CircleKernelHolomorphy

/-! # Regular disk parts extracted from an arbitrary annular coefficient

Both functions are actual contour integrals. The reflected inner integral is
holomorphic on the disk of radius ‖τ‖/r, including its center; no regular-tail
representation of the original coefficient is assumed.
-/

@[expose] public noncomputable section

open Set Topology Complex
open scoped NNReal ENNReal

namespace ArithCoh.Jorgenson.Degeneration.ComplexAnnulus

def positivePart (f : ℂ → ℂ) (R : ℝ) (z : ℂ) : ℂ :=
  (2 * Real.pi * I : ℂ)⁻¹ * ∮ ζ in C(0, R), (ζ - z)⁻¹ * f ζ

def reflectedPart (f : ℂ → ℂ) (r : ℝ) (τ w : ℂ) : ℂ :=
  (2 * Real.pi * I : ℂ)⁻¹ * ∮ ζ in C(0, r), (w - τ / ζ)⁻¹ * f ζ

def residue (f : ℂ → ℂ) (r : ℝ) : ℂ :=
  (2 * Real.pi * I : ℂ)⁻¹ * ∮ ζ in C(0, r), f ζ

theorem positivePart_holomorphic (f : ℂ → ℂ) {R : ℝ} (hR : 0 < R)
    (hf : ContinuousOn f (Metric.sphere (0 : ℂ) R)) :
    DifferentiableOn ℂ (positivePart f R) (Metric.ball 0 R) := by
  have hi := hf.circleIntegrable hR.le
  have hp := hasFPowerSeriesOn_cauchy_integral (R := (⟨R, hR.le⟩ : ℝ≥0)) hi hR
  simpa only [positivePart, Metric.eball_coe, smul_eq_mul] using
    hp.analyticOnNhd.differentiableOn

theorem circle_ne_zero {r : ℝ} (hr : 0 < r) {ζ : ℂ}
    (hζ : ζ ∈ Metric.sphere (0 : ℂ) r) : ζ ≠ 0 := by
  have hn : ‖ζ‖ = r := by simpa only [Metric.mem_sphere, dist_zero_right] using hζ
  apply norm_ne_zero_iff.mp
  rw [hn]
  exact hr.ne'

theorem reflected_denominator_ne {r : ℝ} (_hr : 0 < r) (τ : ℂ) {w ζ : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) (‖τ‖ / r))
    (hζ : ζ ∈ Metric.sphere (0 : ℂ) r) : w - τ / ζ ≠ 0 := by
  apply sub_ne_zero.mpr
  intro he
  have hn : ‖ζ‖ = r := by simpa only [Metric.mem_sphere, dist_zero_right] using hζ
  have hh : ‖w‖ < ‖τ‖ / r := by simpa only [Metric.mem_ball, dist_zero_right] using hw
  rw [he, norm_div, hn] at hh
  exact lt_irrefl _ hh

theorem reflectedKernel_continuousOn (f : ℂ → ℂ) {r : ℝ} (hr : 0 < r) (τ : ℂ)
    (hf : ContinuousOn f (Metric.sphere (0 : ℂ) r)) :
    ContinuousOn (fun p : ℂ × ℂ => (p.1 - τ / p.2)⁻¹ * f p.2)
      (Metric.ball 0 (‖τ‖ / r) ×ˢ Metric.sphere 0 r) := by
  have hdiv : ContinuousOn (fun p : ℂ × ℂ => τ / p.2)
      (Metric.ball 0 (‖τ‖ / r) ×ˢ Metric.sphere 0 r) :=
    continuousOn_const.div continuous_snd.continuousOn
      (fun p hp => circle_ne_zero hr hp.2)
  exact ((continuous_fst.continuousOn.sub hdiv).inv₀
    (fun p hp => reflected_denominator_ne hr τ hp.1 hp.2)).mul
    (hf.comp continuous_snd.continuousOn (fun _ hp => hp.2))

theorem reflectedPart_holomorphic (f : ℂ → ℂ) {r : ℝ} (hr : 0 < r) (τ : ℂ)
    (hf : ContinuousOn f (Metric.sphere (0 : ℂ) r)) :
    DifferentiableOn ℂ (reflectedPart f r τ) (Metric.ball 0 (‖τ‖ / r)) := by
  have hd := Fay.circleIntegral_holomorphic (fun w ζ => (w - τ / ζ)⁻¹ * f ζ)
    r hr Metric.isOpen_ball (reflectedKernel_continuousOn f hr τ hf) (by
      intro ζ hζ
      exact ((differentiableOn_id.sub (differentiableOn_const (τ / ζ))).inv
        (fun w hw => reflected_denominator_ne hr τ hw hζ)).mul
        (differentiableOn_const (f ζ)))
  exact hd.const_mul _

end ArithCoh.Jorgenson.Degeneration.ComplexAnnulus
