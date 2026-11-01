module
public import RequestProject.Jorgenson.Degeneration.SpinCylinderResolventPositive
public import RequestProject.Jorgenson.Degeneration.SpinHeatMultiplierContinuity
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
public import Mathlib.Analysis.InnerProductSpace.StarOrder

/-! # Positive-time heat operators from the genuine cylinder resolvent -/
@[expose] public noncomputable section
namespace ArithCoh.Jorgenson.Degeneration.Spin

def cylinderHeatPositiveTime (ℓ : ℝ) (hℓ : ℓ ≠ 0) (t : ℝ) : CylinderL2 →L[ℂ] CylinderL2 :=
  cfc (p := IsSelfAdjoint) (heatResolventMultiplier t) (cylinderResolvent ℓ hℓ)

/-- Exact positive-time heat composition on the actual cylinder Hilbert space. -/
theorem cylinderHeatPositiveTime_add (ℓ : ℝ) (hℓ : ℓ ≠ 0)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    cylinderHeatPositiveTime ℓ hℓ (s + t) =
      cylinderHeatPositiveTime ℓ hℓ s * cylinderHeatPositiveTime ℓ hℓ t := by
  have he : heatResolventMultiplier (s + t) =
      (fun x => heatResolventMultiplier s x * heatResolventMultiplier t x) :=
    funext (heatResolventMultiplier_add s t)
  unfold cylinderHeatPositiveTime
  rw [he, cfc_mul (p := IsSelfAdjoint) _ _ _ (heatResolventMultiplier_contDiff hs).continuous.continuousOn
    (heatResolventMultiplier_contDiff ht).continuous.continuousOn]

theorem cylinderResolvent_spectrum_bounds (ℓ : ℝ) (hℓ : ℓ ≠ 0)
    {x : ℝ} (hx : x ∈ spectrum ℝ (cylinderResolvent ℓ hℓ)) : 0 ≤ x ∧ x ≤ 1 := by
  have hp : 0 ≤ cylinderResolvent ℓ hℓ :=
    (ContinuousLinearMap.nonneg_iff_isPositive _).mpr (cylinderResolvent_isPositive ℓ hℓ)
  refine ⟨spectrum_nonneg_of_nonneg hp hx, ?_⟩
  have hn := spectrum.norm_le_norm_mul_of_mem hx
  have hi : ‖(1 : CylinderL2 →L[ℂ] CylinderL2)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hR := cylinderResolvent_opNorm_le ℓ hℓ
  have hRn := norm_nonneg (cylinderResolvent ℓ hℓ)
  have hxn : x ≤ ‖x‖ := le_abs_self x
  rw [Real.norm_eq_abs] at hn hxn
  nlinarith

theorem cylinderHeatPositiveTime_norm_le (ℓ : ℝ) (hℓ : ℓ ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    ‖cylinderHeatPositiveTime ℓ hℓ t‖ ≤ 1 := by
  unfold cylinderHeatPositiveTime
  apply norm_cfc_le zero_le_one
  intro x hx
  have hb := cylinderResolvent_spectrum_bounds ℓ hℓ hx
  have hf := heatResolventMultiplier_bounds ht hb.1 hb.2
  simpa only [Real.norm_eq_abs, abs_of_nonneg hf.1] using hf.2

end ArithCoh.Jorgenson.Degeneration.Spin
