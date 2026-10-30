module
public import RequestProject.Jorgenson.Degeneration.SpinHeatGeneratorMultiplier
public import RequestProject.Jorgenson.Degeneration.SpinCylinderHeatOperator
/-! # Positive-time heat operators from the genuine cylinder resolvent -/
@[expose] public noncomputable section
namespace ArithCoh.Jorgenson.Degeneration
open Spin
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (R : E →L[ℂ] E)

def originalResolventHeat  (t : ℝ) : E →L[ℂ] E :=
  cfc (p := IsSelfAdjoint) (heatResolventMultiplier t) (R)

/-- Exact positive-time heat composition on the actual cylinder Hilbert space. -/
theorem originalResolventHeat_add 
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    originalResolventHeat R (s + t) =
      originalResolventHeat R s * originalResolventHeat R t := by
  have he : heatResolventMultiplier (s + t) =
      (fun x => heatResolventMultiplier s x * heatResolventMultiplier t x) :=
    funext (heatResolventMultiplier_add s t)
  unfold originalResolventHeat
  rw [he, cfc_mul (p := IsSelfAdjoint) _ _ _ (heatResolventMultiplier_contDiff hs).continuous.continuousOn
    (heatResolventMultiplier_contDiff ht).continuous.continuousOn]

theorem originalResolvent_spectrum_bounds
    (hpos : R.IsPositive) (hbound : ‖R‖ ≤ 1)
    {x : ℝ} (hx : x ∈ spectrum ℝ (R)) : 0 ≤ x ∧ x ≤ 1 := by
  have hp : 0 ≤ R :=
    (ContinuousLinearMap.nonneg_iff_isPositive _).mpr hpos
  refine ⟨spectrum_nonneg_of_nonneg hp hx, ?_⟩
  have hn := spectrum.norm_le_norm_mul_of_mem hx
  have hi : ‖(1 : E →L[ℂ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hR := hbound
  have hRn := norm_nonneg (R)
  have hxn : x ≤ ‖x‖ := le_abs_self x
  rw [Real.norm_eq_abs] at hn hxn
  nlinarith

theorem originalResolventHeat_norm_le (hpos : R.IsPositive) (hbound : ‖R‖ ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    ‖originalResolventHeat R t‖ ≤ 1 := by
  unfold originalResolventHeat
  apply norm_cfc_le zero_le_one
  intro x hx
  have hb := originalResolvent_spectrum_bounds R hpos hbound hx
  have hf := heatResolventMultiplier_bounds ht hb.1 hb.2
  simpa only [Real.norm_eq_abs, abs_of_nonneg hf.1] using hf.2

def originalResolventHeatForcing (t : ℝ) : E →L[ℂ] E :=
  cfc (p := IsSelfAdjoint) (heatInverseResolventMultiplier t) (R)

theorem originalResolventHeat_forcing_operator (hsa : IsSelfAdjoint R) {t : ℝ} (ht : 0 < t) :
    R * originalResolventHeatForcing R t = originalResolventHeat R t := by
  let g := heatInverseResolventMultiplier t
  have hi := cfc_id' ℝ R hsa
  change R * cfc (p := IsSelfAdjoint) g R = cfc (p := IsSelfAdjoint) (heatResolventMultiplier t) R
  calc
    _ = cfc (p := IsSelfAdjoint) (fun x : ℝ => x) R * cfc (p := IsSelfAdjoint) g R := by rw [hi]
    _ = cfc (p := IsSelfAdjoint) (fun x : ℝ => x * g x) R :=
      (cfc_mul (p := IsSelfAdjoint) (fun x : ℝ => x) g R continuous_id.continuousOn
        (heatInverseResolventMultiplier_contDiff ht).continuous.continuousOn).symm
    _ = _ := by
      have he : (fun x : ℝ => x * g x) = heatResolventMultiplier t :=
        funext (heatInverseResolventMultiplier_cancel t)
      rw [he]

theorem originalResolventHeat_forcing_apply (hsa : IsSelfAdjoint R) {t : ℝ} (ht : 0 < t) (u : E) :
    R (originalResolventHeatForcing R t u) = originalResolventHeat R t u :=
  congrArg (fun a : E →L[ℂ] E => a u) (originalResolventHeat_forcing_operator R hsa ht)

end ArithCoh.Jorgenson.Degeneration
