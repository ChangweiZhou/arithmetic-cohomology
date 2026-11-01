module
public import RequestProject.Jorgenson.Degeneration.SpinRadialProfileSchur

/-! # Literal convolution profiles act linearly, with the sharp L¹ norm bound -/
@[expose] public noncomputable section
open MeasureTheory
namespace ArithCoh.Jorgenson.Degeneration.Spin

theorem radialProfileOperator_sub (p q : ℝ → ℂ) (hp : Continuous p) (hq : Continuous q)
    (hip : Integrable p) (hiq : Integrable q) :
    radialProfileOperator (fun r => p r - q r) (hp.sub hq) (hip.sub hiq) =
      radialProfileOperator p hp hip - radialProfileOperator q hq hiq := by
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  filter_upwards [radialProfileOperator_ae (fun r => p r - q r) (hp.sub hq) (hip.sub hiq) u,
    radialProfileOperator_ae p hp hip u, radialProfileOperator_ae q hq hiq u,
    Lp.coeFn_sub (radialProfileOperator p hp hip u) (radialProfileOperator q hq hiq u),
    (radialProfileSchur p hp hip).kernel_apply_integrable u,
    (radialProfileSchur q hq hiq).kernel_apply_integrable u] with x hd h1 h2 hs hi1 hi2
  change radialProfileOperator (fun r => p r - q r) (hp.sub hq) (hip.sub hiq) u x =
    (radialProfileOperator p hp hip u - radialProfileOperator q hq hiq u) x
  rw [hd, hs, Pi.sub_apply, h1, h2]
  simp only [sub_mul]
  exact integral_sub hi1 hi2

theorem radialProfileOperator_smul (p : ℝ → ℂ) (hp : Continuous p) (hip : Integrable p) (c : ℂ) :
    radialProfileOperator (fun r => c * p r) (continuous_const.mul hp) (hip.const_mul c) =
      c • radialProfileOperator p hp hip := by
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  filter_upwards [radialProfileOperator_ae (fun r => c * p r) (continuous_const.mul hp) (hip.const_mul c) u,
    radialProfileOperator_ae p hp hip u, Lp.coeFn_smul c (radialProfileOperator p hp hip u)] with x hd h1 hs
  change radialProfileOperator (fun r => c * p r) (continuous_const.mul hp) (hip.const_mul c) u x =
    (c • radialProfileOperator p hp hip u) x
  rw [hd, hs, Pi.smul_apply, h1, smul_eq_mul, ← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun y => mul_assoc c (p (x - y)) (u y)

theorem radialProfileOperator_difference_norm_le (p q : ℝ → ℂ) (hp : Continuous p) (hq : Continuous q)
    (hip : Integrable p) (hiq : Integrable q) :
    ‖radialProfileOperator p hp hip - radialProfileOperator q hq hiq‖ ≤ ∫ r, ‖p r - q r‖ := by
  rw [← radialProfileOperator_sub]
  exact radialProfileOperator_norm_le _ _ _

end ArithCoh.Jorgenson.Degeneration.Spin
