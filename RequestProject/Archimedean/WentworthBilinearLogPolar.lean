module

public import RequestProject.Archimedean.WentworthBilinearCollar
public import RequestProject.Archimedean.WentworthAnnulusGreen

set_option autoImplicit false

/-! Actual mixed Dirichlet energy and Green formula on a complete round annulus. -/

@[expose] public noncomputable section
namespace ArithCoh.Archimedean.WentworthCollar
open MeasureTheory Set

/-- The actual gradient pairing transforms by the proved area Jacobian. -/
theorem mixedEnergy_logPullback {u v : Plane → ℝ} (hu : Differentiable ℝ u)
    (hv : Differentiable ℝ v) (p : Plane) :
    mixedEnergy (logPullback u) (logPullback v) p =
      Real.exp (2 * p.1) * mixedEnergy u v (logPolar p) := by
  rw [mixedEnergy, dx_logPullback hu, dx_logPullback hv, dy_logPullback hu, dy_logPullback hv]
  rw [two_mul, Real.exp_add]
  unfold mixedEnergy
  calc
    _ = Real.exp p.1 ^ 2 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) *
      (dx u (logPolar p) * dx v (logPolar p) + dy u (logPolar p) * dy v (logPolar p)) := by ring
    _ = _ := by rw [Real.cos_sq_add_sin_sq]; ring

/-- The genuine Cartesian mixed Green integrand equals its flat-chart integral. -/
theorem integral_mixedGreen_logPolar {u v : Plane → ℝ} (hu : Differentiable ℝ u)
    (hv : ContDiff ℝ 2 v) (s : Set Plane) (hs : MeasurableSet s) (hstrip : s ⊆ logPolarStrip) :
    (∫ z in logPolar '' s, mixedEnergy u v z + u z * laplace v z) =
      ∫ p in s, mixedEnergy (logPullback u) (logPullback v) p +
        logPullback u p * laplace (logPullback v) p := by
  rw [integral_image_logPolar s hs hstrip]
  apply setIntegral_congr_fun hs
  intro p _
  change Real.exp (2 * p.1) * (mixedEnergy u v (logPolar p) + u (logPolar p) * laplace v (logPolar p)) =
    mixedEnergy (logPullback u) (logPullback v) p + logPullback u p * laplace (logPullback v) p
  rw [mixedEnergy_logPullback hu (hv.differentiable (by norm_num)), laplace_logPullback hv]
  unfold logPullback
  ring

/-- Bilinear Green on the complete Euclidean annulus, including removal of the null slit. -/
theorem roundAnnulus_bilinear_green {u v : Plane → ℝ} (hu : ContDiff ℝ 2 u)
    (hv : ContDiff ℝ 2 v) (a b : ℝ) (hab : a ≤ b) :
    (∫ z in roundAnnulus a b, mixedEnergy u v z + u z * laplace v z) =
      mixedNormalFlux (logPullback u) (logPullback v) (2 * Real.pi) b -
        mixedNormalFlux (logPullback u) (logPullback v) (2 * Real.pi) a := by
  rw [integral_roundAnnulus_eq_image]
  rw [integral_mixedGreen_logPolar (hu.differentiable (by norm_num)) hv _
    (measurableSet_Icc.prod measurableSet_Ioo) (fun p hp => ⟨Set.mem_univ _, hp.2⟩)]
  rw [setIntegral_congr_set (logAnnulus_rectangle_ae a b)]
  have h := periodic_bilinear_green_shift (contDiff_logPullback hu) (contDiff_logPullback hv)
    (2 * Real.pi) (by positivity) (logPullback_periodic u) (logPullback_periodic v)
    a b (-Real.pi) hab
  have hend : -Real.pi + 2 * Real.pi = Real.pi := by ring
  rw [hend] at h
  exact h

end ArithCoh.Archimedean.WentworthCollar
end
