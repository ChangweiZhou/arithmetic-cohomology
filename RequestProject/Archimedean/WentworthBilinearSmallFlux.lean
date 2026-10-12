module

public import RequestProject.Archimedean.WentworthBilinearLogPolar
public import RequestProject.Archimedean.WentworthSmallCircleFlux

set_option autoImplicit false

/-! The genuine mixed small-circle flux of two smooth fields tends to zero. -/

@[expose] public noncomputable section
namespace ArithCoh.Archimedean.WentworthCollar
open MeasureTheory Set Filter
open scoped Topology

def mixedRoundFluxDensity (u v : Plane → ℝ) (r θ : ℝ) : ℝ :=
  let z : Plane := (r * Real.cos θ, r * Real.sin θ)
  u z * (Real.cos θ * dx v z + Real.sin θ * dy v z)

def mixedRoundFlux (u v : Plane → ℝ) (r : ℝ) : ℝ :=
  r * ∫ θ in 0..2 * Real.pi, mixedRoundFluxDensity u v r θ

private theorem continuous_mixedRoundFluxDensity {u v : Plane → ℝ} (hu : ContDiff ℝ 2 u)
    (hv : ContDiff ℝ 2 v) : Continuous (Function.uncurry (mixedRoundFluxDensity u v)) := by
  have hz : Continuous (fun p : Plane => (p.1 * Real.cos p.2, p.1 * Real.sin p.2)) := by fun_prop
  have hx := (Real.continuous_cos.comp continuous_snd).mul ((contDiff_dx hv).continuous.comp hz)
  have hy := (Real.continuous_sin.comp continuous_snd).mul ((contDiff_dy hv).continuous.comp hz)
  exact (hu.continuous.comp hz).mul (hx.add hy)

theorem continuous_mixedRoundFlux {u v : Plane → ℝ} (hu : ContDiff ℝ 2 u)
    (hv : ContDiff ℝ 2 v) : Continuous (mixedRoundFlux u v) := by
  have hi : Continuous (fun r : ℝ => ∫ θ in Icc (0 : ℝ) (2 * Real.pi),
      mixedRoundFluxDensity u v r θ) :=
    continuous_parametric_integral_of_continuous (continuous_mixedRoundFluxDensity hu hv) isCompact_Icc
  have he : (fun r : ℝ => ∫ θ in 0..2 * Real.pi, mixedRoundFluxDensity u v r θ) =
      fun r => ∫ θ in Icc (0 : ℝ) (2 * Real.pi), mixedRoundFluxDensity u v r θ := by
    funext r
    rw [intervalIntegral.integral_of_le (by positivity)]
    exact integral_Icc_eq_integral_Ioc.symm
  have hi' : Continuous (fun r : ℝ => ∫ θ in 0..2 * Real.pi, mixedRoundFluxDensity u v r θ) := by
    rw [he]
    exact hi
  exact continuous_id.mul hi'

@[simp] theorem mixedRoundFlux_zero (u v : Plane → ℝ) : mixedRoundFlux u v 0 = 0 := by
  simp [mixedRoundFlux]

theorem mixedNormalFlux_logPullback_eq {u v : Plane → ℝ} (hv : Differentiable ℝ v)
    (t : ℝ) : mixedNormalFlux (logPullback u) (logPullback v) (2 * Real.pi) t =
      mixedRoundFlux u v (Real.exp t) := by
  unfold mixedNormalFlux mixedRoundFlux
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro θ _
  change logPullback u (t, θ) * dx (logPullback v) (t, θ) =
    Real.exp t * mixedRoundFluxDensity u v (Real.exp t) θ
  rw [dx_logPullback hv]
  unfold logPullback logPolar mixedRoundFluxDensity
  ring

/-- The true mixed inner-boundary term vanishes by smoothness of both original fields. -/
theorem tendsto_mixedNormalFlux_logPullback_atBot {u v : Plane → ℝ} (hu : ContDiff ℝ 2 u)
    (hv : ContDiff ℝ 2 v) :
    Tendsto (fun t => mixedNormalFlux (logPullback u) (logPullback v) (2 * Real.pi) t) atBot (𝓝 0) := by
  have h := ((continuous_mixedRoundFlux hu hv).tendsto 0).comp Real.tendsto_exp_atBot
  simpa only [mixedRoundFlux_zero,
    mixedNormalFlux_logPullback_eq (hv.differentiable (by norm_num))] using h

end ArithCoh.Archimedean.WentworthCollar
end
