module

public import RequestProject.Archimedean.WentworthLogPolarDifferential

set_option autoImplicit false

/-!
# Actual smooth-field flux disappears at the centre of a round disk

The radius factor is the actual arc-length factor. Continuity of the original
Cartesian field and its gradient on compact angular intervals proves the
vanishing, without an assumed inner-boundary condition.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthCollar
open MeasureTheory Set Filter
open scoped Topology

/-- The genuine angular integrand u times its increasing-radius derivative. -/
def roundFluxDensity (u : Plane → ℝ) (r θ : ℝ) : ℝ :=
  let z : Plane := (r * Real.cos θ, r * Real.sin θ)
  u z * (Real.cos θ * dx u z + Real.sin θ * dy u z)

/-- The actual full-circle boundary pairing, with physical arc length r dθ. -/
def roundFlux (u : Plane → ℝ) (r : ℝ) : ℝ :=
  r * ∫ θ in 0..2 * Real.pi, roundFluxDensity u r θ

private theorem continuous_roundFluxDensity {u : Plane → ℝ} (hu : ContDiff ℝ 2 u) :
    Continuous (Function.uncurry (roundFluxDensity u)) := by
  have hz : Continuous (fun p : Plane => (p.1 * Real.cos p.2, p.1 * Real.sin p.2)) := by
    fun_prop
  have hx := (Real.continuous_cos.comp continuous_snd).mul ((contDiff_dx hu).continuous.comp hz)
  have hy := (Real.continuous_sin.comp continuous_snd).mul ((contDiff_dy hu).continuous.comp hz)
  exact (hu.continuous.comp hz).mul (hx.add hy)

/-- Compact-parameter integration preserves the actual continuous circle flux. -/
theorem continuous_roundFlux {u : Plane → ℝ} (hu : ContDiff ℝ 2 u) :
    Continuous (roundFlux u) := by
  have hi : Continuous (fun r : ℝ => ∫ θ in Icc (0 : ℝ) (2 * Real.pi),
      roundFluxDensity u r θ) :=
    continuous_parametric_integral_of_continuous (continuous_roundFluxDensity hu) isCompact_Icc
  have he : (fun r : ℝ => ∫ θ in 0..2 * Real.pi, roundFluxDensity u r θ) =
      fun r => ∫ θ in Icc (0 : ℝ) (2 * Real.pi), roundFluxDensity u r θ := by
    funext r
    rw [intervalIntegral.integral_of_le (by positivity)]
    exact integral_Icc_eq_integral_Ioc.symm
  have hi' : Continuous (fun r : ℝ => ∫ θ in 0..2 * Real.pi, roundFluxDensity u r θ) := by
    rw [he]
    exact hi
  exact continuous_id.mul hi'

@[simp] theorem roundFlux_zero (u : Plane → ℝ) : roundFlux u 0 = 0 := by
  simp [roundFlux]

/-- The actual logarithmic collar flux is the physical round-circle flux. -/
theorem normalFlux_logPullback_eq_roundFlux {u : Plane → ℝ} (hu : Differentiable ℝ u)
    (t : ℝ) : normalFlux (logPullback u) (2 * Real.pi) t = roundFlux u (Real.exp t) := by
  unfold normalFlux roundFlux
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro θ _
  change logPullback u (t, θ) * dx (logPullback u) (t, θ) =
    Real.exp t * roundFluxDensity u (Real.exp t) θ
  rw [dx_logPullback hu]
  unfold logPullback logPolar roundFluxDensity
  ring

/-- The inner-circle term vanishes because u is genuinely smooth at the origin. -/
theorem tendsto_normalFlux_logPullback_atBot {u : Plane → ℝ} (hu : ContDiff ℝ 2 u) :
    Tendsto (fun t => normalFlux (logPullback u) (2 * Real.pi) t) atBot (𝓝 0) := by
  have h := ((continuous_roundFlux hu).tendsto 0).comp Real.tendsto_exp_atBot
  simpa only [roundFlux_zero,
    normalFlux_logPullback_eq_roundFlux (hu.differentiable (by norm_num))] using h

end ArithCoh.Archimedean.WentworthCollar
end
