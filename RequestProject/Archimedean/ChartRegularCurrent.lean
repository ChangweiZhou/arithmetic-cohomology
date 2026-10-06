module

public import RequestProject.Archimedean.ChartStokes

/-!
# Integration currents on a coordinate chart

A smooth compactly supported coefficient defines an actual continuous current
by integration. Its continuity is derived using the bounded-function norm and
the integral of the absolute value of the coefficient. The negative transpose
commutes with this regular-current map by the proved integration-by-parts law.
The factor `2i` is the independently derived coordinate wedge factor.
-/

@[expose] public noncomputable section

open TopologicalSpace MeasureTheory
open scoped Distributions BoundedContinuousFunction

namespace ArithCoh.Archimedean

theorem integrable_bounded_mul {t : ℂ → ℂ} (ht : Integrable t) (f : ℂ →ᵇ ℂ) :
    Integrable (fun z ↦ f z * t z) :=
  ht.bdd_mul f.continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall f.norm_coe_le_norm)

/-- Integration against an integrable coefficient, initially on bounded continuous functions. -/
def boundedRegularPairLM (t : ℂ → ℂ) (ht : Integrable t) : (ℂ →ᵇ ℂ) →ₗ[ℂ] ℂ where
  toFun f := ∫ z, f z * t z
  map_add' f g := by
    simp only [BoundedContinuousFunction.add_apply, add_mul]
    exact integral_add (integrable_bounded_mul ht f) (integrable_bounded_mul ht g)
  map_smul' c f := by
    simp only [BoundedContinuousFunction.smul_apply, smul_eq_mul, mul_assoc,
      integral_const_mul, RingHom.id_apply]

theorem norm_boundedRegularPairLM_le (t : ℂ → ℂ) (ht : Integrable t) (f : ℂ →ᵇ ℂ) :
    ‖boundedRegularPairLM t ht f‖ ≤ (∫ z, ‖t z‖) * ‖f‖ := by
  have h := norm_integral_le_of_norm_le (ht.norm.const_mul ‖f‖)
    (Filter.Eventually.of_forall (fun z ↦ show ‖f z * t z‖ ≤ ‖f‖ * ‖t z‖ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm z) (norm_nonneg _)))
  change ‖∫ z, f z * t z‖ ≤ _
  calc
    _ ≤ ∫ z, ‖f‖ * ‖t z‖ := h
    _ = (∫ z, ‖t z‖) * ‖f‖ := by
      rw [integral_const_mul]
      exact mul_comm _ _

def boundedRegularPairCLM (t : ℂ → ℂ) (ht : Integrable t) : (ℂ →ᵇ ℂ) →L[ℂ] ℂ :=
  (boundedRegularPairLM t ht).mkContinuous (∫ z, ‖t z‖)
    (norm_boundedRegularPairLM_le t ht)

variable {Ω : Opens ℂ}

/-- The integration current of the actual complementary form `t dz`. -/
def chartRegularCurrent (t : 𝓓(Ω, ℂ)) : ChartCurrent Ω :=
  (2 * Complex.I) •
    ((boundedRegularPairCLM t
      (t.contDiff.continuous.integrable_of_hasCompactSupport t.hasCompactSupport)).comp
      (TestFunction.toBoundedContinuousFunctionCLM ℂ))

@[simp] theorem chartRegularCurrent_apply (t f : 𝓓(Ω, ℂ)) :
    chartRegularCurrent t f = chartIntegrationPair f t := rfl

/-- Regular currents intertwine the actual smooth derivative and the continuous-dual transpose. -/
theorem chartCurrentDbar_regular (t : 𝓓(Ω, ℂ)) :
    chartCurrentDbar Ω (chartRegularCurrent t) = chartRegularCurrent (chartDbar Ω t) := by
  ext f
  simp only [chartCurrentDbar_apply, chartRegularCurrent_apply]
  exact (neg_eq_iff_add_eq_zero).2 (chartIntegrationPair_stokes f t)

theorem chartIntegrationPair_continuous_left (t : 𝓓(Ω, ℂ)) :
    Continuous (fun f : 𝓓(Ω, ℂ) ↦ chartIntegrationPair f t) :=
  (chartRegularCurrent t).continuous

theorem chartIntegrationPair_continuous_right (f : 𝓓(Ω, ℂ)) :
    Continuous (fun t : 𝓓(Ω, ℂ) ↦ chartIntegrationPair f t) := by
  have h := (chartRegularCurrent f).continuous
  simpa only [chartRegularCurrent_apply, chartIntegrationPair, mul_comm (f _)] using h

end ArithCoh.Archimedean
