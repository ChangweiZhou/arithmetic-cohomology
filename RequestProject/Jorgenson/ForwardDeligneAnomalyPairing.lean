module

public import RequestProject.Jorgenson.ForwardDelignePairingMetric

/-!
# Deligne §1.5 / §11.2: the change-of-metric (anomaly) formula for the pairing metric

In the chart model of `ForwardDelignePairingMetric` (P¹ in its affine chart, metrics flat
outside a compact set, sections with degree-zero divisors avoiding `∞`), the log squared
length of a metrized section is `u = κ + φ + Σ nₐ log|z−a|²`. Changing the metric on the
line bundle `L` by `‖·‖ ↦ ‖·‖ e^{κ' + f}` (`f` a test function, `κ'` a constant) changes the
log squared length of every section by `κ' + f`, i.e. `u ↦ metricChange κ' f + u` with
`metricChange κ' f` the divisor-free datum `κ' + f`.

**First Chern form.** With Deligne's convention `c¹(L,‖·‖) = (1/2πi)d'd'' log‖ℓ‖² + [div ℓ]`
and `(1/2πi)d'd''u = −(1/4π)Δφ dx dy − Σ nₐδₐ` (`poincareLelong_chart`), the point masses
cancel and the curvature form is the smooth density

  `c¹(u) = −(1/4π) Δφ dx dy`         (`c1Density`),

independent of the section (`c1Density_metricChange_add` — it only depends on `φ`), of total
mass `0 = deg` (`integral_c1Density`, degrees are zero in this model).

## Proved (all from the single analytic input `LogPointCharge`, as in the base file)

* `delignePairingLog_metricChange_left`: changing the metric on `L` by `e^{κ'+f}`,
  `log‖⟨ℓ,m⟩‖' = log‖⟨ℓ,m⟩‖ + ∫ f · c¹(M)`.
* `delignePairingLog_metricChange_right`: changing the metric on `M` by `e^{κ'+g}`,
  `log‖⟨ℓ,m⟩‖' = log‖⟨ℓ,m⟩‖ + ∫ g · c¹(L)`.
* `delignePairingLog_metricChange_both`: changing both,
  `Δ log‖⟨ℓ,m⟩‖ = ∫ f · c¹(M, new) + ∫ g · c¹(L, old)` — Deligne's anomaly formula for (1.5.1).
* `delignePairingLog_metricChange_diag`: for `⟨L,L⟩` (the shape of `⟨ω,ω⟩`),
  `Δ log‖⟨ℓ,ℓ⟩‖ = ∫ f · (c¹(L,old) + c¹(L,new))` — the Bott–Chern form of the anomaly.
* `pairingAnomaly_eq_bilinear`: the same in fully expanded form,
  `∫ f(2c¹(L) + c¹(e^f))`, i.e. `2∫ f c¹(L) − (1/4π)∫ fΔf` (`= 2∫ f c¹(L) + (1/4π)∫|∇f|²`).
-/

@[expose] public noncomputable section

open Complex MeasureTheory TopologicalSpace
open scoped Distributions ContDiff
open ArithCoh.Archimedean

namespace ArithCoh.Jorgenson.DeligneSerre

namespace ChartLogNorm

variable {Ω : Opens ℂ}

/-- The change of metric `‖·‖ ↦ ‖·‖ e^{κ' + f}` as log-norm datum (no divisor). -/
def metricChange (κ' : ℂ) (f : 𝓓(Ω, ℂ)) : ChartLogNorm Ω where
  κ := κ'
  φ := f
  div := 0
  deg_zero := by simp

@[simp] theorem metricChange_φ (κ' : ℂ) (f : 𝓓(Ω, ℂ)) : (metricChange κ' f).φ = f := rfl
@[simp] theorem metricChange_div (κ' : ℂ) (f : 𝓓(Ω, ℂ)) : (metricChange κ' f).div = 0 := rfl

/-- The new log squared length is the old one plus `κ' + f`. -/
theorem eval_metricChange_add (κ' : ℂ) (f : 𝓓(Ω, ℂ)) (u : ChartLogNorm Ω) (z : ℂ) :
    (metricChange κ' f + u).eval z = κ' + f z + u.eval z := by
  rw [eval_add]
  simp [eval, metricChange]

/-- The first Chern form `c¹(L, ‖·‖) = (1/2πi)d'd''u + [div] = −(1/4π) Δφ` (density for
`dx dy`). -/
def c1Density (u : ChartLogNorm Ω) (z : ℂ) : ℂ :=
  -(1 / (4 * (Real.pi : ℂ))) * chartLaplacian Ω u.φ z

theorem c1Density_add (u v : ChartLogNorm Ω) (z : ℂ) :
    c1Density (u + v) z = c1Density u z + c1Density v z := by
  simp only [c1Density, add_φ, map_add]
  change _ * (chartLaplacian Ω u.φ z + chartLaplacian Ω v.φ z) = _
  ring

theorem c1Density_metricChange_add (κ' : ℂ) (f : 𝓓(Ω, ℂ)) (u : ChartLogNorm Ω) (z : ℂ) :
    c1Density (metricChange κ' f + u) z = c1Density (metricChange κ' f) z + c1Density u z :=
  c1Density_add _ _ z

/-- `∫ c¹(L) = 0 = deg L` in this degree-zero model. -/
theorem integral_c1Density (u : ChartLogNorm Ω) : (∫ z, c1Density u z) = 0 := by
  unfold c1Density
  rw [integral_const_mul, integral_chartLaplacian, mul_zero]

theorem divisorLogPairing_zero_right (D : ℂ →₀ ℤ) : divisorLogPairing D 0 = 0 := by
  simp [divisorLogPairing, onDivisor]

theorem divisorLogPairing_zero_left (E : ℂ →₀ ℤ) : divisorLogPairing 0 E = 0 := by
  simp [divisorLogPairing, onDivisor]

/-- `log‖⟨e^{κ'+f}, m⟩‖ = ∫ f c¹(M)`. -/
theorem delignePairingLog_metricChange (hPL : LogPointCharge Ω) (κ' : ℂ) (f : 𝓓(Ω, ℂ))
    (v : ChartLogNorm Ω) :
    delignePairingLog (metricChange κ' f) v = ∫ z, f z * c1Density v z := by
  rw [delignePairingLog_eq hPL, metricChange_φ, metricChange_div, divisorLogPairing_zero_right,
    add_zero, integral_chartLaplacian_mul_symm, ← integral_const_mul]
  congr 1; funext z
  simp only [c1Density]; ring

/-- **Anomaly, first variable.** `log‖⟨ℓ,m⟩‖_{L e^{κ'+f}} = log‖⟨ℓ,m⟩‖_L + ∫ f · c¹(M)`. -/
theorem delignePairingLog_metricChange_left (hPL : LogPointCharge Ω) (κ' : ℂ) (f : 𝓓(Ω, ℂ))
    (u v : ChartLogNorm Ω) :
    delignePairingLog (metricChange κ' f + u) v =
      delignePairingLog u v + ∫ z, f z * c1Density v z := by
  rw [delignePairingLog_add_left hPL, delignePairingLog_metricChange hPL]; ring

/-- **Anomaly, second variable.** `log‖⟨ℓ,m⟩‖_{M e^{κ'+g}} = log‖⟨ℓ,m⟩‖_M + ∫ g · c¹(L)`. -/
theorem delignePairingLog_metricChange_right (hPL : LogPointCharge Ω) (κ' : ℂ) (g : 𝓓(Ω, ℂ))
    (u v : ChartLogNorm Ω) :
    delignePairingLog u (metricChange κ' g + v) =
      delignePairingLog u v + ∫ z, g z * c1Density u z := by
  rw [delignePairingLog_symm hPL, delignePairingLog_metricChange_left hPL,
    delignePairingLog_symm hPL]

/-- **Anomaly, both variables.**
`Δ log‖⟨ℓ,m⟩‖ = ∫ f · c¹(M, new) + ∫ g · c¹(L, old)`. -/
theorem delignePairingLog_metricChange_both (hPL : LogPointCharge Ω) (κ κ' : ℂ)
    (f g : 𝓓(Ω, ℂ)) (u v : ChartLogNorm Ω) :
    delignePairingLog (metricChange κ f + u) (metricChange κ' g + v) =
      delignePairingLog u v + (∫ z, f z * c1Density (metricChange κ' g + v) z) +
        ∫ z, g z * c1Density u z := by
  rw [delignePairingLog_metricChange_left hPL, delignePairingLog_metricChange_right hPL]; ring

theorem integrable_test_mul_c1Density (f : 𝓓(Ω, ℂ)) (u : ChartLogNorm Ω) :
    Integrable (fun z => f z * c1Density u z) := by
  unfold c1Density
  exact (f.contDiff.continuous.mul (continuous_const.mul
    (chartLaplacian Ω u.φ).contDiff.continuous)).integrable_of_hasCompactSupport
    f.hasCompactSupport.mul_right

/-- **Anomaly for `⟨L, L⟩`** (the shape of `⟨ω,ω⟩`): changing the metric of `L` by
`e^{κ'+f}` changes `log‖⟨ℓ,ℓ⟩‖` by `∫ f · (c¹(L,old) + c¹(L,new))`. -/
theorem delignePairingLog_metricChange_diag (hPL : LogPointCharge Ω) (κ' : ℂ) (f : 𝓓(Ω, ℂ))
    (u : ChartLogNorm Ω) :
    delignePairingLog (metricChange κ' f + u) (metricChange κ' f + u) =
      delignePairingLog u u +
        ∫ z, f z * (c1Density u z + c1Density (metricChange κ' f + u) z) := by
  rw [delignePairingLog_metricChange_both hPL, add_assoc, ← integral_add
    (integrable_test_mul_c1Density _ _) (integrable_test_mul_c1Density _ _)]
  congr 1; congr 1; funext z; ring

/-- Expanded form: `Δ log‖⟨ℓ,ℓ⟩‖ = 2∫ f c¹(L) − (1/4π) ∫ f Δf`. -/
theorem pairingAnomaly_eq_bilinear (hPL : LogPointCharge Ω) (κ' : ℂ) (f : 𝓓(Ω, ℂ))
    (u : ChartLogNorm Ω) :
    delignePairingLog (metricChange κ' f + u) (metricChange κ' f + u) - delignePairingLog u u =
      2 * (∫ z, f z * c1Density u z) -
        (1 / (4 * (Real.pi : ℂ))) * ∫ z, f z * chartLaplacian Ω f z := by
  rw [delignePairingLog_metricChange_diag hPL, add_sub_cancel_left]
  have h1 := integrable_test_mul_c1Density f u
  have h2 := integrable_test_mul_c1Density f (metricChange κ' f)
  have hfun : (fun z => f z * (c1Density u z + c1Density (metricChange κ' f + u) z)) =
      fun z => 2 * (f z * c1Density u z) +
        f z * c1Density (metricChange κ' f) z := by
    funext z; rw [c1Density_metricChange_add]; ring
  rw [hfun, integral_add (h1.const_mul 2) h2, integral_const_mul]
  have h3 : (∫ z, f z * c1Density (metricChange κ' f) z) =
      -(1 / (4 * (Real.pi : ℂ))) * ∫ z, f z * chartLaplacian Ω f z := by
    rw [← integral_const_mul]; congr 1; funext z; simp only [c1Density, metricChange_φ]; ring
  rw [h3]; ring

end ChartLogNorm

end ArithCoh.Jorgenson.DeligneSerre
