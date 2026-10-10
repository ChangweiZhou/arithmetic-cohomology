module

public import RequestProject.Archimedean.ChartHeatDiagonalDensityNormalization
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Actual Haar changes of variables for the original weighted first
correction with its cutoff retained. These are integral identities;
absolute integrability and cutoff removal are separate analytic producers. -/

@[expose] public noncomputable section

open TopologicalSpace Set Metric MeasureTheory
open scoped ContDiff

namespace ArithCoh.Archimedean

/-- The exact planar Jacobian, including translation of the diagonal point. -/
theorem chartHeatDiagonal_planeIntegral_rescale (f : ℂ → ℂ) {r : ℝ}
    (hr : 0 < r) (x : ℂ) :
    (∫ z : ℂ, f z) = r ^ 2 • ∫ w : ℂ, f (x + r • w) := by
  have hs : (∫ w : ℂ, f (x + r • w)) = (r ^ 2)⁻¹ • ∫ z : ℂ, f z := by
    have h := Measure.integral_comp_smul_of_nonneg volume (fun z : ℂ => f (x + z)) r
      (hR := hr.le)
    simpa only [Complex.finrank_real_complex, integral_add_left_eq_self] using h
  rw [hs, smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 hr.ne'), one_smul]

/-- The open-time-interval substitution retains the original Volterra limits. -/
theorem chartHeatDiagonal_timeIntegral_rescale (f : ℝ → ℂ) {t : ℝ}
    (ht : 0 < t) :
    (∫ s in Ioo 0 t, f s) = t • ∫ v in Ioo (0 : ℝ) 1, f (t * v) := by
  have h := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) f t
  simpa only [mul_zero, mul_one, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo] using h.symm

/-- Both Jacobians for a spatial scale that may depend on normalized time. -/
theorem chartHeatDiagonal_spaceTimeIntegral_rescale (f : ℝ → ℂ → ℂ)
    {t : ℝ} (ht : 0 < t) (x : ℂ) (q : ℝ → ℝ)
    (hq : ∀ v ∈ Ioo (0 : ℝ) 1, 0 < q v) :
    (∫ s in Ioo 0 t, ∫ z : ℂ, f s z) =
      ∫ v in Ioo (0 : ℝ) 1, ∫ r : ℂ, (t * (q v) ^ 2) • f (t * v) (x + q v • r) := by
  rw [chartHeatDiagonal_timeIntegral_rescale _ ht, ← integral_smul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro v hv
  dsimp only
  rw [chartHeatDiagonal_planeIntegral_rescale _ (hq v hv) x, smul_smul, ← integral_smul]

/-- The original weighted first correction with an explicit chart cutoff. -/
def chartHeatCutoffFirstDiagonalCorrection (A H : ℂ → ℝ)
    (γ : ℝ → ℂ → ℂ) (t : ℝ) (x : ℂ) : ℂ :=
  ∫ s in Ioo 0 t, ∫ z : ℂ, γ s z * chartHeatFirstDiagonalDensity A H (t - s) s x z

/-- The actual cutoff integral is the endpoint-normalized numerator integral.
The cutoff is carried through both substitutions. Its support supplies every
metric nonvanishing hypothesis; no estimate is extended outside the chart. -/
theorem chartHeatCutoffFirstDiagonalCorrection_eq_normalized
    {Ω : Opens ℂ} {A H : ℂ → ℝ} (hH : ContDiffOn ℝ ∞ H Ω)
    (hApos : ∀ z ∈ Ω, 0 < A z) (hHpos : ∀ z ∈ Ω, 0 < H z)
    {z₀ : ℂ} {R : ℝ} (hKΩ : closedBall z₀ R ⊆ Ω)
    {x : ℂ} (hx : x ∈ closedBall z₀ R) {ε : ℝ} (hε : 0 < ε)
    (γ : ℝ → ℂ → ℂ)
    (hsupport : ∀ s ∈ Ioo (0 : ℝ) (ε ^ 2), ∀ z : ℂ,
      γ s z ≠ 0 → z ∈ closedBall z₀ R) :
    chartHeatCutoffFirstDiagonalCorrection A H γ (ε ^ 2) x =
      ∫ v in Ioo (0 : ℝ) 1, ∫ r : ℂ,
        γ (ε ^ 2 * v) (x + (ε * Real.sqrt (v * (1 - v))) • r) *
          ((((Real.pi ^ 2 * H x * ε ^ 2 * v)⁻¹ : ℝ) : ℂ) *
            chartHeatNormalizedDiagonalNumerator A H x v r
              (ε * Real.sqrt (v * (1 - v)))) := by
  unfold chartHeatCutoffFirstDiagonalCorrection
  rw [chartHeatDiagonal_spaceTimeIntegral_rescale _ (sq_pos_of_pos hε) x
    (fun v => ε * Real.sqrt (v * (1 - v)))
    (fun v hv => mul_pos hε (Real.sqrt_pos.mpr (mul_pos hv.1 (sub_pos.mpr hv.2))))]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro v hv
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun r => by
    let z := x + (ε * Real.sqrt (v * (1 - v))) • r
    have ht : ε ^ 2 - ε ^ 2 * v = ε ^ 2 * (1 - v) := by ring
    rw [ht]
    by_cases hγ : γ (ε ^ 2 * v) z = 0
    · change γ (ε ^ 2 * v) (x + (ε * Real.sqrt (v * (1 - v))) • r) = 0 at hγ
      simp only [hγ, zero_mul, smul_zero]
    · have hsv : ε ^ 2 * v ∈ Ioo (0 : ℝ) (ε ^ 2) :=
        ⟨mul_pos (sq_pos_of_pos hε) hv.1,
          by simpa only [mul_one] using mul_lt_mul_of_pos_left hv.2 (sq_pos_of_pos hε)⟩
      have hz := hsupport (ε ^ 2 * v) hsv z hγ
      have hj := chartHeatFirstDiagonalDensity_normalized_jacobian hε hv.1 hv.2
        (hH.contDiffAt (Ω.isOpen.mem_nhds (hKΩ hz)))
        (hApos x (hKΩ hx)) (hHpos x (hKΩ hx))
        (hApos z (hKΩ hz)) (hHpos z (hKΩ hz))
      calc
        _ = γ (ε ^ 2 * v) z *
            ((ε ^ 2 * (ε * Real.sqrt (v * (1 - v))) ^ 2) •
              chartHeatFirstDiagonalDensity A H (ε ^ 2 * (1 - v)) (ε ^ 2 * v) x z) := by
          dsimp only [z]
          simp only [Complex.real_smul]
          ring
        _ = _ := by rw [hj])

end ArithCoh.Archimedean
