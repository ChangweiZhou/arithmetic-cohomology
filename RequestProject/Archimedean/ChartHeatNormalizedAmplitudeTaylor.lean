module

public import RequestProject.Archimedean.ChartHeatMetricBounds
public import RequestProject.Archimedean.ChartHeatMetricTaylor
public import RequestProject.Archimedean.ChartHeatNormalizedAmplitudeBounds

/-! Cubic amplitude error constructed from actual metric derivatives. -/

@[expose] public noncomputable section

open TopologicalSpace Set Metric
open scoped ContDiff

namespace ArithCoh.Archimedean

def chartHeatNormalizedAmplitude (A H : ℂ → ℝ)
    (x : ℂ) (v : ℝ) (r : ℂ) (δ : ℝ) : ℂ :=
  (((A (x + δ • r) - A x : ℝ) : ℂ) *
      ((-1 + A x * (1 - v) * ‖r‖ ^ 2 : ℝ) : ℂ) +
    (δ : ℂ) * (A x : ℂ) * chartHeatLogMetricDerivative H (x + δ • r) * r)

theorem chartHeatNormalizedDiagonalNumerator_eq_amplitude (A H : ℂ → ℝ)
    (x : ℂ) (v : ℝ) (r : ℂ) (δ : ℝ) :
    chartHeatNormalizedDiagonalNumerator A H x v r δ =
      chartHeatNormalizedAmplitude A H x v r δ *
        (chartHeatNormalizedDiagonalExponential (A x) (A (x + δ • r)) v r : ℂ) := rfl

theorem chartHeatNormalizedPrincipalFactor_le {a M v : ℝ}
    (hM : 1 ≤ M) (ha : |a| ≤ M) (hv : v ∈ Icc (0 : ℝ) 1) (r : ℂ) :
    |-1 + a * (1 - v) * ‖r‖ ^ 2| ≤ M * (1 + ‖r‖) ^ 2 := by
  have hM0 : 0 ≤ M := by linarith
  have hr : 0 ≤ ‖r‖ := norm_nonneg r
  have huv : |1 - v| ≤ 1 := by
    rw [abs_of_nonneg (by linarith [hv.2])]
    linarith [hv.1]
  calc
    _ ≤ |(-1 : ℝ)| + |a * (1 - v) * ‖r‖ ^ 2| := abs_add_le _ _
    _ = 1 + |a| * |1 - v| * ‖r‖ ^ 2 := by
      rw [abs_neg, abs_one, abs_mul, abs_mul, abs_pow, abs_of_nonneg hr]
    _ ≤ 1 + M * 1 * ‖r‖ ^ 2 := by gcongr
    _ ≤ _ := by nlinarith [mul_nonneg hM0 hr]

theorem exists_chartHeatNormalizedAmplitudeTaylorBound {Ω : Opens ℂ} {A H : ℂ → ℝ}
    (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
    (hHpos : ∀ z ∈ Ω, 0 < H z) {z₀ : ℂ} {R : ℝ}
    (hKΩ : closedBall z₀ R ⊆ Ω) :
    ∃ C ≥ 0, ∀ x ∈ closedBall z₀ R, ∀ v ∈ Icc (0 : ℝ) 1, ∀ r : ℂ, ∀ δ : ℝ,
      x + δ • r ∈ closedBall z₀ R →
      ‖chartHeatNormalizedAmplitude A H x v r δ -
        (δ : ℂ) * chartHeatNormalizedAmplitudeLinearJet A H x v r -
        (δ : ℂ) ^ 2 * chartHeatNormalizedAmplitudeQuadraticJet A H x v r‖ ≤
          C * |δ| ^ 3 * (1 + ‖r‖) ^ 5 := by
  have hD : ContDiffOn ℝ ∞ (chartHeatLogMetricDerivative H) Ω := by
    intro x hx
    exact (contDiffAt_chartHeatLogMetricDerivative
      (hH.contDiffAt (Ω.isOpen.mem_nhds hx)) (hHpos x hx).ne').contDiffWithinAt
  obtain ⟨CA, hCA, hTA⟩ := exists_chartHeatSecondOrderTaylorBound hA hKΩ
  obtain ⟨CD, hCD, hTD⟩ := exists_chartHeatFirstOrderTaylorBound hD hKΩ
  obtain ⟨M, hM, hMb⟩ := exists_chartHeatMetricJetBounds hA hH hHpos hKΩ
  have hM0 : 0 ≤ M := by linarith
  refine ⟨M * (CA + CD), by positivity, ?_⟩
  intro x hx v hv r δ hy
  let y := x + δ • r
  let p := 1 + ‖r‖
  let P := -1 + A x * (1 - v) * ‖r‖ ^ 2
  let RA := A y - A x - fderiv ℝ A x (δ • r) -
    (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ A) x (δ • r) (δ • r)
  let RD := chartHeatLogMetricDerivative H y - chartHeatLogMetricDerivative H x -
    fderiv ℝ (chartHeatLogMetricDerivative H) x (δ • r)
  have hRA : |RA| ≤ CA * (|δ| * ‖r‖) ^ 3 := by
    simpa only [RA, y, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, smul_eq_mul] using
      hTA x hx (x + δ • r) hy
  have hRD : ‖RD‖ ≤ CD * (|δ| * ‖r‖) ^ 2 := by
    simpa only [RD, y, add_sub_cancel_left, norm_smul, Real.norm_eq_abs] using
      hTD x hx (x + δ • r) hy
  have hAx : |A x| ≤ M := (hMb x hx).1
  have hP : |P| ≤ M * p ^ 2 := chartHeatNormalizedPrincipalFactor_le hM hAx hv r
  have hp : 1 ≤ p := by dsimp [p]; linarith [norm_nonneg r]
  have hrp : ‖r‖ ≤ p := by dsimp [p]; linarith
  have hr3p5 : ‖r‖ ^ 3 ≤ p ^ 5 :=
    (pow_le_pow_left₀ (norm_nonneg r) hrp 3).trans (pow_le_pow_right₀ hp (by decide))
  have hr3p2 : ‖r‖ ^ 3 * p ^ 2 ≤ p ^ 5 := by
    calc
      _ ≤ p ^ 3 * p ^ 2 := by gcongr
      _ = _ := by ring
  have hDAδ : fderiv ℝ A x (δ • r) = δ * fderiv ℝ A x r := by
    simpa only [smul_eq_mul] using (fderiv ℝ A x).map_smul δ r
  have hDDAδ : fderiv ℝ (fderiv ℝ A) x (δ • r) (δ • r) =
      δ ^ 2 * fderiv ℝ (fderiv ℝ A) x r r := by
    rw [(fderiv ℝ (fderiv ℝ A) x).map_smul δ r,
      ContinuousLinearMap.smul_apply, (fderiv ℝ (fderiv ℝ A) x r).map_smul δ r]
    simp only [smul_eq_mul]
    ring
  have hDδ : fderiv ℝ (chartHeatLogMetricDerivative H) x (δ • r) =
      (δ : ℂ) * fderiv ℝ (chartHeatLogMetricDerivative H) x r := by
    simpa only [Complex.real_smul] using
      (fderiv ℝ (chartHeatLogMetricDerivative H) x).map_smul δ r
  have hid : chartHeatNormalizedAmplitude A H x v r δ -
        (δ : ℂ) * chartHeatNormalizedAmplitudeLinearJet A H x v r -
        (δ : ℂ) ^ 2 * chartHeatNormalizedAmplitudeQuadraticJet A H x v r =
      (RA : ℂ) * (P : ℂ) + (δ : ℂ) * (A x : ℂ) * RD * r := by
    unfold chartHeatNormalizedAmplitude chartHeatNormalizedAmplitudeLinearJet
      chartHeatNormalizedAmplitudeQuadraticJet
    dsimp only [RA, RD, P, y]
    rw [hDAδ, hDDAδ, hDδ]
    push_cast
    ring
  rw [hid]
  calc
    _ ≤ |RA| * |P| + |δ| * |A x| * ‖RD‖ * ‖r‖ := by
      simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs] using norm_add_le
        ((RA : ℂ) * (P : ℂ)) ((δ : ℂ) * (A x : ℂ) * RD * r)
    _ ≤ (CA * (|δ| * ‖r‖) ^ 3) * (M * p ^ 2) +
        |δ| * M * (CD * (|δ| * ‖r‖) ^ 2) * ‖r‖ := by gcongr
    _ = M * (CA * (‖r‖ ^ 3 * p ^ 2) + CD * ‖r‖ ^ 3) * |δ| ^ 3 := by ring
    _ ≤ M * (CA * p ^ 5 + CD * p ^ 5) * |δ| ^ 3 := by gcongr
    _ = _ := by ring

end ArithCoh.Archimedean
