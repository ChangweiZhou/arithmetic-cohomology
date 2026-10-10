module

public import RequestProject.Archimedean.ChartHeatSecondDensityRescaling
public import RequestProject.Archimedean.ChartHeatDiagonalIntegralRescaling

/-! Exact four-variable Haar rescaling of the original right-associated
second correction. These are integral identities; full product absolute
integrability is proved separately before invoking Fubini. -/

@[expose] public noncomputable section

open TopologicalSpace Set Metric MeasureTheory
open scoped ContDiff

namespace ArithCoh.Archimedean

theorem chartHeatSecond_timeIntegral_rescale (f : ℝ → ℂ) {t s : ℝ}
    (ht : 0 < t) (hs : 0 < s) :
    (∫ r in Ioo 0 (t*s), f r) = t • ∫ v in Ioo 0 s, f (t*v) := by
  have h := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := s) f t
  simpa only [mul_zero, intervalIntegral.integral_of_le hs.le,
    intervalIntegral.integral_of_le (mul_pos ht hs).le, integral_Ioc_eq_integral_Ioo] using h.symm

theorem chartHeatSecond_spaceTimeIntegral_rescale (f : ℝ → ℝ → ℂ → ℂ → ℂ)
    {ε : ℝ} (hε : 0 < ε) (x : ℂ) :
    (∫ s in Ioo (0 : ℝ) (ε ^ 2), ∫ r in Ioo (0 : ℝ) s, ∫ z : ℂ, ∫ y : ℂ, f s r z y) =
      ∫ s in Ioo (0 : ℝ) 1, ∫ r in Ioo (0 : ℝ) s, ∫ p : ℂ, ∫ q : ℂ,
        ε ^ 8 • f (ε ^ 2*s) (ε ^ 2*r) (x + ε • p) (x + ε • q) := by
  have ht : 0 < ε ^ 2 := sq_pos_of_pos hε
  rw [chartHeatDiagonal_timeIntegral_rescale _ ht, ← integral_smul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  dsimp only
  rw [chartHeatSecond_timeIntegral_rescale _ ht hs.1, smul_smul, ← integral_smul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro r hr
  dsimp only
  rw [chartHeatDiagonal_planeIntegral_rescale _ hε x, smul_smul, ← integral_smul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun p => by
    dsimp only
    rw [chartHeatDiagonal_planeIntegral_rescale _ hε x, smul_smul, ← integral_smul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun q => by
      congr 1
      ring

def chartHeatCutoffSecondDiagonalCorrection (A H : ℂ → ℝ)
    (γ : ℝ → ℝ → ℂ → ℂ → ℂ) (t : ℝ) (x : ℂ) : ℂ :=
  ∫ s in Ioo 0 t, ∫ r in Ioo 0 s, ∫ z : ℂ, ∫ y : ℂ,
    γ s r z y * chartHeatSecondDiagonalDensity A H (t-s) (s-r) r x z y

theorem chartHeatCutoffSecondDiagonalCorrection_eq_normalized
    {Ω : Opens ℂ} {A H : ℂ → ℝ} (hH : ContDiffOn ℝ ∞ H Ω)
    (hApos : ∀ z ∈ Ω, 0 < A z) (hHpos : ∀ z ∈ Ω, 0 < H z)
    {z₀ : ℂ} {R : ℝ} (hKΩ : closedBall z₀ R ⊆ Ω)
    {x : ℂ} (hx : x ∈ closedBall z₀ R) {ε : ℝ} (hε : 0 < ε)
    (γ : ℝ → ℝ → ℂ → ℂ → ℂ)
    (hsupport : ∀ s ∈ Ioo (0 : ℝ) (ε ^ 2), ∀ r ∈ Ioo (0 : ℝ) s,
      ∀ z y : ℂ, γ s r z y ≠ 0 → z ∈ closedBall z₀ R ∧ y ∈ closedBall z₀ R) :
    chartHeatCutoffSecondDiagonalCorrection A H γ (ε ^ 2) x =
      ∫ s in Ioo (0 : ℝ) 1, ∫ r in Ioo (0 : ℝ) s, ∫ p : ℂ, ∫ q : ℂ,
        γ (ε ^ 2*s) (ε ^ 2*r) (x + ε • p) (x + ε • q) *
          chartHeatSecondRescaledMetricDensity A H x ε (1-s) (s-r) r p q := by
  unfold chartHeatCutoffSecondDiagonalCorrection
  rw [chartHeatSecond_spaceTimeIntegral_rescale _ hε x]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  apply setIntegral_congr_fun measurableSet_Ioo
  intro r hr
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun p => by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun q => by
      dsimp only
      have ht : ε ^ 2 - ε ^ 2*s = ε ^ 2*(1-s) := by ring
      have hv : ε ^ 2*s - ε ^ 2*r = ε ^ 2*(s-r) := by ring
      rw [ht,hv]
      by_cases hg : γ (ε ^ 2*s) (ε ^ 2*r) (x + ε • p) (x + ε • q) = 0
      · simp only [hg,zero_mul,smul_zero]
      · have htpos : 0 < ε ^ 2 := sq_pos_of_pos hε
        have hs' : ε ^ 2*s ∈ Ioo (0 : ℝ) (ε ^ 2) :=
          ⟨mul_pos htpos hs.1, by simpa only [mul_one] using mul_lt_mul_of_pos_left hs.2 htpos⟩
        have hr' : ε ^ 2*r ∈ Ioo (0 : ℝ) (ε ^ 2*s) :=
          ⟨mul_pos htpos hr.1, mul_lt_mul_of_pos_left hr.2 htpos⟩
        obtain ⟨hp,hq⟩ := hsupport (ε ^ 2*s) hs' (ε ^ 2*r) hr' (x + ε • p) (x + ε • q) hg
        have hj := chartHeatSecondDiagonalDensity_rescaled_jacobian hε
          (sub_pos.mpr hs.2) (sub_pos.mpr hr.2) hr.1 x p q
          (hApos x (hKΩ hx)) (hHpos x (hKΩ hx))
          (hApos _ (hKΩ hp)) (hHpos _ (hKΩ hp))
          (hApos _ (hKΩ hq)) (hHpos _ (hKΩ hq))
          (hH.contDiffAt (Ω.isOpen.mem_nhds (hKΩ hp)))
          (hH.contDiffAt (Ω.isOpen.mem_nhds (hKΩ hq)))
        calc
          _ = γ (ε ^ 2*s) (ε ^ 2*r) (x + ε • p) (x + ε • q) *
              (ε ^ 8 • chartHeatSecondDiagonalDensity A H (ε ^ 2*(1-s)) (ε ^ 2*(s-r))
                (ε ^ 2*r) x (x + ε • p) (x + ε • q)) := by
            simp only [Complex.real_smul]
            ring
          _ = _ := by rw [hj]

end ArithCoh.Archimedean
