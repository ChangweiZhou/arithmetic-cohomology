import RequestProject.Archimedean.ThetaFamily.MovingDivisorCauchyIdentity
import RequestProject.Archimedean.ChartWeightedDbarAdjointTest
import RequestProject.Archimedean.ChartComplementaryWirtingerCovariance

/-! The supported Cauchy identity with a coefficient holomorphic only on its
actual chart. The compact test is constructed before the global integral is used. -/
noncomputable section
open Set TopologicalSpace MeasureTheory
open scoped ContDiff Topology Distributions
namespace ArithCoh.Archimedean.ThetaFamily

variable {Ω : Opens ℂ} {f : ℂ → ℂ}

def movingDivisorMultiplierTest (hf : AnalyticOnNhd ℂ f Ω) (ρ : 𝓓(Ω, ℂ)) :
    𝓓(Ω, ℂ) :=
  chartSmoothMultiplierTest f
    ((hf.contDiffOn_of_completeSpace (n := ∞)).restrict_scalars ℝ) ρ

theorem movingDivisorMultiplierTest_dbar (hf : AnalyticOnNhd ℂ f Ω)
    (ρ : 𝓓(Ω, ℂ)) (z : ℂ) :
    localDbar (movingDivisorMultiplierTest hf ρ) z = chartDbar Ω ρ z * f z := by
  by_cases hz : z ∈ Ω
  · change localDbar (fun w => f w * ρ w) z = _
    rw [localDbar_mul ((hf z hz).differentiableAt.restrictScalars ℝ)
      (ρ.contDiff.differentiable (by simp) z),
      localDbar_of_hasDerivAt (hf z hz).differentiableAt.hasDerivAt]
    simp only [zero_mul, zero_add, chartDbar_apply, mul_comm]
  · have hρ : z ∉ tsupport ρ := fun h => hz (ρ.tsupport_subset h)
    have hψ : z ∉ tsupport (movingDivisorMultiplierTest hf ρ) :=
      fun h => hz ((movingDivisorMultiplierTest hf ρ).tsupport_subset h)
    simp only [chartDbar_apply, localDbar,
      fderiv_of_notMem_tsupport ℝ hρ, fderiv_of_notMem_tsupport ℝ hψ,
      map_zero, zero_mul]

theorem movingDivisor_multiplier_cauchy (hf : AnalyticOnNhd ℂ f Ω)
    (ρ : 𝓓(Ω, ℂ)) (q : ℂ) :
    (∫ z : ℂ, (z - q)⁻¹ * (chartDbar Ω ρ z * f z)) =
      -(Real.pi : ℂ) * (f q * ρ q) := by
  have h := movingDivisor_cauchy_identity
    (movingDivisorMultiplierTest hf ρ).hasCompactSupport
    ((movingDivisorMultiplierTest hf ρ).contDiff.of_le (by simp)) q
  calc
    _ = ∫ z : ℂ, (z - q)⁻¹ * localDbar (movingDivisorMultiplierTest hf ρ) z := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun z => by
        dsimp only
        rw [movingDivisorMultiplierTest_dbar])
    _ = _ := h

end ArithCoh.Archimedean.ThetaFamily
