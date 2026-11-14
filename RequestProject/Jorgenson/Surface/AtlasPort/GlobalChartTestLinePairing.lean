module

public import RequestProject.Jorgenson.Surface.AtlasPort.SupportedDensityPartition
public import RequestProject.Jorgenson.Surface.AtlasPort.GlobalChartTestCoefficients
public import RequestProject.Jorgenson.Surface.AtlasPort.IntegratedLinePairing

/-! New actual supported receiving-test pairing, 2026-10-10.
The global integrated Hermitian pairing collapses to the actual receiving
chart by its transition Jacobian and the original finite partition sum.
Fresh Lean validation is required. -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set MeasureTheory Filter

open scoped ContDiff Distributions

namespace ArithCoh.Archimedean.AtlasPort

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


/-- Literal single-chart formula for the actual integrated pairing against
a supported receiving section. This is not an orthogonal-projection claim. -/
theorem complexFibreIntegratedLinePairing_supportedChartTest
    (P : ComplexFibreFiniteFramePartition 𝔛)
    (A : ComplexFibreSmoothAreaDensity 𝔛)
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤)
    (j : 𝔛.ι)
    (u : 𝓓(complexFibreLineFrameTarget 𝔛 j, ℂ)) :
    complexFibreIntegratedLinePairing 𝔛 P A H f
      (complexFibreGlobalChartTestSection 𝔛 j u) =
        ∫ z : ℂ, (A.weight j z * H.weight j z : ℝ) *
          star (complexFibreOriginalLineCoefficient 𝔛 f j z) * u z := by
  classical
  let g := complexFibreGlobalChartTestSection 𝔛 j u
  let ρ := complexFibreLineScalarPairingDensity 𝔛 A H f g
  have hzero : ∀ i z, z ∉ (complexFibreLineFrameChart 𝔛 i).target → ρ i z = 0 := by
    intro i z hz
    simp only [ρ, complexFibreLineScalarPairingDensity, complexFibreOriginalLineCoefficient,
      dif_neg hz, star_zero, mul_zero]
  have hrecv : ∀ i z, z ∈ (complexFibreLineFrameChart 𝔛 i).target →
      (complexFibreLineFrameChart 𝔛 i).symm z ∉
        (complexFibreLineFrameChart 𝔛 j).source → ρ i z = 0 := by
    intro i z hi hj
    dsimp only [ρ, complexFibreLineScalarPairingDensity, g]
    rw [complexFibreOriginalLineCoefficient_globalChartTest]
    unfold complexFibreChartTestCoefficient
    rw [complexFibreLineFrameCoefficient_eq_zero_off_overlap 𝔛 i j z
      (fun h => hj h.2), zero_mul, mul_zero]
  have htransport : ∀ i z, z ∈ ((complexFibreLineFrameChart 𝔛 i).symm.trans
        (complexFibreLineFrameChart 𝔛 j)).source →
      ρ i z = (Complex.normSq (deriv ((complexFibreLineFrameChart 𝔛 i).symm.trans
        (complexFibreLineFrameChart 𝔛 j)) z) : ℂ) *
        ρ j (((complexFibreLineFrameChart 𝔛 i).symm.trans
          (complexFibreLineFrameChart 𝔛 j)) z) :=
    fun i z hz => complexFibreLineScalarPairingDensity_transition 𝔛 A H f g i j hz
  have hint : ∀ i : P.frames, Integrable (fun z : ℂ =>
      (complexFibrePartitionChartWeight 𝔛 P i z : ℂ) * ρ i.val z) := by
    intro i
    simpa only [complexFibreSupportedLinePairingDensity, ρ,
      complexFibreLineScalarPairingDensity, Complex.real_smul] using
      complexFibreSupportedLinePairingDensity_integrable 𝔛 P A H f g i
  have h := complexFibreSupportedDensity_partition_integral 𝔛 P j ρ
    hzero hrecv htransport hint
  calc
    _ = ∫ z : ℂ, ρ j z := by
      simpa only [complexFibreIntegratedLinePairing, complexFibreSupportedLinePairingDensity,
        ρ, complexFibreLineScalarPairingDensity, Complex.real_smul, g] using h
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun z => by
        dsimp only [ρ, complexFibreLineScalarPairingDensity, g]
        rw [complexFibreOriginalLineCoefficient_supportedChartTest_self]

end ArithCoh.Archimedean.AtlasPort