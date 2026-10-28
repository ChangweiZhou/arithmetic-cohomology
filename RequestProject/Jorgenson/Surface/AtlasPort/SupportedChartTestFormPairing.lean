module

public import RequestProject.Jorgenson.Surface.AtlasPort.SupportedDensityPartition
public import RequestProject.Jorgenson.Surface.AtlasPort.GlobalChartTestCoefficients
public import RequestProject.Jorgenson.Surface.AtlasPort.IntegratedFormCompletion

/-! New actual supported receiving-test form pairing, 2026-10-10.
The original integrated dbar pairing collapses to its genuine H-weighted
receiving chart integral. Compact receiving support proves that the global
derivative vanishes off that chart. Fresh Lean validation is required. -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set MeasureTheory Filter

open scoped ContDiff Distributions

namespace ArithCoh.Archimedean.AtlasPort

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


/-- Single-chart formula for the genuine integrated dbar form pairing. -/
theorem complexFibreIntegratedFormPairing_globalChartTestSection_dbar
    (P : ComplexFibreFiniteFramePartition 𝔛)
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤)
    (j : 𝔛.ι)
    (u : 𝓓(complexFibreLineFrameTarget 𝔛 j, ℂ)) :
    complexFibreIntegratedFormPairing 𝔛 P H
      (complexFibreOpenLineDbar 𝔛 ⊤ f)
      (complexFibreOpenLineDbar 𝔛 ⊤
        (complexFibreGlobalChartTestSection 𝔛 j u)) =
      ∫ z : ℂ, (H.weight j z : ℂ) *
        star (complexFibreOriginalLineDbarCoefficient 𝔛 f j z) *
        chartDbar (complexFibreLineFrameTarget 𝔛 j) u z := by
  classical
  let g := complexFibreGlobalChartTestSection 𝔛 j u
  let ρ := complexFibreLineDbarPairingDensity 𝔛 H f g
  have hzero : ∀ i z, z ∉ (complexFibreLineFrameChart 𝔛 i).target → ρ i z = 0 := by
    intro i z hz
    simp only [ρ, complexFibreLineDbarPairingDensity, complexFibreOriginalLineDbarCoefficient,
      dif_neg hz, star_zero, mul_zero]
  have hrecv : ∀ i z, z ∈ (complexFibreLineFrameChart 𝔛 i).target →
      (complexFibreLineFrameChart 𝔛 i).symm z ∉
        (complexFibreLineFrameChart 𝔛 j).source → ρ i z = 0 := by
    intro i z hi hj
    dsimp only [ρ, complexFibreLineDbarPairingDensity, g]
    rw [complexFibreOriginalLineDbarCoefficient_globalChartTest_zero_off 𝔛 j i u hi hj,
      mul_zero]
  have htransport : ∀ i z, z ∈ ((complexFibreLineFrameChart 𝔛 i).symm.trans
        (complexFibreLineFrameChart 𝔛 j)).source →
      ρ i z = (Complex.normSq (deriv ((complexFibreLineFrameChart 𝔛 i).symm.trans
        (complexFibreLineFrameChart 𝔛 j)) z) : ℂ) *
        ρ j (((complexFibreLineFrameChart 𝔛 i).symm.trans
          (complexFibreLineFrameChart 𝔛 j)) z) :=
    fun i z hz => complexFibreLineDbarPairingDensity_transition 𝔛 H f g i j hz
  have hint : ∀ i : P.frames, Integrable (fun z : ℂ =>
      (complexFibrePartitionChartWeight 𝔛 P i z : ℂ) * ρ i.val z) := by
    intro i
    simpa only [complexFibreSupportedFormPairingDensity, complexFibreOriginalFormCoefficient_dbar,
      ρ, complexFibreLineDbarPairingDensity, Complex.star_def] using
      complexFibreSupportedFormPairingDensity_integrable 𝔛 P H
        (complexFibreOpenLineDbar 𝔛 ⊤ f)
        (complexFibreOpenLineDbar 𝔛 ⊤ g) i
  have h := complexFibreSupportedDensity_partition_integral 𝔛 P j ρ
    hzero hrecv htransport hint
  calc
    _ = ∫ z : ℂ, ρ j z := by
      simpa only [complexFibreIntegratedFormPairing, complexFibreSupportedFormPairingDensity,
        complexFibreOriginalFormCoefficient_dbar, ρ, complexFibreLineDbarPairingDensity,
        Complex.star_def, g] using h
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun z => by
        dsimp only [ρ, complexFibreLineDbarPairingDensity, g]
        rw [complexFibreOriginalLineDbarCoefficient_globalChartTest_self]

end ArithCoh.Archimedean.AtlasPort