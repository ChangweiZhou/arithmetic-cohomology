module

public import RequestProject.Jorgenson.Surface.AtlasPort.GlobalChartTestLinePairing
public import RequestProject.Jorgenson.Surface.AtlasPort.SupportedChartTestFormPairing
public import RequestProject.Archimedean.ChartSupportedCoefficientTest

/-! New actual localization of a global smooth test for a receiving column.
A larger real cutoff equals one on an open neighborhood of the column's
support. Its actual first derivative terms vanish there by eventual equality,
so both genuine original pairings equal the compact chart test pairings.
Fresh Lean validation is required. -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set MeasureTheory Filter

open scoped ContDiff Distributions Topology

namespace ArithCoh.Archimedean.AtlasPort

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


theorem complexFibreOriginalLineCoefficient_contDiffOn
    (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤)
    (j : 𝔛.ι) :
    ContDiffOn ℝ ∞ (complexFibreOriginalLineCoefficient 𝔛 f j)
      (complexFibreLineFrameChart 𝔛 j).target := by
  have h := (complexFibreOpenLineZeroRepresentative_spec 𝔛 ⊤ f j).1
  have h' := h.mono (fun z hz => ⟨hz, mem_univ _⟩)
  exact h'.congr (fun z hz =>
    complexFibreOriginalLineCoefficient_eq_representative 𝔛 f j hz)

theorem complexFibreOriginalLineDbarCoefficient_eq_localDbar
    (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤)
    (j : 𝔛.ι) {z : ℂ}
    (hz : z ∈ (complexFibreLineFrameChart 𝔛 j).target) :
    complexFibreOriginalLineDbarCoefficient 𝔛 f j z =
      localDbar (complexFibreOriginalLineCoefficient 𝔛 f j) z := by
  have he : complexFibreOriginalLineCoefficient 𝔛 f j =ᶠ[𝓝 z]
      complexFibreOpenLineZeroRepresentative 𝔛 ⊤ f j := by
    filter_upwards [(complexFibreLineFrameChart 𝔛 j).open_target.mem_nhds hz] with w hw
    exact complexFibreOriginalLineCoefficient_eq_representative 𝔛 f j hw
  rw [complexFibreOriginalLineDbarCoefficient_eq_representative 𝔛 f j hz]
  unfold localDbar
  rw [he.fderiv_eq]

/-- The actual smooth coefficient multiplied by a genuine compact cutoff. -/
def complexFibreLocalizedChartTest
    (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤)
    (j : 𝔛.ι)
    (ζ : 𝓓(complexFibreLineFrameTarget 𝔛 j, ℝ)) :
    𝓓(complexFibreLineFrameTarget 𝔛 j, ℂ) :=
  chartSupportedCoefficientTest ζ ζ.contDiff ζ.hasCompactSupport ζ.tsupport_subset
    (complexFibreOriginalLineCoefficient 𝔛 f j)
    (complexFibreOriginalLineCoefficient_contDiffOn 𝔛 f j)

/-- Neighborhood-one of ζ removes its derivative on the supported column. -/
theorem complexFibreLocalizedChartTest_dbar_eq
    (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤)
    (j : 𝔛.ι)
    (ζ : 𝓓(complexFibreLineFrameTarget 𝔛 j, ℝ)) {z : ℂ}
    (hz : z ∈ (complexFibreLineFrameChart 𝔛 j).target)
    (hζ : (ζ : ℂ → ℝ) =ᶠ[𝓝 z] fun _ => 1) :
    chartDbar (complexFibreLineFrameTarget 𝔛 j)
      (complexFibreLocalizedChartTest 𝔛 f j ζ) z =
        complexFibreOriginalLineDbarCoefficient 𝔛 f j z := by
  have he : (complexFibreLocalizedChartTest 𝔛 f j ζ : ℂ → ℂ) =ᶠ[𝓝 z]
      complexFibreOriginalLineCoefficient 𝔛 f j := by
    filter_upwards [hζ] with w hw
    change ζ w • complexFibreOriginalLineCoefficient 𝔛 f j w = _
    rw [hw, one_smul]
  rw [chartDbar_apply, complexFibreOriginalLineDbarCoefficient_eq_localDbar 𝔛 f j hz]
  unfold localDbar
  rw [he.fderiv_eq]

theorem complexFibreIntegratedLinePairing_globalChartTest_localized
    (P : ComplexFibreFiniteFramePartition 𝔛)
    (A : ComplexFibreSmoothAreaDensity 𝔛)
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤)
    (j : 𝔛.ι)
    (u : 𝓓(complexFibreLineFrameTarget 𝔛 j, ℂ))
    (ζ : 𝓓(complexFibreLineFrameTarget 𝔛 j, ℝ))
    (hζ : ∀ z ∈ tsupport u, (ζ : ℂ → ℝ) =ᶠ[𝓝 z] fun _ => 1) :
    complexFibreIntegratedLinePairing 𝔛 P A H f
      (complexFibreGlobalChartTestSection 𝔛 j u) =
      ∫ z : ℂ, (A.weight j z * H.weight j z : ℝ) *
        star (complexFibreLocalizedChartTest 𝔛 f j ζ z) * u z := by
  rw [complexFibreIntegratedLinePairing_supportedChartTest]
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by
    dsimp only
    by_cases hz : z ∈ tsupport u
    · have he : ζ z = 1 := (hζ z hz).eq_of_nhds
      change _ = _ * star (ζ z • complexFibreOriginalLineCoefficient 𝔛 f j z) * _
      rw [he, one_smul]
    · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero, mul_zero]

theorem complexFibreIntegratedFormPairing_globalChartTest_localized
    (P : ComplexFibreFiniteFramePartition 𝔛)
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤)
    (j : 𝔛.ι)
    (u : 𝓓(complexFibreLineFrameTarget 𝔛 j, ℂ))
    (ζ : 𝓓(complexFibreLineFrameTarget 𝔛 j, ℝ))
    (hζ : ∀ z ∈ tsupport u, (ζ : ℂ → ℝ) =ᶠ[𝓝 z] fun _ => 1) :
    complexFibreIntegratedFormPairing 𝔛 P H
      (complexFibreOpenLineDbar 𝔛 ⊤ f)
      (complexFibreOpenLineDbar 𝔛 ⊤
        (complexFibreGlobalChartTestSection 𝔛 j u)) =
      ∫ z : ℂ, (H.weight j z : ℂ) *
        star (chartDbar (complexFibreLineFrameTarget 𝔛 j)
          (complexFibreLocalizedChartTest 𝔛 f j ζ) z) *
        chartDbar (complexFibreLineFrameTarget 𝔛 j) u z := by
  rw [complexFibreIntegratedFormPairing_globalChartTestSection_dbar]
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by
    dsimp only
    by_cases hz : z ∈ tsupport u
    · rw [complexFibreLocalizedChartTest_dbar_eq 𝔛 f j ζ
        (u.tsupport_subset hz) (hζ z hz)]
    · have hd : chartDbar (complexFibreLineFrameTarget 𝔛 j) u z = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h => hz (chartDbar_support _ u h))
      rw [hd, mul_zero, mul_zero]

end ArithCoh.Archimedean.AtlasPort