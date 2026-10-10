module

public import RequestProject.Archimedean.ComplexFibreGlobalChartTestLinePairing
public import RequestProject.Archimedean.ComplexFibreSupportedChartTestFormPairing
public import RequestProject.Archimedean.ChartSupportedCoefficientTest

/-! New actual localization of a global smooth test for a receiving column.
A larger real cutoff equals one on an open neighborhood of the column's
support. Its actual first derivative terms vanish there by eventual equality,
so both genuine original pairings equal the compact chart test pairings.
Fresh Lean validation is required. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Distributions Topology

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance localizedChartTestPairingPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

theorem complexFibreOriginalLineCoefficient_contDiffOn
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤)
    (j : ComplexFibreLineFrameChartIndex C σ L) :
    ContDiffOn ℝ ∞ (complexFibreOriginalLineCoefficient C σ hSmooth L f j)
      (complexFibreLineFrameChart C σ hSmooth L j).target := by
  have h := (complexFibreOpenLineZeroRepresentative_spec C σ hSmooth L ⊤ f j).1
  have h' := h.mono (fun z hz => ⟨hz, mem_univ _⟩)
  exact h'.congr (fun z hz =>
    complexFibreOriginalLineCoefficient_eq_representative C σ hSmooth L f j hz)

theorem complexFibreOriginalLineDbarCoefficient_eq_localDbar
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤)
    (j : ComplexFibreLineFrameChartIndex C σ L) {z : ℂ}
    (hz : z ∈ (complexFibreLineFrameChart C σ hSmooth L j).target) :
    complexFibreOriginalLineDbarCoefficient C σ hSmooth L f j z =
      localDbar (complexFibreOriginalLineCoefficient C σ hSmooth L f j) z := by
  have he : complexFibreOriginalLineCoefficient C σ hSmooth L f j =ᶠ[𝓝 z]
      complexFibreOpenLineZeroRepresentative C σ hSmooth L ⊤ f j := by
    filter_upwards [(complexFibreLineFrameChart C σ hSmooth L j).open_target.mem_nhds hz] with w hw
    exact complexFibreOriginalLineCoefficient_eq_representative C σ hSmooth L f j hw
  rw [complexFibreOriginalLineDbarCoefficient_eq_representative C σ hSmooth L f j hz]
  unfold localDbar
  rw [he.fderiv_eq]

/-- The actual smooth coefficient multiplied by a genuine compact cutoff. -/
def complexFibreLocalizedChartTest
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤)
    (j : ComplexFibreLineFrameChartIndex C σ L)
    (ζ : 𝓓(complexFibreLineFrameTarget C σ hSmooth L j, ℝ)) :
    𝓓(complexFibreLineFrameTarget C σ hSmooth L j, ℂ) :=
  chartSupportedCoefficientTest ζ ζ.contDiff ζ.hasCompactSupport ζ.tsupport_subset
    (complexFibreOriginalLineCoefficient C σ hSmooth L f j)
    (complexFibreOriginalLineCoefficient_contDiffOn C σ hSmooth L f j)

/-- Neighborhood-one of ζ removes its derivative on the supported column. -/
theorem complexFibreLocalizedChartTest_dbar_eq
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤)
    (j : ComplexFibreLineFrameChartIndex C σ L)
    (ζ : 𝓓(complexFibreLineFrameTarget C σ hSmooth L j, ℝ)) {z : ℂ}
    (hz : z ∈ (complexFibreLineFrameChart C σ hSmooth L j).target)
    (hζ : (ζ : ℂ → ℝ) =ᶠ[𝓝 z] fun _ => 1) :
    chartDbar (complexFibreLineFrameTarget C σ hSmooth L j)
      (complexFibreLocalizedChartTest C σ hSmooth L f j ζ) z =
        complexFibreOriginalLineDbarCoefficient C σ hSmooth L f j z := by
  have he : (complexFibreLocalizedChartTest C σ hSmooth L f j ζ : ℂ → ℂ) =ᶠ[𝓝 z]
      complexFibreOriginalLineCoefficient C σ hSmooth L f j := by
    filter_upwards [hζ] with w hw
    change ζ w • complexFibreOriginalLineCoefficient C σ hSmooth L f j w = _
    rw [hw, one_smul]
  rw [chartDbar_apply, complexFibreOriginalLineDbarCoefficient_eq_localDbar C σ hSmooth L f j hz]
  unfold localDbar
  rw [he.fderiv_eq]

theorem complexFibreIntegratedLinePairing_globalChartTest_localized
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤)
    (j : ComplexFibreLineFrameChartIndex C σ L)
    (u : 𝓓(complexFibreLineFrameTarget C σ hSmooth L j, ℂ))
    (ζ : 𝓓(complexFibreLineFrameTarget C σ hSmooth L j, ℝ))
    (hζ : ∀ z ∈ tsupport u, (ζ : ℂ → ℝ) =ᶠ[𝓝 z] fun _ => 1) :
    complexFibreIntegratedLinePairing C σ hSmooth L P A H f
      (complexFibreGlobalChartTestSection C σ hSmooth L j u) =
      ∫ z : ℂ, (A.weight j z * H.weight j z : ℝ) *
        star (complexFibreLocalizedChartTest C σ hSmooth L f j ζ z) * u z := by
  rw [complexFibreIntegratedLinePairing_supportedChartTest]
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by
    dsimp only
    by_cases hz : z ∈ tsupport u
    · have he : ζ z = 1 := (hζ z hz).eq_of_nhds
      change _ = _ * star (ζ z • complexFibreOriginalLineCoefficient C σ hSmooth L f j z) * _
      rw [he, one_smul]
    · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero, mul_zero]

theorem complexFibreIntegratedFormPairing_globalChartTest_localized
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤)
    (j : ComplexFibreLineFrameChartIndex C σ L)
    (u : 𝓓(complexFibreLineFrameTarget C σ hSmooth L j, ℂ))
    (ζ : 𝓓(complexFibreLineFrameTarget C σ hSmooth L j, ℝ))
    (hζ : ∀ z ∈ tsupport u, (ζ : ℂ → ℝ) =ᶠ[𝓝 z] fun _ => 1) :
    complexFibreIntegratedFormPairing C σ hSmooth L P H
      (complexFibreOpenLineDbar C σ hSmooth L ⊤ f)
      (complexFibreOpenLineDbar C σ hSmooth L ⊤
        (complexFibreGlobalChartTestSection C σ hSmooth L j u)) =
      ∫ z : ℂ, (H.weight j z : ℂ) *
        star (chartDbar (complexFibreLineFrameTarget C σ hSmooth L j)
          (complexFibreLocalizedChartTest C σ hSmooth L f j ζ) z) *
        chartDbar (complexFibreLineFrameTarget C σ hSmooth L j) u z := by
  rw [complexFibreIntegratedFormPairing_globalChartTestSection_dbar]
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by
    dsimp only
    by_cases hz : z ∈ tsupport u
    · rw [complexFibreLocalizedChartTest_dbar_eq C σ hSmooth L f j ζ
        (u.tsupport_subset hz) (hζ z hz)]
    · have hd : chartDbar (complexFibreLineFrameTarget C σ hSmooth L j) u z = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h => hz (chartDbar_support _ u h))
      rw [hd, mul_zero, mul_zero]

end ArithCoh.Archimedean
