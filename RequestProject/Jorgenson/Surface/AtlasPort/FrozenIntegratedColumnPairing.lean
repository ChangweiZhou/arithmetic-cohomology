module

public import RequestProject.Jorgenson.Surface.AtlasPort.FrozenColumnWeakPairing
public import RequestProject.Archimedean.ChartSourceFrozenIntegratedTestEquation

/-! New integrated column equation in the original line/form pairings.
The accepted literal local FTC theorem supplies the initial limit and time
integrability. Derived chart-pairing formulas then attach it to the genuine
original curve, keeping the two-cutoff initial multiplier. This source
requires fresh Lean and the supported-pairing dependency chain. -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set MeasureTheory Filter

open scoped ContDiff Distributions Topology

namespace ArithCoh.Archimedean.AtlasPort

/-- The genuine compact initial coefficient, retaining both cutoffs. -/
def chartSourceFrozenInitialTest {Ω : Opens ℂ} (ψ χ : 𝓓(Ω, ℝ)) (u : 𝓓(Ω, ℂ)) : 𝓓(Ω, ℂ) :=
  chartSmoothMultiplierTest (fun z => (χ z : ℂ) * u z)
    (((Complex.ofRealCLM.contDiff.comp χ.contDiff).mul u.contDiff).contDiffOn) (postcompComplex ψ)

theorem chartSourceFrozenInitialTest_apply {Ω : Opens ℂ}
    (ψ χ : 𝓓(Ω, ℝ)) (u : 𝓓(Ω, ℂ)) (z : ℂ) :
    chartSourceFrozenInitialTest ψ χ u z = (ψ z : ℂ) * (χ z : ℂ) * u z := by
  simp only [chartSourceFrozenInitialTest, chartSmoothMultiplierTest_apply, postcompComplex_apply]
  ring

theorem chartSourceFrozenInitialTest_support {Ω : Opens ℂ}
    (ψ χ : 𝓓(Ω, ℝ)) (u : 𝓓(Ω, ℂ)) :
    tsupport (chartSourceFrozenInitialTest ψ χ u) ⊆ tsupport ψ :=
  (chartSmoothMultiplierTest_support _ _ _).trans (postcompComplex_support ψ)

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


variable (P : ComplexFibreFiniteFramePartition 𝔛)
  (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
  (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤)
  (j : 𝔛.ι)
  (ψ χ : 𝓓(complexFibreLineFrameTarget 𝔛 j, ℝ))
  (u : 𝓓(complexFibreLineFrameTarget 𝔛 j, ℂ))

def complexFibreFrozenChartHeatTestScalar (t : ℝ) : ℂ :=
  ∫ y : ℂ, complexFibreIntegratedLinePairing 𝔛 P A H f
    (complexFibreGlobalChartTestSection 𝔛 j
      (chartSourceFrozenHeatColumn (A.weight j) (H.weight j)
        (postcompComplex ψ) (postcompComplex χ) t y)) * u y

def complexFibreFrozenChartResidualTestScalar (t : ℝ) : ℂ :=
  ∫ y : ℂ, complexFibreIntegratedLinePairing 𝔛 P A H f
    (complexFibreGlobalChartTestSection 𝔛 j
      (chartSourceFrozenResidualTest (A.weight j) (H.weight j)
        (A.smooth j) (H.smooth j) (A.positive j) (H.positive j)
        (postcompComplex ψ) (postcompComplex χ) t y)) * u y

def complexFibreFrozenChartFormTestScalar (t : ℝ) : ℂ :=
  ∫ y : ℂ, complexFibreIntegratedFormPairing 𝔛 P H
    (complexFibreOpenLineDbar 𝔛 ⊤ f)
    (complexFibreOpenLineDbar 𝔛 ⊤
      (complexFibreGlobalChartTestSection 𝔛 j
        (chartSourceFrozenHeatColumn (A.weight j) (H.weight j)
          (postcompComplex ψ) (postcompComplex χ) t y))) * u y

/-- The genuine original smooth-test integrated equation for a compact
source column integral. The endpoint is the literal ψχ input coefficient. -/
theorem complexFibreFrozenChart_integrated_column_test_equation
    (hψ : ∀ z, ‖ψ z‖ ≤ 1) (hχ : ∀ z, ‖χ z‖ ≤ 1)
    (ζ : 𝓓(complexFibreLineFrameTarget 𝔛 j, ℝ))
    (hζ : ∀ z ∈ tsupport ψ, (ζ : ℂ → ℝ) =ᶠ[𝓝 z] fun _ => 1)
    {t : ℝ} (ht : 0 < t) :
    complexFibreFrozenChartHeatTestScalar 𝔛 P A H f j ψ χ u t =
      complexFibreIntegratedLinePairing 𝔛 P A H f
        (complexFibreGlobalChartTestSection 𝔛 j (chartSourceFrozenInitialTest ψ χ u)) +
      ∫ s in (0 : ℝ)..t,
        complexFibreFrozenChartResidualTestScalar 𝔛 P A H f j ψ χ u s -
        complexFibreFrozenChartFormTestScalar 𝔛 P A H f j ψ χ u s := by
  let v := complexFibreLocalizedChartTest 𝔛 f j ζ
  let q := fun s y => chartSourceFrozenHeatColumn (A.weight j) (H.weight j)
    (postcompComplex ψ) (postcompComplex χ) s y
  let e := fun s y => chartSourceFrozenResidualTest (A.weight j) (H.weight j)
    (A.smooth j) (H.smooth j) (A.positive j) (H.positive j)
    (postcompComplex ψ) (postcompComplex χ) s y
  let Lv := chartWeightedDbarAdjointTest (A.weight j) (H.weight j)
    (A.smooth j) (H.smooth j) (A.positive j) (H.positive j)
    (chartDbar (complexFibreLineFrameTarget 𝔛 j) v)
  have hq (s : ℝ) (y : ℂ) : tsupport (q s y) ⊆ tsupport ψ :=
    (chartSourceFrozenHeatColumn_support _ _ _ _ s y).trans (postcompComplex_support ψ)
  have he (s : ℝ) (hs : 0 < s) (y : ℂ) : tsupport (e s y) ⊆ tsupport ψ :=
    (chartSourceFrozenResidualTest_support _ _ (A.smooth j) (H.smooth j)
      (A.positive j) (H.positive j) _ _ hs y).trans (postcompComplex_support ψ)
  have hheat (s : ℝ) :
      complexFibreFrozenChartHeatTestScalar 𝔛 P A H f j ψ χ u s =
        chartSourceFrozenSmoothScalar (A.weight j) (H.weight j) ψ χ v u s := by
    rw [chartSourceFrozenSmoothScalar_eq_source_columns _ _ (A.smooth j) (H.smooth j)
      (A.positive j) (H.positive j) ψ χ v u s]
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by
      change complexFibreIntegratedLinePairing 𝔛 P A H f
        (complexFibreGlobalChartTestSection 𝔛 j (q s y)) * u y = _
      rw [complexFibreIntegratedLinePairing_globalChartTest_localized 𝔛 P A H
        f j (q s y) ζ (fun z hz => hζ z (hq s y hz))]
  have hresidual (s : ℝ) (hs : 0 < s) :
      complexFibreFrozenChartResidualTestScalar 𝔛 P A H f j ψ χ u s =
        ∫ y : ℂ, (∫ z : ℂ, (A.weight j z * H.weight j z : ℝ) * star (v z) * e s y z) * u y := by
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by
      change complexFibreIntegratedLinePairing 𝔛 P A H f
        (complexFibreGlobalChartTestSection 𝔛 j (e s y)) * u y = _
      rw [complexFibreIntegratedLinePairing_globalChartTest_localized 𝔛 P A H
        f j (e s y) ζ (fun z hz => hζ z (he s hs y hz))]
  have hform (s : ℝ) :
      complexFibreFrozenChartFormTestScalar 𝔛 P A H f j ψ χ u s =
        ∫ y : ℂ, (∫ z : ℂ, (A.weight j z * H.weight j z : ℝ) * star (Lv z) * q s y z) * u y := by
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by
      change complexFibreIntegratedFormPairing 𝔛 P H
        (complexFibreOpenLineDbar 𝔛 ⊤ f)
        (complexFibreOpenLineDbar 𝔛 ⊤
          (complexFibreGlobalChartTestSection 𝔛 j (q s y))) * u y = _
      rw [complexFibreIntegratedFormPairing_globalChartTest_localized 𝔛 P H
        f j (q s y) ζ (fun z hz => hζ z (hq s y hz))]
      rw [chartWeightedDbar_test_pair_shift (A.weight j) (H.weight j)
        (A.smooth j) (H.smooth j) (A.positive j) (H.positive j)]
  have hinit : complexFibreIntegratedLinePairing 𝔛 P A H f
      (complexFibreGlobalChartTestSection 𝔛 j (chartSourceFrozenInitialTest ψ χ u)) =
      ∫ z : ℂ, (A.weight j z * H.weight j z : ℝ) * star (v z) *
        ((ψ z : ℂ) * (χ z : ℂ) * u z) := by
    rw [complexFibreIntegratedLinePairing_globalChartTest_localized 𝔛 P A H f j
      (chartSourceFrozenInitialTest ψ χ u) ζ
      (fun z hz => hζ z (chartSourceFrozenInitialTest_support ψ χ u hz))]
    simp_rw [chartSourceFrozenInitialTest_apply]
    rfl
  rw [hheat t, hinit]
  change chartSourceFrozenSmoothScalar (A.weight j) (H.weight j) ψ χ v u t = _
  have hFTC := chartSourceFrozen_integrated_test_equation (A.weight j) (H.weight j)
    (A.smooth j) (H.smooth j) (A.positive j) (H.positive j) ψ χ hψ hχ v u ht
  change chartSourceFrozenSmoothScalar (A.weight j) (H.weight j) ψ χ v u t = _ at hFTC
  rw [hFTC]
  congr 1
  apply intervalIntegral.integral_congr_ae
  exact Eventually.of_forall fun s hs => by
    rw [uIoc_of_le ht.le] at hs
    rw [hresidual s hs.1, hform s]

end ArithCoh.Archimedean.AtlasPort