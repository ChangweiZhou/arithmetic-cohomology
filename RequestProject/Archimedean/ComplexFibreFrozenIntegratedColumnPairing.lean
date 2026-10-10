module

public import RequestProject.Archimedean.ComplexFibreFrozenColumnWeakPairing
public import RequestProject.Archimedean.ChartSourceFrozenIntegratedTestEquation

/-! New integrated column equation in the original line/form pairings.
The accepted literal local FTC theorem supplies the initial limit and time
integrability. Derived chart-pairing formulas then attach it to the genuine
original curve, keeping the two-cutoff initial multiplier. This source
requires fresh Lean and the supported-pairing dependency chain. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Distributions Topology

namespace ArithCoh.Archimedean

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

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance frozenIntegratedColumnPairingPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
  (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤)
  (j : ComplexFibreLineFrameChartIndex C σ L)
  (ψ χ : 𝓓(complexFibreLineFrameTarget C σ hSmooth L j, ℝ))
  (u : 𝓓(complexFibreLineFrameTarget C σ hSmooth L j, ℂ))

def complexFibreFrozenChartHeatTestScalar (t : ℝ) : ℂ :=
  ∫ y : ℂ, complexFibreIntegratedLinePairing C σ hSmooth L P A H f
    (complexFibreGlobalChartTestSection C σ hSmooth L j
      (chartSourceFrozenHeatColumn (A.weight j) (H.weight j)
        (postcompComplex ψ) (postcompComplex χ) t y)) * u y

def complexFibreFrozenChartResidualTestScalar (t : ℝ) : ℂ :=
  ∫ y : ℂ, complexFibreIntegratedLinePairing C σ hSmooth L P A H f
    (complexFibreGlobalChartTestSection C σ hSmooth L j
      (chartSourceFrozenResidualTest (A.weight j) (H.weight j)
        (A.smooth j) (H.smooth j) (A.positive j) (H.positive j)
        (postcompComplex ψ) (postcompComplex χ) t y)) * u y

def complexFibreFrozenChartFormTestScalar (t : ℝ) : ℂ :=
  ∫ y : ℂ, complexFibreIntegratedFormPairing C σ hSmooth L P H
    (complexFibreOpenLineDbar C σ hSmooth L ⊤ f)
    (complexFibreOpenLineDbar C σ hSmooth L ⊤
      (complexFibreGlobalChartTestSection C σ hSmooth L j
        (chartSourceFrozenHeatColumn (A.weight j) (H.weight j)
          (postcompComplex ψ) (postcompComplex χ) t y))) * u y

/-- The genuine original smooth-test integrated equation for a compact
source column integral. The endpoint is the literal ψχ input coefficient. -/
theorem complexFibreFrozenChart_integrated_column_test_equation
    (hψ : ∀ z, ‖ψ z‖ ≤ 1) (hχ : ∀ z, ‖χ z‖ ≤ 1)
    (ζ : 𝓓(complexFibreLineFrameTarget C σ hSmooth L j, ℝ))
    (hζ : ∀ z ∈ tsupport ψ, (ζ : ℂ → ℝ) =ᶠ[𝓝 z] fun _ => 1)
    {t : ℝ} (ht : 0 < t) :
    complexFibreFrozenChartHeatTestScalar C σ hSmooth L P A H f j ψ χ u t =
      complexFibreIntegratedLinePairing C σ hSmooth L P A H f
        (complexFibreGlobalChartTestSection C σ hSmooth L j (chartSourceFrozenInitialTest ψ χ u)) +
      ∫ s in (0 : ℝ)..t,
        complexFibreFrozenChartResidualTestScalar C σ hSmooth L P A H f j ψ χ u s -
        complexFibreFrozenChartFormTestScalar C σ hSmooth L P A H f j ψ χ u s := by
  let v := complexFibreLocalizedChartTest C σ hSmooth L f j ζ
  let q := fun s y => chartSourceFrozenHeatColumn (A.weight j) (H.weight j)
    (postcompComplex ψ) (postcompComplex χ) s y
  let e := fun s y => chartSourceFrozenResidualTest (A.weight j) (H.weight j)
    (A.smooth j) (H.smooth j) (A.positive j) (H.positive j)
    (postcompComplex ψ) (postcompComplex χ) s y
  let Lv := chartWeightedDbarAdjointTest (A.weight j) (H.weight j)
    (A.smooth j) (H.smooth j) (A.positive j) (H.positive j)
    (chartDbar (complexFibreLineFrameTarget C σ hSmooth L j) v)
  have hq (s : ℝ) (y : ℂ) : tsupport (q s y) ⊆ tsupport ψ :=
    (chartSourceFrozenHeatColumn_support _ _ _ _ s y).trans (postcompComplex_support ψ)
  have he (s : ℝ) (hs : 0 < s) (y : ℂ) : tsupport (e s y) ⊆ tsupport ψ :=
    (chartSourceFrozenResidualTest_support _ _ (A.smooth j) (H.smooth j)
      (A.positive j) (H.positive j) _ _ hs y).trans (postcompComplex_support ψ)
  have hheat (s : ℝ) :
      complexFibreFrozenChartHeatTestScalar C σ hSmooth L P A H f j ψ χ u s =
        chartSourceFrozenSmoothScalar (A.weight j) (H.weight j) ψ χ v u s := by
    rw [chartSourceFrozenSmoothScalar_eq_source_columns _ _ (A.smooth j) (H.smooth j)
      (A.positive j) (H.positive j) ψ χ v u s]
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by
      change complexFibreIntegratedLinePairing C σ hSmooth L P A H f
        (complexFibreGlobalChartTestSection C σ hSmooth L j (q s y)) * u y = _
      rw [complexFibreIntegratedLinePairing_globalChartTest_localized C σ hSmooth L P A H
        f j (q s y) ζ (fun z hz => hζ z (hq s y hz))]
  have hresidual (s : ℝ) (hs : 0 < s) :
      complexFibreFrozenChartResidualTestScalar C σ hSmooth L P A H f j ψ χ u s =
        ∫ y : ℂ, (∫ z : ℂ, (A.weight j z * H.weight j z : ℝ) * star (v z) * e s y z) * u y := by
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by
      change complexFibreIntegratedLinePairing C σ hSmooth L P A H f
        (complexFibreGlobalChartTestSection C σ hSmooth L j (e s y)) * u y = _
      rw [complexFibreIntegratedLinePairing_globalChartTest_localized C σ hSmooth L P A H
        f j (e s y) ζ (fun z hz => hζ z (he s hs y hz))]
  have hform (s : ℝ) :
      complexFibreFrozenChartFormTestScalar C σ hSmooth L P A H f j ψ χ u s =
        ∫ y : ℂ, (∫ z : ℂ, (A.weight j z * H.weight j z : ℝ) * star (Lv z) * q s y z) * u y := by
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by
      change complexFibreIntegratedFormPairing C σ hSmooth L P H
        (complexFibreOpenLineDbar C σ hSmooth L ⊤ f)
        (complexFibreOpenLineDbar C σ hSmooth L ⊤
          (complexFibreGlobalChartTestSection C σ hSmooth L j (q s y))) * u y = _
      rw [complexFibreIntegratedFormPairing_globalChartTest_localized C σ hSmooth L P H
        f j (q s y) ζ (fun z hz => hζ z (hq s y hz))]
      rw [chartWeightedDbar_test_pair_shift (A.weight j) (H.weight j)
        (A.smooth j) (H.smooth j) (A.positive j) (H.positive j)]
  have hinit : complexFibreIntegratedLinePairing C σ hSmooth L P A H f
      (complexFibreGlobalChartTestSection C σ hSmooth L j (chartSourceFrozenInitialTest ψ χ u)) =
      ∫ z : ℂ, (A.weight j z * H.weight j z : ℝ) * star (v z) *
        ((ψ z : ℂ) * (χ z : ℂ) * u z) := by
    rw [complexFibreIntegratedLinePairing_globalChartTest_localized C σ hSmooth L P A H f j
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

end ArithCoh.Archimedean
