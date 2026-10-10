module

public import RequestProject.Archimedean.ComplexFibreLocalizedChartTestPairing
public import RequestProject.Archimedean.ChartFrozenColumnWeakEquation

/-! New attachment of the actual local heat column to the original curve.
The genuine original line/form pairings satisfy the column residual identity
by the derived receiving-chart formulas and the already checked local
weighted adjoint identity. All cutoff cancellations use actual neighborhoods
of the compact target support. Fresh Lean validation is required. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Distributions Topology

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance frozenColumnWeakPairingPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

/-- The literal receiving heat/residual columns satisfy the original weak
spatial equation against every genuine global smooth section. -/
theorem complexFibreFrozenColumn_original_weak_pairing
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤)
    (j : ComplexFibreLineFrameChartIndex C σ L)
    (θ χ : 𝓓(complexFibreLineFrameTarget C σ hSmooth L j, ℂ))
    (ζ : 𝓓(complexFibreLineFrameTarget C σ hSmooth L j, ℝ))
    (hζ : ∀ z ∈ tsupport θ, (ζ : ℂ → ℝ) =ᶠ[𝓝 z] fun _ => 1)
    {t : ℝ} (ht : 0 < t) (y : ℂ) :
    complexFibreIntegratedLinePairing C σ hSmooth L P A H f
      (complexFibreGlobalChartTestSection C σ hSmooth L j
        (chartSourceFrozenResidualTest (A.weight j) (H.weight j)
          (A.smooth j) (H.smooth j) (A.positive j) (H.positive j) θ χ t y)) =
    complexFibreIntegratedLinePairing C σ hSmooth L P A H f
      (complexFibreGlobalChartTestSection C σ hSmooth L j
        (chartSourceFrozenTimeDerivativeTest (A.weight j) (H.weight j) θ χ t y)) +
    complexFibreIntegratedFormPairing C σ hSmooth L P H
      (complexFibreOpenLineDbar C σ hSmooth L ⊤ f)
      (complexFibreOpenLineDbar C σ hSmooth L ⊤
        (complexFibreGlobalChartTestSection C σ hSmooth L j
          (chartSourceFrozenHeatColumn (A.weight j) (H.weight j) θ χ t y))) := by
  let q := chartSourceFrozenHeatColumn (A.weight j) (H.weight j) θ χ t y
  let d := chartSourceFrozenTimeDerivativeTest (A.weight j) (H.weight j) θ χ t y
  let e := chartSourceFrozenResidualTest (A.weight j) (H.weight j)
    (A.smooth j) (H.smooth j) (A.positive j) (H.positive j) θ χ t y
  let v := complexFibreLocalizedChartTest C σ hSmooth L f j ζ
  have hq : tsupport q ⊆ tsupport θ := chartSourceFrozenHeatColumn_support _ _ θ χ t y
  have hd : tsupport d ⊆ tsupport θ :=
    tsupport_mul_subset_right.trans (chartCutoffFrozenHeatTimeDerivativeTest_support _ _ θ t y)
  have he : tsupport e ⊆ tsupport θ :=
    chartSourceFrozenResidualTest_support _ _ (A.smooth j) (H.smooth j)
      (A.positive j) (H.positive j) θ χ ht y
  change complexFibreIntegratedLinePairing C σ hSmooth L P A H f
      (complexFibreGlobalChartTestSection C σ hSmooth L j e) =
    complexFibreIntegratedLinePairing C σ hSmooth L P A H f
      (complexFibreGlobalChartTestSection C σ hSmooth L j d) +
    complexFibreIntegratedFormPairing C σ hSmooth L P H
      (complexFibreOpenLineDbar C σ hSmooth L ⊤ f)
      (complexFibreOpenLineDbar C σ hSmooth L ⊤
        (complexFibreGlobalChartTestSection C σ hSmooth L j q))
  rw [complexFibreIntegratedLinePairing_globalChartTest_localized C σ hSmooth L P A H f j e ζ
      (fun z hz => hζ z (he hz)),
    complexFibreIntegratedLinePairing_globalChartTest_localized C σ hSmooth L P A H f j d ζ
      (fun z hz => hζ z (hd hz)),
    complexFibreIntegratedFormPairing_globalChartTest_localized C σ hSmooth L P H f j q ζ
      (fun z hz => hζ z (hq hz))]
  exact chartSourceFrozenResidualTest_weak_pairing (A.weight j) (H.weight j)
    (A.smooth j) (H.smooth j) (A.positive j) (H.positive j) θ χ v t y

end ArithCoh.Archimedean
