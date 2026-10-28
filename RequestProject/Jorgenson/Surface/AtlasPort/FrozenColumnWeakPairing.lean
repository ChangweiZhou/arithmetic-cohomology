module

public import RequestProject.Jorgenson.Surface.AtlasPort.LocalizedChartTestPairing
public import RequestProject.Archimedean.ChartFrozenColumnWeakEquation

/-! New attachment of the actual local heat column to the original curve.
The genuine original line/form pairings satisfy the column residual identity
by the derived receiving-chart formulas and the already checked local
weighted adjoint identity. All cutoff cancellations use actual neighborhoods
of the compact target support. Fresh Lean validation is required. -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set MeasureTheory Filter

open scoped ContDiff Distributions Topology

namespace ArithCoh.Archimedean.AtlasPort

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


/-- The literal receiving heat/residual columns satisfy the original weak
spatial equation against every genuine global smooth section. -/
theorem complexFibreFrozenColumn_original_weak_pairing
    (P : ComplexFibreFiniteFramePartition 𝔛)
    (A : ComplexFibreSmoothAreaDensity 𝔛)
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤)
    (j : 𝔛.ι)
    (θ χ : 𝓓(complexFibreLineFrameTarget 𝔛 j, ℂ))
    (ζ : 𝓓(complexFibreLineFrameTarget 𝔛 j, ℝ))
    (hζ : ∀ z ∈ tsupport θ, (ζ : ℂ → ℝ) =ᶠ[𝓝 z] fun _ => 1)
    {t : ℝ} (ht : 0 < t) (y : ℂ) :
    complexFibreIntegratedLinePairing 𝔛 P A H f
      (complexFibreGlobalChartTestSection 𝔛 j
        (chartSourceFrozenResidualTest (A.weight j) (H.weight j)
          (A.smooth j) (H.smooth j) (A.positive j) (H.positive j) θ χ t y)) =
    complexFibreIntegratedLinePairing 𝔛 P A H f
      (complexFibreGlobalChartTestSection 𝔛 j
        (chartSourceFrozenTimeDerivativeTest (A.weight j) (H.weight j) θ χ t y)) +
    complexFibreIntegratedFormPairing 𝔛 P H
      (complexFibreOpenLineDbar 𝔛 ⊤ f)
      (complexFibreOpenLineDbar 𝔛 ⊤
        (complexFibreGlobalChartTestSection 𝔛 j
          (chartSourceFrozenHeatColumn (A.weight j) (H.weight j) θ χ t y))) := by
  let q := chartSourceFrozenHeatColumn (A.weight j) (H.weight j) θ χ t y
  let d := chartSourceFrozenTimeDerivativeTest (A.weight j) (H.weight j) θ χ t y
  let e := chartSourceFrozenResidualTest (A.weight j) (H.weight j)
    (A.smooth j) (H.smooth j) (A.positive j) (H.positive j) θ χ t y
  let v := complexFibreLocalizedChartTest 𝔛 f j ζ
  have hq : tsupport q ⊆ tsupport θ := chartSourceFrozenHeatColumn_support _ _ θ χ t y
  have hd : tsupport d ⊆ tsupport θ :=
    tsupport_mul_subset_right.trans (chartCutoffFrozenHeatTimeDerivativeTest_support _ _ θ t y)
  have he : tsupport e ⊆ tsupport θ :=
    chartSourceFrozenResidualTest_support _ _ (A.smooth j) (H.smooth j)
      (A.positive j) (H.positive j) θ χ ht y
  change complexFibreIntegratedLinePairing 𝔛 P A H f
      (complexFibreGlobalChartTestSection 𝔛 j e) =
    complexFibreIntegratedLinePairing 𝔛 P A H f
      (complexFibreGlobalChartTestSection 𝔛 j d) +
    complexFibreIntegratedFormPairing 𝔛 P H
      (complexFibreOpenLineDbar 𝔛 ⊤ f)
      (complexFibreOpenLineDbar 𝔛 ⊤
        (complexFibreGlobalChartTestSection 𝔛 j q))
  rw [complexFibreIntegratedLinePairing_globalChartTest_localized 𝔛 P A H f j e ζ
      (fun z hz => hζ z (he hz)),
    complexFibreIntegratedLinePairing_globalChartTest_localized 𝔛 P A H f j d ζ
      (fun z hz => hζ z (hd hz)),
    complexFibreIntegratedFormPairing_globalChartTest_localized 𝔛 P H f j q ζ
      (fun z hz => hζ z (hq hz))]
  exact chartSourceFrozenResidualTest_weak_pairing (A.weight j) (H.weight j)
    (A.smooth j) (H.smooth j) (A.positive j) (H.positive j) θ χ v t y

end ArithCoh.Archimedean.AtlasPort