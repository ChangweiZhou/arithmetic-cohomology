module

public import RequestProject.Jorgenson.Gluing.PairPolyakov
public import RequestProject.Jorgenson.Surface.ZeroModeInvariance

/-!
# Gate cleanup: the flat-neck and capped h⁰ hypotheses are redundant

The C4 gate `theorem312Compact_of_flatCapDoubleDifference` assumes h⁰(S) = 0 on four kinds of
surfaces. The flat-neck fibre and the grafted fibre carry the **same** `LineAtlas`
(`plumbingSpinLineAtlas …`) and partition, and differ only in the area density and the line
metric; likewise the capped base and the base (`spinLineAtlas P`, `spinAnalyticPartition P`).
By `ZeroModeInvariance.zeroModeCard_metric_indep` the zero-mode count does not see the metric,
so

* `flatFibreSpinNoHarmonic_of_fibre : FibreSpinNoHarmonic … → FlatFibreSpinNoHarmonic …`,
* `cappedBaseSpinNoHarmonic_of_base : BaseSpinNoHarmonic … → CappedBaseSpinNoHarmonic … L`.

Cleaned-up gates:

* `theorem312Compact_of_flatCapDoubleDifference'`: the only h⁰ inputs are
  `BaseSpinNoHarmonic` on the two bases and `FibreSpinNoHarmonic` on the grafted fibres
  (eventually in `n`).
* `theorem311Compact_of_flatCapDoubleDifference'`: the scalar gate, which never had an h⁰
  input; restated for uniformity.

`FibreSpinNoHarmonic` (eventually in `n`) is **not** reduced to the base condition here: the
fibre spin line lives on a different surface (`Fiber B τ`), so `zeroModeCard_metric_indep` does
not apply, and the statement is the persistence of h⁰(S) = 0 under plumbing for small `τ`.
-/

@[expose] public noncomputable section

open Set Filter Topology
open scoped ContDiff Manifold

namespace ArithCoh.Jorgenson.Gluing

open ArithCoh.Archimedean ArithCoh.Archimedean.AtlasPort

section Transfer

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] {𝔛 : LineAtlas 𝔐}

/-- **h⁰ = 0 is metric-independent (spectral `IsEmpty` form).** -/
theorem isEmpty_zeroIndex_of_metric (P P' : ComplexFibreFiniteFramePartition 𝔛)
    (A A' : ComplexFibreSmoothAreaDensity 𝔛) (H H' : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (h : IsEmpty (HeatZetaBridge.ZeroIndex
      (complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛 P A H))) :
    IsEmpty (HeatZetaBridge.ZeroIndex
      (complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛 P' A' H')) := by
  haveI := complexFibreIntegratedHeatSpectralControl_zeroModes_finite 𝔛 P A H
  haveI := complexFibreIntegratedHeatSpectralControl_zeroModes_finite 𝔛 P' A' H'
  rw [← Finite.card_eq_zero_iff] at h ⊢
  exact ZeroModeInvariance.zeroModeCard_eq_zero_of P P' A A' H H' h

end Transfer

section Members

open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration
  ArithCoh.Jorgenson.Degeneration.Plumbing ArithCoh.Jorgenson.Degeneration.SpinGeometry
  ArithCoh.Jorgenson.Degeneration.Conformal

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
  (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X)))
  (P : SpinAtlas S) (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)

/-- **Flat-neck h⁰ from grafted h⁰** (same spin line atlas and partition). -/
theorem flatFibreSpinNoHarmonic_of_fibre
    (h0 : FibreSpinNoHarmonic B τ S hcharts A P e₁ e₂ he₁ he₂) :
    FlatFibreSpinNoHarmonic B τ S hcharts A P e₁ e₂ he₁ he₂ :=
  isEmpty_zeroIndex_of_metric _ _ _ _ _ _ h0

/-- **Capped-base h⁰ from base h⁰** (same spin line atlas and partition), for every `L`. -/
theorem cappedBaseSpinNoHarmonic_of_base (h0 : CitedInputs.BaseSpinNoHarmonic S hcharts A P)
    (L : ℝ) : CappedBaseSpinNoHarmonic B S hcharts A e₁ e₂ he₁ he₂ P L :=
  isEmpty_zeroIndex_of_metric _ _ _ _ _ _ h0

end Members

section Gates

open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration
  ArithCoh.Jorgenson.Degeneration.Plumbing ArithCoh.Jorgenson.Degeneration.SpinGeometry
  ArithCoh.Jorgenson.Degeneration.Conformal

variable {X₁ : Type} [TopologicalSpace X₁] [T2Space X₁] [ChartedSpace ℂ X₁]
  [IsManifold complexModel ∞ X₁] [CompactSpace X₁]
  {X₀ : Type} [TopologicalSpace X₀] [T2Space X₀] [ChartedSpace ℂ X₀]
  [IsManifold complexModel ∞ X₀] [CompactSpace X₀]
  (B₁ : BaseCharts X₁) (S₁ : FiniteHolAtlas X₁)
  (hcharts₁ : ∀ i, S₁.chart i ∈ complexGroupoid.maximalAtlas X₁)
  (A₁ : AtlasMetric (baseMetricChart (X := X₁)))
  (B₀ : BaseCharts X₀) (S₀ : FiniteHolAtlas X₀)
  (hcharts₀ : ∀ i, S₀.chart i ∈ complexGroupoid.maximalAtlas X₀)
  (A₀ : AtlasMetric (baseMetricChart (X := X₀))) (τ : ℕ → Parameter)
  (P₁ : SpinAtlas S₁) (e₁₁ e₂₁ : S₁.ι) (he₁₁ : S₁.chart e₁₁ = B₁.first)
  (he₂₁ : S₁.chart e₂₁ = B₁.second)
  (P₀ : SpinAtlas S₀) (e₁₀ e₂₀ : S₀.ι) (he₁₀ : S₀.chart e₁₀ = B₀.first)
  (he₂₀ : S₀.chart e₂₀ = B₀.second)

/-- **The C4 gate, cleaned up.** The only h⁰ inputs are h⁰(S) = 0 on the two bases and on the
grafted fibres (eventually in `n`); the flat-neck and capped-base conditions are derived. -/
theorem theorem312Compact_of_flatCapDoubleDifference'
    (hm : CitedInputs.MatchedMarkedDisks B₁ (he₁₁ ▸ hcharts₁ e₁₁) (he₂₁ ▸ hcharts₁ e₂₁) A₁
      B₀ (he₁₀ ▸ hcharts₀ e₁₀) (he₂₀ ▸ hcharts₀ e₂₀) A₀)
    (Lcap : ℕ → ℝ)
    (hfib₁ : ∀ᶠ n in atTop, FibreSpinNoHarmonic B₁ (τ n) S₁ hcharts₁ A₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁)
    (hfib₀ : ∀ᶠ n in atTop, FibreSpinNoHarmonic B₀ (τ n) S₀ hcharts₀ A₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀)
    (hbase₁ : CitedInputs.BaseSpinNoHarmonic S₁ hcharts₁ A₁ P₁)
    (hbase₀ : CitedInputs.BaseSpinNoHarmonic S₀ hcharts₀ A₀ P₀)
    (hdd : Tendsto (fun n =>
      flatFibreSpinLogDet B₁ (τ n) S₁ hcharts₁ A₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ -
        flatFibreSpinLogDet B₀ (τ n) S₀ hcharts₀ A₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ -
        (cappedBaseSpinLogDet B₁ S₁ hcharts₁ A₁ e₁₁ e₂₁ he₁₁ he₂₁ P₁ (Lcap n) -
          cappedBaseSpinLogDet B₀ S₀ hcharts₀ A₀ e₁₀ e₂₀ he₁₀ he₂₀ P₀ (Lcap n))) atTop (𝓝 0)) :
    CitedInputs.Theorem312Compact B₁ S₁ hcharts₁ A₁ B₀ S₀ hcharts₀ A₀ τ P₁ e₁₁ e₂₁ he₁₁ he₂₁
      P₀ e₁₀ e₂₀ he₁₀ he₂₀ :=
  theorem312Compact_of_flatCapDoubleDifference B₁ S₁ hcharts₁ A₁ B₀ S₀ hcharts₀ A₀ τ
    P₁ e₁₁ e₂₁ he₁₁ he₂₁ P₀ e₁₀ e₂₀ he₁₀ he₂₀ hm Lcap
    (hfib₁.mono fun _ h => ⟨h, flatFibreSpinNoHarmonic_of_fibre _ _ _ _ _ _ _ _ _ _ h⟩)
    (hfib₀.mono fun _ h => ⟨h, flatFibreSpinNoHarmonic_of_fibre _ _ _ _ _ _ _ _ _ _ h⟩)
    hbase₁ hbase₀
    (fun n => cappedBaseSpinNoHarmonic_of_base B₁ S₁ hcharts₁ A₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ hbase₁
      (Lcap n))
    (fun n => cappedBaseSpinNoHarmonic_of_base B₀ S₀ hcharts₀ A₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ hbase₀
      (Lcap n))
    hdd

/-- **The C3 gate** (scalar), restated: no h⁰ input at all (scalar zero modes are the constants,
handled by connectedness). -/
theorem theorem311Compact_of_flatCapDoubleDifference' [ConnectedSpace X₁] [ConnectedSpace X₀]
    (hfirst₁ : B₁.first ∈ complexGroupoid.maximalAtlas X₁)
    (hsecond₁ : B₁.second ∈ complexGroupoid.maximalAtlas X₁)
    (hfirst₀ : B₀.first ∈ complexGroupoid.maximalAtlas X₀)
    (hsecond₀ : B₀.second ∈ complexGroupoid.maximalAtlas X₀)
    (hm : CitedInputs.MatchedMarkedDisks B₁ hfirst₁ hsecond₁ A₁ B₀ hfirst₀ hsecond₀ A₀)
    (Lcap : ℕ → ℝ)
    (hdd : Tendsto (fun n =>
      flatFibreStructureConst B₁ (τ n) S₁ hcharts₁ hfirst₁ hsecond₁ A₁ -
        flatFibreStructureConst B₀ (τ n) S₀ hcharts₀ hfirst₀ hsecond₀ A₀ -
        (cappedBaseStructureConst B₁ S₁ hcharts₁ A₁ e₁₁ e₂₁ he₁₁ he₂₁ (Lcap n) -
          cappedBaseStructureConst B₀ S₀ hcharts₀ A₀ e₁₀ e₂₀ he₁₀ he₂₀ (Lcap n))) atTop (𝓝 0)) :
    CitedInputs.Theorem311Compact B₁ S₁ hcharts₁ hfirst₁ hsecond₁ A₁ B₀ S₀ hcharts₀ hfirst₀
      hsecond₀ A₀ τ :=
  theorem311Compact_of_flatCapDoubleDifference B₁ S₁ hcharts₁ A₁ B₀ S₀ hcharts₀ A₀ τ
    e₁₁ e₂₁ he₁₁ he₂₁ e₁₀ e₂₀ he₁₀ he₂₀ hfirst₁ hsecond₁ hfirst₀ hsecond₀ hm Lcap hdd

end Gates

end ArithCoh.Jorgenson.Gluing
