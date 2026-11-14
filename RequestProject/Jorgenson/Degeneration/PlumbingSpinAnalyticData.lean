module
public import RequestProject.Jorgenson.Degeneration.SurfaceSpinAnalyticAtlas
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinMetric

/-! Existing global line analysis fed by the SAME constructed plumbing spin
line, original grafted area density and produced intrinsic square-root metric.
Every analytic descent coefficient recovers the original vector-bundle map. -/
@[expose] public noncomputable section
open Set Topology TopologicalSpace
open scoped ContDiff
namespace ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Surface SpinGeometry Conformal Differentials
open ArithCoh.Archimedean.AtlasPort
variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
variable (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X) (P : SpinAtlas S)
variable (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
variable (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
variable (A : AtlasMetric (baseMetricChart (X := X)))

def plumbingSpinLineAtlas : LineAtlas (Fiber B τ) :=
  spinLineAtlas (plumbingSpinAtlas B τ S P e₁ e₂ he₁ he₂ hcharts)

def plumbingSpinAnalyticPartition :
    ComplexFibreFiniteFramePartition (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) :=
  spinAnalyticPartition (plumbingSpinAtlas B τ S P e₁ e₂ he₁ he₂ hcharts)

def plumbingSpinAnalyticArea :
    ComplexFibreSmoothAreaDensity (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) :=
  spinAnalyticArea (plumbingSpinAtlas B τ S P e₁ e₂ he₁ he₂ hcharts)
    (plumbingSpinAtlasMetric B τ S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) A)

def plumbingSpinAnalyticMetric :
    ComplexFibreSmoothLineCoefficientMetric (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) :=
  spinAnalyticMetric (plumbingSpinAtlas B τ S P e₁ e₂ he₁ he₂ hcharts)
    (plumbingSpinAtlasMetric B τ S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) A)

theorem plumbingSpinLineAtlas_actual_transition (i j : S.ι ⊕ Unit) (p : Fiber B τ)
    (hp : p ∈ (differentialChart B τ S i).source ∩ (differentialChart B τ S j).source) (v : ℂ) :
    (plumbingSpinBundleCore B τ S P e₁ e₂ he₁ he₂).coordChange i j p v =
      (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts).coeff j i
        (differentialChart B τ S j p) * v := by
  let C := differentialChart B τ S
  have hz : C j p ∈ (transition C j i).source := by
    refine ⟨(C j).map_source hp.2,?_⟩
    change (C j).symm ((C j) p) ∈ (C i).source
    rw [(C j).left_inv hp.2]
    exact hp.1
  have hh := spinLineCoeff_of_mem (plumbingSpinAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) j i hz
  change spinLineCoeff (plumbingSpinAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) j i (C j p) =
    (plumbingSpinAtlas B τ S P e₁ e₂ he₁ he₂ hcharts).change i j ((C j).symm ((C j) p)) at hh
  rw [(C j).left_inv hp.2] at hh
  change _ = spinLineCoeff (plumbingSpinAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) j i (C j p) * v
  rw [hh]
  exact plumbingSpinAtlas_actual_transition B τ S P e₁ e₂ he₁ he₂ hcharts i j p v

theorem plumbingSpinAnalyticArea_original_weight (i : S.ι ⊕ Unit) (z : ℂ) :
    (plumbingSpinAnalyticArea B τ S P e₁ e₂ he₁ he₂ hcharts A).weight i z =
      (plumbingSpinAtlasMetric B τ S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) A).weight i z := rfl

theorem plumbingSpinAnalyticMetric_original_weight (i : S.ι ⊕ Unit) (z : ℂ) :
    (plumbingSpinAnalyticMetric B τ S P e₁ e₂ he₁ he₂ hcharts A).weight i z =
      plumbingSpinFrameMetric B τ S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) A i z := rfl

end ArithCoh.Jorgenson.Degeneration.Plumbing
