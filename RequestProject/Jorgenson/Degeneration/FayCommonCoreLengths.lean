module

public import RequestProject.Jorgenson.Degeneration.FayCommonParameters
public import RequestProject.Jorgenson.Degeneration.PlumbingCoreGeodesic

/-! # Exactly synchronized pinching lengths on the common sewing sequence

The existing proved global grafted-metric core length depends only on the
plumbing parameter. Two different normalization surfaces sampled at the common
parameters therefore have exactly equal positive pinching lengths tending to
zero. This supplies the common-rate geometric ingredient, not spectral theory.
-/

@[expose] public noncomputable section

open Topology Filter
open scoped ContDiff

namespace ArithCoh.Jorgenson.Degeneration.Fay

open Plumbing Conformal

universe u v w
variable {X : Type u} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X]
variable {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y]
  [IsManifold complexModel ∞ Y]
variable {ι : Type w} [Fintype ι]

theorem commonParameter_coreLengths_equal (R : ι → SewingRegion)
    (BX : BaseCharts X) (BY : BaseCharts Y)
    (hX₁ : BX.first ∈ complexGroupoid.maximalAtlas X)
    (hX₂ : BX.second ∈ complexGroupoid.maximalAtlas X)
    (hY₁ : BY.first ∈ complexGroupoid.maximalAtlas Y)
    (hY₂ : BY.second ∈ complexGroupoid.maximalAtlas Y)
    (AX : AtlasMetric (baseMetricChart (X := X)))
    (AY : AtlasMetric (baseMetricChart (X := Y))) (n : ℕ) :
    graftedCoreLength BX (commonParameter R n) hX₁ hX₂ AX =
      graftedCoreLength BY (commonParameter R n) hY₁ hY₂ AY := by
  rw [graftedCoreLength_exact, graftedCoreLength_exact]

theorem commonParameter_coreLength_tendsto (R : ι → SewingRegion)
    (BX : BaseCharts X) (hX₁ : BX.first ∈ complexGroupoid.maximalAtlas X)
    (hX₂ : BX.second ∈ complexGroupoid.maximalAtlas X)
    (AX : AtlasMetric (baseMetricChart (X := X))) :
    Tendsto (fun n => graftedCoreLength BX (commonParameter R n) hX₁ hX₂ AX) atTop (𝓝 0) := by
  apply graftedCoreLength_tendsto_zero BX hX₁ hX₂ AX (commonParameter R)
  simpa using (commonParameter_tendsto R).norm

end ArithCoh.Jorgenson.Degeneration.Fay
