module

public import RequestProject.Jorgenson.Degeneration.PlumbingHolomorphic
public import RequestProject.Jorgenson.Degeneration.ConformalAtlasMetric

/-! # Restricting an actual metric to a covering subatlas -/

@[expose] public noncomputable section

open Set Topology
open scoped ContDiff

namespace ArithCoh.Jorgenson.Degeneration.Conformal

variable {M ι κ : Type*} [TopologicalSpace M]

/-- The same metric read on a reindexed covering subatlas. -/
def AtlasMetric.reindex {c : ι → OpenPartialHomeomorph M ℂ} (A : AtlasMetric c)
    (f : κ → ι) (hcover : ∀ p, ∃ k, p ∈ (c (f k)).source) : AtlasMetric (fun k => c (f k)) where
  cover := hcover
  holomorphic i j := A.holomorphic (f i) (f j)
  weight i := A.weight (f i)
  smooth i := A.smooth (f i)
  positive i z hz := A.positive (f i) z hz
  transform i j z hz := A.transform (f i) (f j) z hz

theorem AtlasMetric.reindex_weight {c : ι → OpenPartialHomeomorph M ℂ} (A : AtlasMetric c)
    (f : κ → ι) (hcover : ∀ p, ∃ k, p ∈ (c (f k)).source) (i : κ) (z : ℂ) :
    (A.reindex f hcover).weight i z = A.weight (f i) z := rfl

theorem AtlasMetric.reindex_speed {c : ι → OpenPartialHomeomorph M ℂ} (A : AtlasMetric c)
    (f : κ → ι) (hcover : ∀ p, ∃ k, p ∈ (c (f k)).source) (i : κ) (z v : ℂ) :
    (A.reindex f hcover).speed i z v = A.speed (f i) z v := rfl

end ArithCoh.Jorgenson.Degeneration.Conformal
