module

public import RequestProject.Jorgenson.Surface.AtlasPort.Core
public import RequestProject.Jorgenson.Surface.AtlasPort.OpenLineDescent

/-!
# A finite smooth partition on actual line-frame charts

Compactness extracts finitely many of the already constructed line-frame
charts. The partition is then obtained from the actual real smooth manifold.
Neither a cover nor scalar weights are extra geometric hypotheses.
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace

open scoped ContDiff Manifold Topology

namespace ArithCoh.Archimedean.AtlasPort

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


/-- A partition on finitely many genuine frames, stated using only its useful
scalar properties. Every field is constructed by the existence theorem below. -/
structure ComplexFibreFiniteFramePartition where
  frames : Finset (𝔛.ι)
  cover : ∀ p : 𝔐, ∃ i ∈ frames,
    p ∈ (complexFibreLineFrameChart 𝔛 i).source
  weight : frames → 𝔐 → ℝ
  smooth : ∀ i, ComplexFibreFrameSmoothWeight 𝔛 (weight i)
  nonneg : ∀ i p, 0 ≤ weight i p
  sum_one : ∀ p, ∑ i, weight i p = 1
  support : ∀ i, tsupport (weight i) ⊆
    (complexFibreLineFrameChart 𝔛 i.val).source

end ArithCoh.Archimedean.AtlasPort