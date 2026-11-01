module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# Finite holomorphic atlases: the Mathlib-only core of the shared surface interface

This file contains the shared interface for compact Riemann surfaces used by the Jorgenson
branch (analytic stack, degenerating plumbing families) and by the Faltings branch (classical
theta package). It imports only Mathlib, so either branch can import it alone.

* `Degeneration.Plumbing.complexModel`, `Degeneration.Plumbing.complexGroupoid`: the holomorphic
  model and groupoid.
* `Degeneration.Conformal.transition`: the change of coordinates between two charts.
* `Surface.FiniteHolAtlas M`: finitely many charts to ℂ covering `M`, with holomorphic
  transitions. Compactness, Hausdorffness and connectedness are ordinary typeclasses on `M`.
* `Surface.FiniteHolAtlas.ofCompactManifold`: every compact complex 1-manifold in Mathlib's sense
  has one.

The instances for X_σ (`ofComplexFibre`) and plumbing fibres (`ofPlumbingFiber`) live in
`Surface/HolAtlasSurface.lean`. This file is frozen. Any change is agreed with the Faltings
session first.
-/

@[expose] public noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace ArithCoh.Jorgenson.Degeneration.Plumbing

abbrev complexModel := modelWithCornersSelf ℂ ℂ
abbrev complexGroupoid := contDiffGroupoid ∞ complexModel

end ArithCoh.Jorgenson.Degeneration.Plumbing

namespace ArithCoh.Jorgenson.Degeneration.Conformal

variable {M ι : Type*} [TopologicalSpace M]

/-- The actual change of coordinates between two charts. -/
def transition (c : ι → OpenPartialHomeomorph M ℂ) (i j : ι) := (c i).symm.trans (c j)

end ArithCoh.Jorgenson.Degeneration.Conformal

universe u

namespace ArithCoh.Jorgenson.Surface

open ArithCoh.Jorgenson.Degeneration.Plumbing ArithCoh.Jorgenson.Degeneration.Conformal

/-- A finite holomorphic atlas on a topological space. -/
structure FiniteHolAtlas (M : Type u) [TopologicalSpace M] where
  ι : Type u
  fintype : Fintype ι
  chart : ι → OpenPartialHomeomorph M ℂ
  cover : ∀ p : M, ∃ i, p ∈ (chart i).source
  holo : ∀ i j, transition chart i j ∈ complexGroupoid

namespace FiniteHolAtlas

variable {M : Type u} [TopologicalSpace M]

/-- Every compact complex 1-manifold has a finite holomorphic atlas made of its own charts. -/
theorem ofCompactManifold [ChartedSpace ℂ M] [IsManifold complexModel ∞ M] [CompactSpace M] :
    ∃ S : FiniteHolAtlas M, ∀ i, S.chart i ∈ atlas ℂ M := by
  classical
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun p : M => (chartAt ℂ p).source)
    (fun p => (chartAt ℂ p).open_source) (fun p _ => Set.mem_iUnion.mpr ⟨p, mem_chart_source ℂ p⟩)
  refine ⟨⟨t, inferInstance, fun i => chartAt ℂ (i : M), fun p => ?_, fun i j => ?_⟩,
    fun i => chart_mem_atlas ℂ _⟩
  · obtain ⟨q, hq, hpq⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ p))
    exact ⟨⟨q, hq⟩, hpq⟩
  · exact HasGroupoid.compatible (chart_mem_atlas ℂ _) (chart_mem_atlas ℂ _)

end FiniteHolAtlas

end ArithCoh.Jorgenson.Surface
