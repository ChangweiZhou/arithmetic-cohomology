module

public import RequestProject.Jorgenson.Degeneration.PlumbingHolomorphic
public import RequestProject.Jorgenson.Surface.HolAtlasCore
public import RequestProject.Jorgenson.Degeneration.ConformalAtlasMetric
public import RequestProject.Jorgenson.Degeneration.PlumbingCompactness
public import RequestProject.Archimedean.ComplexFibreIsManifold

/-!
# A common interface for compact Riemann surfaces: finite holomorphic atlases

The analytic theory on this branch (resolvent, heat kernel, Seeley expansion, zeta
determinants, Polyakov, Deligne's torsion metric) is built on X_σ (the complex fibre of
an arithmetic curve) but uses X_σ only through a finite holomorphic chart cover, a
partition of unity, an area density with the |φ'|² transition law, and a line metric.
Codex's plumbing fibres (`Degeneration.Plumbing.Fiber B τ`) carry the same structure.

This file fixes the shared interface `FiniteHolAtlas M`: finitely many charts to ℂ covering M
with holomorphic transitions (Codex's `Conformal.transition` and `complexGroupoid`); area
densities on it are Codex's `Conformal.AtlasMetric`. Every compact complex manifold (in
Mathlib's sense) has one (`FiniteHolAtlas.ofCompactManifold`), so both X_σ
(`complexFibre_isManifold`) and the plumbing fibres (`fiber_isManifold`) are instances
(`ofComplexFibre`, `ofPlumbingFiber`). The analytic stack is to be restated over this
interface so that it applies to Codex's degenerating family.
-/

@[expose] public noncomputable section

open Set Topology
open scoped ContDiff Manifold
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.Conformal

universe u

namespace ArithCoh.Jorgenson.Surface

-- `FiniteHolAtlas` and `ofCompactManifold` live in `Surface/HolAtlasCore.lean`.

namespace FiniteHolAtlas

variable {M : Type u} [TopologicalSpace M]

/-- X_σ, the complex fibre of an arithmetic curve, has a finite holomorphic atlas. -/
theorem ofComplexFibre {K : Type} [Field K] [NumberField K]
    (C : ArithCoh.Curves.ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
    (hSmooth : AlgebraicGeometry.SmoothOfRelativeDimension 1
      (ArithCoh.Archimedean.genericFibreMap C)) :
    letI := ArithCoh.Archimedean.complexRationalPointTopology C σ
    [CompactSpace (ArithCoh.Archimedean.ComplexRationalPoint C σ)] →
    Nonempty (FiniteHolAtlas (ArithCoh.Archimedean.ComplexRationalPoint C σ)) := by
  letI := ArithCoh.Archimedean.complexRationalPointTopology C σ
  letI := ArithCoh.Archimedean.complexFibreChartedSpace C σ hSmooth
  intro _
  haveI : IsManifold complexModel ω (ArithCoh.Archimedean.ComplexRationalPoint C σ) :=
    ArithCoh.Archimedean.complexFibre_isManifold C σ hSmooth
  haveI : IsManifold complexModel ∞ (ArithCoh.Archimedean.ComplexRationalPoint C σ) :=
    IsManifold.of_le (by exact le_top)
  obtain ⟨S, -⟩ := ofCompactManifold (M := ArithCoh.Archimedean.ComplexRationalPoint C σ)
  exact ⟨S⟩

/-- Codex's plumbing fibres have a finite holomorphic atlas made of their constructed charts. -/
theorem ofPlumbingFiber {X : Type u} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold complexModel ∞ X] [CompactSpace X]
    (B : BaseCharts X) (τ : Parameter)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X) :
    letI := fiberChartedSpace B τ
    ∃ S : FiniteHolAtlas (Fiber B τ), ∀ i, S.chart i ∈ atlas ℂ (Fiber B τ) := by
  letI := fiberChartedSpace B τ
  haveI := fiber_isManifold B τ hfirst hsecond
  exact ofCompactManifold

end FiniteHolAtlas

end ArithCoh.Jorgenson.Surface
