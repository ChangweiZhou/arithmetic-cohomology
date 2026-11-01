module

public import RequestProject.Theta.Core.Sections
public import Mathlib.Analysis.Analytic.ChangeOrigin

/-!
# A finite holomorphic atlas as a complex manifold (T5 sub-plan, step H0)

* `atlasChartedSpace S : ChartedSpace ℂ M`: atlas `range S.chart`; the chart at `p`
  is a chosen chart of `S` whose source contains `p`;
* `atlasIsManifold S`: with this structure `M` is a complex-analytic manifold
  (`IsManifold 𝓘(ℂ) ω M`), since the transitions are holomorphic, hence analytic.

This makes Mathlib's manifold library (smooth partitions of unity, bump functions, `MDifferentiable`)
available on any `FiniteHolAtlas`. It is the converse of Jorgenson's `ofCompactManifold`.
-/

@[expose] public noncomputable section

open Set
open scoped Manifold ContDiff

namespace ArithCoh.Theta

open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
  ArithCoh.Jorgenson.Degeneration.Plumbing

universe u

variable {M : Type u} [TopologicalSpace M] (S : FiniteHolAtlas M)

/-- The chosen chart index at `p`. -/
def atlasChartIdx (p : M) : S.ι := (S.cover p).choose

theorem mem_atlasChartIdx (p : M) : p ∈ (S.chart (atlasChartIdx S p)).source :=
  (S.cover p).choose_spec

/-- The charted space structure of a finite holomorphic atlas. -/
def atlasChartedSpace : ChartedSpace ℂ M where
  atlas := range S.chart
  chartAt p := S.chart (atlasChartIdx S p)
  mem_chart_source p := mem_atlasChartIdx S p
  chart_mem_atlas p := ⟨_, rfl⟩

/-- **A finite holomorphic atlas makes `M` a complex-analytic manifold.** -/
theorem atlasIsManifold :
    letI := atlasChartedSpace S
    IsManifold 𝓘(ℂ, ℂ) ω M := by
  letI := atlasChartedSpace S
  apply isManifold_of_contDiffOn 𝓘(ℂ, ℂ) ω M
  rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
  have h := (analyticOnNhd_of_mem_complexGroupoid (S.holo i j)).contDiffOn (n := ω)
    (transition S.chart i j).open_source.uniqueDiffOn
  simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    Function.comp_id, Function.id_comp, preimage_id, Set.range_id, inter_univ] using h

end ArithCoh.Theta
