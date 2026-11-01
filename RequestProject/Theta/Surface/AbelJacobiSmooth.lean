module

public import RequestProject.Theta.Surface.AbelJacobi
public import RequestProject.Theta.Surface.ChartedSpace

/-!
# The Abel–Jacobi map is a holomorphic map of complex manifolds (T7 bookkeeping)

`abelJacobi_contMDiff`: for the complex-manifold structure `atlasChartedSpace S` on `M`
(`ChartedSpace.lean`) and the one on `Jac Ω` (`Jacobian.lean`), the Abel–Jacobi map is
complex-analytic. In a chart it is `abelJacobi_chart_contMDiffAt`, composed with the chart, which is
analytic for the atlas structure.
-/

@[expose] public noncomputable section

open Set
open scoped Manifold ContDiff
open ArithCoh.Jorgenson.Surface

namespace ArithCoh.Theta

universe u w

variable {M : Type u} [TopologicalSpace M] {S : FiniteHolAtlas M}
variable {κ : Type w} [Fintype κ] [DecidableEq κ]

/-- **The Abel–Jacobi map is holomorphic** `M → Jac Ω`. -/
theorem abelJacobi_contMDiff [CompactSpace M] [T2Space M] [PreconnectedSpace M]
    (m : SymplecticMarking S κ) (hN : NormalizedBasisExists S m)
    [Fact (IsSiegel (periodMatrix S m))] (p₀ : M) :
    letI := atlasChartedSpace S
    ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, κ → ℂ) ω (abelJacobi m hN p₀) := by
  letI := atlasChartedSpace S
  haveI := atlasIsManifold S
  intro p
  set i := atlasChartIdx S p
  have hp : p ∈ (S.chart i).source := mem_atlasChartIdx S p
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (S.chart i).open_target _
    ((S.chart i).map_source hp)
  have hg := abelJacobi_chart_contMDiffAt m hN p₀ i hp hball (Metric.mem_ball_self hr)
  have he : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (S.chart i) p :=
    (contMDiffOn_chart (I := 𝓘(ℂ, ℂ)) (n := ω) (x := p)).contMDiffAt
      ((S.chart i).open_source.mem_nhds hp)
  have hcomp := hg.comp p he
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [(S.chart i).open_source.mem_nhds hp] with q hq
  simp only [Function.comp, (S.chart i).left_inv hq]

end ArithCoh.Theta
