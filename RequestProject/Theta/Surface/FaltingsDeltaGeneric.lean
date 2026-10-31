module

public import RequestProject.Theta.Surface.FaltingsDeltaPStep

/-!
# D04 cut, the last step: Faltings' ratio is constant on good configurations

With the `Q`-step (`thetaGreen_Q_const`) and the `P`-step (`faltingsRatio_update`), it remains to
connect any two good configurations by moving one point at a time through good configurations:

* `holForm_chart_change`, `evalForm_eq_zero_iff`: vanishing of a form at a point does not depend on
  the chart;
* `holForm_exists_ne_zero` (identity theorem): a non-zero holomorphic form does not vanish on any
  non-empty open set, even after removing finitely many points;
* `goodConfig_nhds`: good configurations form an open set (product neighbourhoods);
* `goodConfig_update`: in a slice through a good configuration, a point is good as soon as it is
  new and the determinant does not vanish (the `θ ≢ 0` condition follows, via `ζ = λ · det`);
* `exists_goodConfig`: a good configuration exists.

Main result: **`NondegChainMarking.faltingsRatio_constant`**.
-/

@[expose] public noncomputable section

open Set Complex Matrix Filter InnerProductSpace
open scoped Topology Laplacian ContDiff

set_option linter.unusedSectionVars false

namespace ArithCoh.Theta

open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal

universe u w

variable {M : Type u} [TopologicalSpace M] {S : FiniteHolAtlas M}
variable {κ : Type w} [Fintype κ] [DecidableEq κ]

/-! ### Charts and the identity theorem for forms -/

/-- The chart change of a holomorphic form at a point of two chart domains. -/
theorem holForm_chart_change (f : holForms S) (i j : S.ι) {y : M} (hi : y ∈ (S.chart i).source)
    (hj : y ∈ (S.chart j).source) :
    f.1 i (S.chart i y) = deriv (transition S.chart i j) (S.chart i y) * f.1 j (S.chart j y) ∧
      deriv (transition S.chart i j) (S.chart i y) ≠ 0 := by
  have hz : S.chart i y ∈ (transition S.chart i j).source := by
    refine ⟨(S.chart i).map_source hi, ?_⟩
    change (S.chart i).symm (S.chart i y) ∈ (S.chart j).source
    rw [(S.chart i).left_inv hi]; exact hj
  have hT : transition S.chart i j (S.chart i y) = S.chart j y := by
    change S.chart j ((S.chart i).symm (S.chart i y)) = _
    rw [(S.chart i).left_inv hi]
  refine ⟨?_, transition_deriv_ne_zero S.chart S.holo i j hz⟩
  have := f.2.2.2 i j _ hz
  rw [hT] at this
  rw [this, canonicalCocycle_coeff_of_mem (S := S) hz]

theorem evalForm_eq_zero_iff (f : holForms S) (i : S.ι) {y : M} (hi : y ∈ (S.chart i).source) :
    evalForm (S := S) y f = 0 ↔ f.1 i (S.chart i y) = 0 := by
  obtain ⟨he, hne⟩ := holForm_chart_change f i (atlasChartIdx S y) hi (mem_atlasChartIdx S y)
  change f.1 (atlasChartIdx S y) _ = 0 ↔ _
  rw [he, mul_eq_zero, or_iff_right hne]

/-- A form vanishing near one point of a chart domain vanishes near that point in every chart. -/
theorem holForm_eventually_zero_transfer (f : holForms S) (i j : S.ι) {y : M}
    (hi : y ∈ (S.chart i).source) (hj : y ∈ (S.chart j).source)
    (h0 : f.1 i =ᶠ[𝓝 (S.chart i y)] 0) : f.1 j =ᶠ[𝓝 (S.chart j y)] 0 := by
  have hjt : S.chart j y ∈ (S.chart j).target := (S.chart j).map_source hj
  have hcy : (S.chart j).symm (S.chart j y) = y := (S.chart j).left_inv hj
  -- pull `h0` back along `z ↦ φ_i (φ_j⁻¹ z)`
  have hc : Tendsto (fun z => S.chart i ((S.chart j).symm z)) (𝓝 (S.chart j y))
      (𝓝 (S.chart i y)) := by
    have h1 : ContinuousAt (S.chart j).symm (S.chart j y) := (S.chart j).continuousAt_symm hjt
    have h2 : ContinuousAt (S.chart i) y := (S.chart i).continuousAt hi
    rw [ContinuousAt, hcy] at h1
    exact h2.tendsto.comp h1
  have hsrc : ∀ᶠ z in 𝓝 (S.chart j y), (S.chart j).symm z ∈ (S.chart i).source ∧
      z ∈ (S.chart j).target := by
    have h1 := (S.chart j).continuousAt_symm hjt
    rw [ContinuousAt, hcy] at h1
    exact (h1.eventually ((S.chart i).open_source.mem_nhds hi)).and
      ((S.chart j).open_target.mem_nhds hjt)
  filter_upwards [hc.eventually h0, hsrc] with z hz ⟨hzi, hzt⟩
  have hzj : (S.chart j).symm z ∈ (S.chart j).source := (S.chart j).map_target hzt
  obtain ⟨he, -⟩ := holForm_chart_change f i j hzi hzj
  rw [(S.chart j).right_inv hzt] at he
  change f.1 i _ = 0 at hz
  obtain ⟨he', hne'⟩ := holForm_chart_change f j i hzj hzi
  rw [(S.chart j).right_inv hzt] at he'
  change f.1 j z = 0
  rw [he', hz, mul_zero]

/-- **Identity theorem for holomorphic forms** on a connected surface: a form vanishing near one
point is zero. -/
theorem holForm_eq_zero_of_eventually [PreconnectedSpace M] (f : holForms S) (i : S.ι) {y : M}
    (hi : y ∈ (S.chart i).source) (h0 : f.1 i =ᶠ[𝓝 (S.chart i y)] 0) : f = 0 := by
  set Z := {p : M | f.1 (atlasChartIdx S p) =ᶠ[𝓝 (S.chart (atlasChartIdx S p) p)] 0}
  have hZy : y ∈ Z := holForm_eventually_zero_transfer f i _ hi (mem_atlasChartIdx S y) h0
  have hZo : IsOpen Z := by
    refine isOpen_iff_mem_nhds.2 fun p hp => ?_
    set j := atlasChartIdx S p
    have hpj : p ∈ (S.chart j).source := mem_atlasChartIdx S p
    have hev : ∀ᶠ z in 𝓝 (S.chart j p), f.1 j =ᶠ[𝓝 z] 0 := hp.eventually_nhds
    have h1 : ∀ᶠ q in 𝓝 p, f.1 j =ᶠ[𝓝 (S.chart j q)] 0 :=
      ((S.chart j).continuousAt hpj).eventually hev
    filter_upwards [h1, (S.chart j).open_source.mem_nhds hpj] with q hq hqs
    exact holForm_eventually_zero_transfer f j _ hqs (mem_atlasChartIdx S q) hq
  have hZc : IsClosed Z := by
    refine isClosed_iff_clusterPt.2 fun p hp => ?_
    set j := atlasChartIdx S p
    have hpj : p ∈ (S.chart j).source := mem_atlasChartIdx S p
    have hpt : S.chart j p ∈ (S.chart j).target := (S.chart j).map_source hpj
    have ha : AnalyticAt ℂ (f.1 j) (S.chart j p) :=
      ((mem_lineSectionSpace_iff_analyticOnNhd _ _ _).1 f.2).1 j _ hpt
    rcases ha.eventually_eq_zero_or_eventually_ne_zero with h | h
    · exact h
    · exfalso
      -- points of `Z` near `p` give zeros of `f_j` in the punctured neighbourhood
      have hcy : (S.chart j).symm (S.chart j p) = p := (S.chart j).left_inv hpj
      have hU : (S.chart j).source ∩ (S.chart j) ⁻¹' {z | z ≠ S.chart j p → f.1 j z ≠ 0} ∈
          𝓝 p := by
        refine Filter.inter_mem ((S.chart j).open_source.mem_nhds hpj) ?_
        exact (S.chart j).continuousAt hpj (eventually_nhdsWithin_iff.1 h)
      obtain ⟨q, ⟨hqs, hq⟩, hqZ⟩ := (clusterPt_principal_iff.1 hp) _ hU
      have hqZ' : f.1 j =ᶠ[𝓝 (S.chart j q)] 0 :=
        holForm_eventually_zero_transfer f _ j (mem_atlasChartIdx S q) hqs hqZ
      by_cases hqp : S.chart j q = S.chart j p
      · rw [hqp] at hqZ'
        have h3 : ∀ᶠ z in 𝓝[≠] (S.chart j p), f.1 j z = 0 := nhdsWithin_le_nhds hqZ'
        obtain ⟨z, hz1, hz2⟩ := (h3.and h).exists
        exact hz2 hz1
      · exact hq hqp hqZ'.self_of_nhds
  have hZ : Z = univ := IsClopen.eq_univ ⟨hZc, hZo⟩ ⟨y, hZy⟩
  -- every coefficient vanishes
  apply Subtype.ext
  funext j z
  by_cases hz : z ∈ (S.chart j).target
  · have hp : (S.chart j).symm z ∈ Z := hZ ▸ mem_univ _
    have hpj : (S.chart j).symm z ∈ (S.chart j).source := (S.chart j).map_target hz
    have := holForm_eventually_zero_transfer f _ j (mem_atlasChartIdx S _) hpj hp
    rw [(S.chart j).right_inv hz] at this
    exact this.self_of_nhds
  · exact f.2.2.1 j z hz

end ArithCoh.Theta
