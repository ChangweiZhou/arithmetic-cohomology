module

public import RequestProject.Theta.Surface.Stokes

/-!
# Riemann's theorem, layer R5 (continued): chart bumps transported to `M`

Plan step R5 (`docs/Jorgenson/RIEMANN_THEOREM_PLAN.md`): the cutoffs `χ_q` around the zeros of
`θ(AJ(·) − e)` live in charts; `chartPull i b` transports a smooth function `b` compactly supported
in the target of the chart `i` to `M` (zero off the chart).

* `chartPull_symm`: `chartPull i b ∘ φᵢ⁻¹ = b` on the target;
* `chartPull_eq_zero`: it vanishes off `φᵢ⁻¹(K)` (`K ⊇ supp b`);
* **`chartSmooth_chartPull`**: it is smooth in every chart.
-/

@[expose] public noncomputable section

open Set Filter
open scoped Topology ContDiff

set_option linter.unusedSectionVars false

namespace ArithCoh.Theta

open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal

universe u

variable {M : Type u} [TopologicalSpace M] {S : FiniteHolAtlas M}

/-- Transport of a chart function to `M`, zero off the chart. -/
def chartPull (i : S.ι) (b : ℂ → ℝ) : M → ℝ := by
  classical
  exact fun p => if p ∈ (S.chart i).source then b (S.chart i p) else 0

theorem chartPull_symm {i : S.ι} {b : ℂ → ℝ} {z : ℂ} (hz : z ∈ (S.chart i).target) :
    chartPull i b ((S.chart i).symm z) = b z := by
  simp [chartPull, (S.chart i).map_target hz, (S.chart i).right_inv hz]

theorem chartPull_eq_zero {i : S.ι} {b : ℂ → ℝ} {K : Set ℂ} (hbK : ∀ z ∉ K, b z = 0) {p : M}
    (hp : p ∉ (S.chart i).symm '' K) : chartPull i b p = 0 := by
  unfold chartPull
  split_ifs with hs
  · exact hbK _ fun hK => hp ⟨_, hK, (S.chart i).left_inv hs⟩
  · rfl

theorem isCompact_symm_image {i : S.ι} {K : Set ℂ} (hK : IsCompact K)
    (hKt : K ⊆ (S.chart i).target) : IsCompact ((S.chart i).symm '' K) :=
  hK.image_of_continuousOn ((S.chart i).continuousOn_symm.mono hKt)

theorem symm_image_subset_source {i : S.ι} {K : Set ℂ} (hKt : K ⊆ (S.chart i).target) :
    (S.chart i).symm '' K ⊆ (S.chart i).source := by
  rintro _ ⟨z, hz, rfl⟩
  exact (S.chart i).map_target (hKt hz)

/-- **Transported bumps are smooth in every chart.** -/
theorem chartSmooth_chartPull [T2Space M] {i : S.ι} {b : ℂ → ℝ} (hb : ContDiff ℝ ∞ b)
    {K : Set ℂ} (hK : IsCompact K) (hKt : K ⊆ (S.chart i).target) (hbK : ∀ z ∉ K, b z = 0) :
    ChartSmooth S (chartPull i b) := by
  intro j
  refine fun z hz => (ContDiffAt.contDiffWithinAt ?_)
  set K' := (S.chart i).symm '' K
  have hK' : IsCompact K' := isCompact_symm_image hK hKt
  by_cases hs : (S.chart j).symm z ∈ (S.chart i).source
  · set τ := transition S.chart j i
    have hzτ : z ∈ τ.source := ⟨hz, hs⟩
    have hτ : ContDiffAt ℝ ∞ τ z :=
      ((groupoid_contDiff (S.holo j i)).restrict_scalars ℝ).contDiffAt
        (τ.open_source.mem_nhds hzτ)
    refine (hb.contDiffAt.comp z hτ).congr_of_eventuallyEq ?_
    filter_upwards [τ.open_source.mem_nhds hzτ] with w hw
    have hw2 : (S.chart j).symm w ∈ (S.chart i).source := hw.2
    simp only [Function.comp_apply, chartPull, hw2, if_true]
    rfl
  · have hnot : (S.chart j).symm z ∉ K' := fun h => hs (symm_image_subset_source hKt h)
    have hev : ∀ᶠ w in 𝓝 z, (S.chart j).symm w ∉ K' :=
      ((S.chart j).continuousAt_symm hz).preimage_mem_nhds
        (hK'.isClosed.isOpen_compl.mem_nhds hnot)
    refine contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [hev] with w hw
    exact chartPull_eq_zero hbK hw

end ArithCoh.Theta
