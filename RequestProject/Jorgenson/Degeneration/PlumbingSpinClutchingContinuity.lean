module
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinClutching

/-! The actual normalization-to-neck spin clutching coefficients are continuous
on every genuine exterior-chart/neck overlap, not a supplied gluing premise. -/
@[expose] public noncomputable section
open Set Topology Filter
namespace ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Surface SpinGeometry
universe u
variable {X : Type u} [TopologicalSpace X] [T2Space X]
variable (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X) (P : SpinAtlas S)
variable (e₁ e₂ : S.ι)

theorem spinClutching_continuousAt_first (he₁ : S.chart e₁ = B.first)
    (i : S.ι) (x : B.exterior) (hi : (x : X) ∈ (S.chart i).source)
    (hx : x ∈ (firstBranch B τ).source) :
    ContinuousAt (spinClutching B τ S P e₁ e₂ i) x := by
  have he : (x : X) ∈ (S.chart e₁).source := by
    rw [he₁]
    exact (firstBranch_source B τ x hx).1
  have hp := (P.change_continuousOn i e₁).continuousAt
    (((S.chart i).open_source.inter (S.chart e₁).open_source).mem_nhds ⟨hi,he⟩)
  have hc : ContinuousAt (fun y : B.exterior => P.change i e₁ (y : X)) x :=
    hp.comp continuous_subtype_val.continuousAt
  apply hc.congr_of_eventuallyEq
  filter_upwards [(firstBranch B τ).open_source.mem_nhds hx] with y hy
  exact spinClutching_first B τ S P e₁ e₂ i y hy

theorem spinClutching_continuousAt_second (he₂ : S.chart e₂ = B.second)
    (i : S.ι) (x : B.exterior) (hi : (x : X) ∈ (S.chart i).source)
    (hx : x ∈ (secondBranch B τ).source) :
    ContinuousAt (spinClutching B τ S P e₁ e₂ i) x := by
  have he : (x : X) ∈ (S.chart e₂).source := by
    rw [he₂]
    exact (secondBranch_source B τ x hx).1
  have hp := (P.change_continuousOn i e₂).continuousAt
    (((S.chart i).open_source.inter (S.chart e₂).open_source).mem_nhds ⟨hi,he⟩)
  have hps : ContinuousAt (fun y : B.exterior => P.change i e₂ (y : X)) x :=
    hp.comp continuous_subtype_val.continuousAt
  have hB := B.second.continuousOn.continuousAt
    (B.second.open_source.mem_nhds ((secondBranch_source B τ x hx).1))
  have hBs : ContinuousAt (fun y : B.exterior => B.second (y : X)) x :=
    hB.comp continuous_subtype_val.continuousAt
  have hc := (hBs.div_const (neckSpinRoot τ)).mul hps
  apply hc.congr_of_eventuallyEq
  filter_upwards [(secondBranch B τ).open_source.mem_nhds hx] with y hy
  exact spinClutching_second B τ S P e₁ e₂ i y hy

theorem spinClutching_continuousOn (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
    (i : S.ι) : ContinuousOn (spinClutching B τ S P e₁ e₂ i)
      ({x : B.exterior | (x : X) ∈ (S.chart i).source} ∩ (overlap B τ).source) := by
  intro x hx
  have hb := hx.2
  rw [overlap_source] at hb
  rcases hb with hb | hb
  · exact (spinClutching_continuousAt_first B τ S P e₁ e₂ he₁ i x hx.1 hb).continuousWithinAt
  · exact (spinClutching_continuousAt_second B τ S P e₁ e₂ he₂ i x hx.1 hb).continuousWithinAt

end ArithCoh.Jorgenson.Degeneration.Plumbing
