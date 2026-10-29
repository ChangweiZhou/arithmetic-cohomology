module
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinNeckTransition
public import RequestProject.Jorgenson.Degeneration.SurfaceSpinTransitionProperties
public import RequestProject.Jorgenson.Degeneration.PlumbingDifferentialAtlas

/-! Actual exterior-to-neck spin clutching coefficients from fixed normalization
spin data and the produced plumbing root. No varying spin bundle is assumed. -/
@[expose] public noncomputable section
open Set
namespace ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Surface SpinGeometry
universe u
variable {X : Type u} [TopologicalSpace X] [T2Space X]
variable (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X) (P : SpinAtlas S)
variable (e₁ e₂ : S.ι)

def spinClutching (i : S.ι) (x : B.exterior) : ℂ := by
  classical
  exact if x ∈ (firstBranch B τ).source then P.change i e₁ (x : X)
  else (B.second x / neckSpinRoot τ) * P.change i e₂ (x : X)

theorem spinClutching_first (i : S.ι) (x : B.exterior)
    (hx : x ∈ (firstBranch B τ).source) :
    spinClutching B τ S P e₁ e₂ i x = P.change i e₁ (x : X) := by
  simp only [spinClutching,if_pos hx]

theorem spinClutching_second (i : S.ι) (x : B.exterior)
    (hx : x ∈ (secondBranch B τ).source) :
    spinClutching B τ S P e₁ e₂ i x =
      (B.second x / neckSpinRoot τ) * P.change i e₂ (x : X) := by
  have hn : x ∉ (firstBranch B τ).source :=
    fun h => Set.disjoint_left.mp (branch_sources_disjoint B τ) h hx
  simp only [spinClutching,if_neg hn]

theorem spinClutching_comp (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
    (i j : S.ι) (x : B.exterior)
    (hx : (x : X) ∈ (S.chart i).source ∩ (S.chart j).source)
    (hb : x ∈ (overlap B τ).source) :
    spinClutching B τ S P e₁ e₂ j x * P.change i j (x : X) =
      spinClutching B τ S P e₁ e₂ i x := by
  rw [overlap_source] at hb
  rcases hb with hb | hb
  · rw [spinClutching_first B τ S P e₁ e₂ j x hb,spinClutching_first B τ S P e₁ e₂ i x hb]
    apply P.comp
    refine ⟨hx,?_⟩
    rw [he₁]
    exact (firstBranch_source B τ x hb).1
  · rw [spinClutching_second B τ S P e₁ e₂ j x hb,spinClutching_second B τ S P e₁ e₂ i x hb,mul_assoc]
    rw [P.comp i j e₂ (x : X) ⟨hx,by rw [he₂]; exact (secondBranch_source B τ x hb).1⟩]

theorem spinClutching_ne_zero (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
    (i : S.ι) (x : B.exterior) (hx : (x : X) ∈ (S.chart i).source)
    (hb : x ∈ (overlap B τ).source) : spinClutching B τ S P e₁ e₂ i x ≠ 0 := by
  rw [overlap_source] at hb
  rcases hb with hb | hb
  · rw [spinClutching_first B τ S P e₁ e₂ i x hb]
    apply P.change_ne_zero
    refine ⟨hx,?_⟩
    rw [he₁]
    exact (firstBranch_source B τ x hb).1
  · rw [spinClutching_second B τ S P e₁ e₂ i x hb]
    apply mul_ne_zero
    · apply div_ne_zero _ (neckSpinRoot_ne_zero τ)
      apply norm_ne_zero_iff.mp
      have hh := B.exterior_norm_second x (secondBranch_source B τ x hb).1
      exact ne_of_gt (lt_trans (by norm_num : (0 : ℝ) < 1 / 4) hh)
    · apply P.change_ne_zero
      refine ⟨hx,?_⟩
      rw [he₂]
      exact (secondBranch_source B τ x hb).1

end ArithCoh.Jorgenson.Degeneration.Plumbing
