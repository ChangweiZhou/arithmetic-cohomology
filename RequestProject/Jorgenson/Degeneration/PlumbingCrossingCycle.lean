module

public import RequestProject.Jorgenson.Degeneration.PlumbingExteriorChains
public import RequestProject.Jorgenson.Degeneration.PlumbingNeckCrossing

/-! # An actual closed crossing cycle in the original plumbing surface

Fixed cut points lie in the quarter-disk exterior. The logarithmic neck path
joins their actual quotient images, and any joined fixed exterior chart arc
with the opposite endpoints closes it to a genuine continuous loop.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace

namespace ArithCoh.Jorgenson.Degeneration.Plumbing

open ArithCoh.Jorgenson.Surface Differentials Conformal

universe u
variable {X : Type u} [TopologicalSpace X] [T2Space X]

theorem BaseCharts.second_outer_mem_exterior (B : BaseCharts X) {x : X}
    (hx : x ∈ B.second.source) (hr : (1 / 4 : ℝ) < ‖B.second x‖) : x ∈ B.exterior := by
  rintro (h | h)
  · exact Set.disjoint_left.mp B.disjoint (deletedDisk_subset_source B.first B.first_disk h) hx
  · rcases h with ⟨z, hz, heq⟩
    have hn : ‖z‖ ≤ (1 / 4 : ℝ) := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    rw [← heq, B.second.right_inv (quarter_disk_subset B.second_disk hz)] at hr
    linarith

omit [T2Space X] in
theorem cut_mem_target (e : OpenPartialHomeomorph X ℂ)
    (he : Metric.closedBall (0 : ℂ) 1 ⊆ e.target) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    (r : ℂ) ∈ e.target := by
  apply he
  simpa only [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hr] using hr1.le

def firstCutPoint (B : BaseCharts X) (r : ℝ) (hr : 1 / 4 < r) (hr1 : r < 1) : B.exterior := by
  have hr0 : 0 < r := by linarith
  have hz := cut_mem_target B.first B.first_disk hr0 hr1
  exact ⟨B.first.symm r, B.first_outer_mem_exterior (B.first.map_target hz) (by
    rw [B.first.right_inv hz, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
    exact hr)⟩

def secondCutPoint (B : BaseCharts X) (r : ℝ) (hr : 1 / 4 < r) (hr1 : r < 1) : B.exterior := by
  have hr0 : 0 < r := by linarith
  have hz := cut_mem_target B.second B.second_disk hr0 hr1
  exact ⟨B.second.symm r, B.second_outer_mem_exterior (B.second.map_target hz) (by
    rw [B.second.right_inv hz, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
    exact hr)⟩

@[simp] theorem firstCutPoint_coordinate (B : BaseCharts X) (r : ℝ) (hr : 1 / 4 < r) (hr1 : r < 1) :
    B.first (firstCutPoint B r hr hr1) = r :=
  B.first.right_inv (cut_mem_target B.first B.first_disk (by linarith) hr1)

@[simp] theorem secondCutPoint_coordinate (B : BaseCharts X) (r : ℝ) (hr : 1 / 4 < r) (hr1 : r < 1) :
    B.second (secondCutPoint B r hr hr1) = r :=
  B.second.right_inv (cut_mem_target B.second B.second_disk (by linarith) hr1)

theorem firstCutPoint_branch (B : BaseCharts X) (τ : Parameter)
    (r : ℝ) (hr : 1 / 4 < r) (hr1 : r < 1) :
    firstCutPoint B r hr hr1 ∈ (firstBranch B τ).source := by
  apply firstBranch_mem_source
  · exact B.first.map_target (cut_mem_target B.first B.first_disk (by linarith) hr1)
  · rw [firstCutPoint_coordinate, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < r)]
    exact hr1

theorem secondCutPoint_branch (B : BaseCharts X) (τ : Parameter)
    (r : ℝ) (hr : 1 / 4 < r) (hr1 : r < 1) :
    secondCutPoint B r hr hr1 ∈ (secondBranch B τ).source := by
  apply secondBranch_mem_source
  · exact B.second.map_target (cut_mem_target B.second B.second_disk (by linarith) hr1)
  · rw [secondCutPoint_coordinate, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < r)]
    exact hr1

def neckCrossingPath (B : BaseCharts X) (τ : Parameter)
    (r : ℝ) (hr : 1 / 4 < r) (hr1 : r < 1) :
    Path (exteriorInclusion B τ (firstCutPoint B r hr hr1))
      (exteriorInclusion B τ (secondCutPoint B r hr hr1)) where
  toFun t := neckInclusion B τ ⟨neckCrossing τ r t,
    neckCrossing_mem τ r (by linarith) hr1 (by linarith [τ.small]) t.property⟩
  continuous_toFun := (neck_openEmbedding B τ).continuous.comp
    (((neckCrossing_smooth τ r).continuous.comp continuous_subtype_val).subtype_mk _)
  source' := by
    rw [glue_first B τ _ (firstCutPoint_branch B τ r hr hr1)]
    apply congrArg (neckInclusion B τ)
    apply Subtype.ext
    change neckCrossing τ r 0 = (firstBranch B τ (firstCutPoint B r hr hr1) : ℂ)
    rw [neckCrossing_zero τ r (by linarith), firstBranch_apply B τ _ (firstCutPoint_branch B τ r hr hr1),
      firstCutPoint_coordinate]
  target' := by
    rw [glue_second B τ _ (secondCutPoint_branch B τ r hr hr1)]
    apply congrArg (neckInclusion B τ)
    apply Subtype.ext
    change neckCrossing τ r 1 = (secondBranch B τ (secondCutPoint B r hr hr1) : ℂ)
    rw [neckCrossing_one τ r (by linarith), secondBranch_apply B τ _ (secondCutPoint_branch B τ r hr hr1),
      secondCutPoint_coordinate]

def crossingCyclePath (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X)
    (r : ℝ) (hr : 1 / 4 < r) (hr1 : r < 1)
    {n : ℕ} (C : ChartChain (openAtlas S B.exterior B.exterior_nonempty) n)
    (hstart : C.start = secondCutPoint B r hr hr1)
    (hfinish : C.finish = firstCutPoint B r hr hr1) :
    Path (exteriorInclusion B τ (secondCutPoint B r hr hr1))
      (exteriorInclusion B τ (secondCutPoint B r hr hr1)) := by
  let p : Path (exteriorInclusion B τ (secondCutPoint B r hr hr1))
      (exteriorInclusion B τ (firstCutPoint B r hr hr1)) := by
    simpa only [hstart, hfinish] using C.path.map (exterior_openEmbedding B τ).continuous
  exact p.trans (neckCrossingPath B τ r hr hr1)

end ArithCoh.Jorgenson.Degeneration.Plumbing
