module
public import RequestProject.Jorgenson.Degeneration.PlumbingCuspNeighborhoodArea

/-! # Original-coordinate exteriors and their actual cusp-neighborhood complements -/
@[expose] public noncomputable section
open Set Topology TopologicalSpace MeasureTheory
open scoped ContDiff
namespace ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.Conformal
variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace ℂ X] [IsManifold complexModel ∞ X]
local instance : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact ℂ X
local instance (B : BaseCharts X) : MeasurableSpace B.puncturedNormalization := borel B.puncturedNormalization
local instance (B : BaseCharts X) : BorelSpace B.puncturedNormalization := ⟨rfl⟩
local instance (B : BaseCharts X) : Nonempty B.puncturedNormalization := puncturedNormalization_nonempty B

/-- The original coordinate exterior W_r on the punctured normalization. -/
def normalizationExteriorAt (B : BaseCharts X) (r : ℝ) : Set B.puncturedNormalization :=
  {x | ((x : X) ∈ B.first.source → r < ‖B.first x‖) ∧
       ((x : X) ∈ B.second.source → r < ‖B.second x‖)}

omit [CompactSpace X] [IsManifold complexModel ∞ X] in
theorem first_coordinate_neighborhood (B : BaseCharts X) (x : B.puncturedNormalization)
    (hx : (x : X) ∈ B.first.source) {R : ℝ} (hR : R ≤ 1) (hn : ‖B.first x‖ < R) :
    x ∈ cuspNeighborhood B false R := by
  have hz0 : B.first x ≠ 0 := by
    intro h
    have he := B.first.left_inv hx
    rw [h] at he
    exact x.property.1 he.symm
  let z : cuspDisk := ⟨B.first x, hz0, hn.trans_le hR⟩
  have hv : firstCuspInclusion B z = x := Subtype.ext (B.first.left_inv hx)
  refine ⟨(z : ℂ), ⟨hz0, hn⟩, ?_⟩
  change firstCuspInclusion B ((cuspDisk.openPartialHomeomorphSubtypeCoe cuspDisk_nonempty).symm z) = x
  have hi := (cuspDisk.openPartialHomeomorphSubtypeCoe cuspDisk_nonempty).left_inv (mem_univ z)
  exact (congrArg (firstCuspInclusion B) hi).trans hv

omit [CompactSpace X] [IsManifold complexModel ∞ X] in
theorem second_coordinate_neighborhood (B : BaseCharts X) (x : B.puncturedNormalization)
    (hx : (x : X) ∈ B.second.source) {R : ℝ} (hR : R ≤ 1) (hn : ‖B.second x‖ < R) :
    x ∈ cuspNeighborhood B true R := by
  have hz0 : B.second x ≠ 0 := by
    intro h
    have he := B.second.left_inv hx
    rw [h] at he
    exact x.property.2 he.symm
  let z : cuspDisk := ⟨B.second x, hz0, hn.trans_le hR⟩
  have hv : secondCuspInclusion B z = x := Subtype.ext (B.second.left_inv hx)
  refine ⟨(z : ℂ), ⟨hz0, hn⟩, ?_⟩
  change secondCuspInclusion B ((cuspDisk.openPartialHomeomorphSubtypeCoe cuspDisk_nonempty).symm z) = x
  have hi := (cuspDisk.openPartialHomeomorphSubtypeCoe cuspDisk_nonempty).left_inv (mem_univ z)
  exact (congrArg (secondCuspInclusion B) hi).trans hv

omit [CompactSpace X] [IsManifold complexModel ∞ X] in
/-- The complement of the original exterior lies in the actual slightly larger cusp chart images. -/
theorem normalizationExteriorAt_compl_subset (B : BaseCharts X) {r R : ℝ}
    (hrR : r < R) (hR : R ≤ 1) :
    (normalizationExteriorAt B r)ᶜ ⊆ cuspNeighborhood B false R ∪ cuspNeighborhood B true R := by
  classical
  intro x hx
  by_cases hf : (x : X) ∈ B.first.source ∧ ‖B.first x‖ ≤ r
  · exact Or.inl (first_coordinate_neighborhood B x hf.1 hR (hf.2.trans_lt hrR))
  · have hg : (x : X) ∈ B.second.source ∧ ‖B.second x‖ ≤ r := by
      by_contra h
      apply hx
      constructor
      · intro hxf
        exact lt_of_not_ge (fun hn => hf ⟨hxf, hn⟩)
      · intro hxg
        exact lt_of_not_ge (fun hn => h ⟨hxg, hn⟩)
    exact Or.inr (second_coordinate_neighborhood B x hg.1 hR (hg.2.trans_lt hrR))

/-- The numerical one-node comparison holds for the complement of the ORIGINAL W_r exterior. -/
theorem normalizationExteriorAt_area_comparison (B : BaseCharts X)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
    (A : AtlasMetric (baseMetricChart (X := X)))
    {T : ℝ} (hT : 0 < T) (hpi : 2 * Real.pi ≤ T)
    (hr : Real.exp (-T) ≤ (1 / 4 : ℝ)) :
    cuspGlobalArea B hfirst hsecond A (normalizationExteriorAt B (Real.exp (-T) / 2))ᶜ ≤
      ENNReal.ofReal (2 - 2 * Real.pi / Real.log (Real.exp (-T) / 2)) := by
  have he := Real.exp_pos (-T)
  have hv : 0 ≤ 2 * Real.pi / T := div_nonneg (by positivity) hT.le
  have hs := normalizationExteriorAt_compl_subset B
    (show Real.exp (-T) / 2 < Real.exp (-T) by linarith)
    (hr.trans (by norm_num : (1 / 4 : ℝ) ≤ 1))
  have hd : 4 * Real.pi / T ≤ 2 := (div_le_iff₀ hT).mpr (by nlinarith)
  have hl : Real.log (Real.exp (-T) / 2) < 0 :=
    Real.log_neg (by positivity) (by linarith)
  have hneg : 2 * Real.pi / Real.log (Real.exp (-T) / 2) ≤ 0 :=
    div_nonpos_of_nonneg_of_nonpos (by positivity) hl.le
  calc
    _ ≤ cuspGlobalArea B hfirst hsecond A
      (cuspNeighborhood B false (Real.exp (-T)) ∪ cuspNeighborhood B true (Real.exp (-T))) := measure_mono hs
    _ ≤ cuspGlobalArea B hfirst hsecond A (cuspNeighborhood B false (Real.exp (-T))) +
      cuspGlobalArea B hfirst hsecond A (cuspNeighborhood B true (Real.exp (-T))) := measure_union_le _ _
    _ = ENNReal.ofReal (4 * Real.pi / T) := by
      rw [cuspNeighborhood_area B hfirst hsecond A false hT hr,
        cuspNeighborhood_area B hfirst hsecond A true hT hr, ← ENNReal.ofReal_add hv hv]
      congr 1
      ring
    _ ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal hd
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)

/-- A suitable positive original epsilon is PRODUCED for the one-node native area comparison. -/
theorem exists_normalization_area_comparison (B : BaseCharts X)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
    (A : AtlasMetric (baseMetricChart (X := X))) :
    ∃ ε : ℝ, 0 < ε ∧ 2 * ε ≤ 1 / 4 ∧
      cuspGlobalArea B hfirst hsecond A (normalizationExteriorAt B (2 * ε))ᶜ ≤
        ENNReal.ofReal (2 - 2 * Real.pi / Real.log (2 * ε)) := by
  let T := max (2 * Real.pi) (Real.log 4) + 1
  have hT : 0 < T := by
    dsimp [T]
    linarith [le_max_left (2 * Real.pi) (Real.log 4), Real.pi_pos]
  have hpi : 2 * Real.pi ≤ T := by
    dsimp [T]
    linarith [le_max_left (2 * Real.pi) (Real.log 4)]
  have hlog : Real.log 4 ≤ T := by
    dsimp [T]
    linarith [le_max_right (2 * Real.pi) (Real.log 4)]
  have hr : Real.exp (-T) ≤ (1 / 4 : ℝ) := by
    have he : Real.exp (-Real.log 4) = (1 / 4 : ℝ) := by
      rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 4)]
      norm_num
    rw [← he]
    exact Real.exp_le_exp.mpr (neg_le_neg hlog)
  let ε := Real.exp (-T) / 4
  have heq : 2 * ε = Real.exp (-T) / 2 := by dsimp [ε]; ring
  refine ⟨ε, by dsimp [ε]; positivity, ?_, ?_⟩
  · rw [heq]
    linarith [Real.exp_pos (-T)]
  · rw [heq]
    exact normalizationExteriorAt_area_comparison B hfirst hsecond A hT hpi hr

end ArithCoh.Jorgenson.Degeneration.Plumbing
