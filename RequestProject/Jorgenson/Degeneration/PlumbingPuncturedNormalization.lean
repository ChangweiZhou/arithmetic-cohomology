module

public import RequestProject.Jorgenson.Degeneration.PlumbingCuspBranchMetric

/-! # The actual punctured normalization and its original cusp-chart cover -/

@[expose] public noncomputable section
open Set Topology TopologicalSpace
namespace ArithCoh.Jorgenson.Degeneration.Plumbing
variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- Remove exactly the two original marked points from the normalization. -/
def BaseCharts.puncturedNormalization (B : BaseCharts X) : Opens X :=
  ⟨{x | x ≠ B.first.symm 0 ∧ x ≠ B.second.symm 0},
    isOpen_compl_singleton.inter isOpen_compl_singleton⟩

omit [T2Space X] in
theorem cusp_coordinate_target (e : OpenPartialHomeomorph X ℂ)
    (hd : Metric.closedBall (0 : ℂ) 1 ⊆ e.target) (z : cuspDisk) : (z : ℂ) ∈ e.target := by
  apply hd
  rw [Metric.mem_closedBall, dist_zero_right]
  exact z.property.2.le

omit [T2Space X] in
theorem inverse_cusp_ne_center (e : OpenPartialHomeomorph X ℂ)
    (hd : Metric.closedBall (0 : ℂ) 1 ⊆ e.target) (z : cuspDisk) :
    e.symm z ≠ e.symm 0 := by
  intro h
  have he := congrArg e h
  rw [e.right_inv (cusp_coordinate_target e hd z),
    e.right_inv (hd (by norm_num [Metric.mem_closedBall]))] at he
  exact z.property.1 he

omit [T2Space X] in
theorem inverse_cusp_ne_other (e f : OpenPartialHomeomorph X ℂ)
    (he : Metric.closedBall (0 : ℂ) 1 ⊆ e.target)
    (hf : Metric.closedBall (0 : ℂ) 1 ⊆ f.target)
    (hdis : Disjoint e.source f.source) (z : cuspDisk) : e.symm z ≠ f.symm 0 := by
  intro h
  exact Set.disjoint_left.mp hdis (e.map_target (cusp_coordinate_target e he z))
    (h ▸ f.map_target (hf (by norm_num [Metric.mem_closedBall])))

/-- The first actual cusp disk maps into the punctured original normalization. -/
def firstCuspInclusion (B : BaseCharts X) (z : cuspDisk) : B.puncturedNormalization :=
  ⟨B.first.symm z, inverse_cusp_ne_center B.first B.first_disk z,
    inverse_cusp_ne_other B.first B.second B.first_disk B.second_disk B.disjoint z⟩

/-- The second actual cusp disk maps into the SAME punctured original normalization. -/
def secondCuspInclusion (B : BaseCharts X) (z : cuspDisk) : B.puncturedNormalization :=
  ⟨B.second.symm z,
    inverse_cusp_ne_other B.second B.first B.second_disk B.first_disk B.disjoint.symm z,
    inverse_cusp_ne_center B.second B.second_disk z⟩

/-- The fixed metric exterior maps into the actual punctured normalization. -/
def cuspExteriorInclusion (B : BaseCharts X) (x : B.metricExterior) : B.puncturedNormalization := by
  refine ⟨x, ?_, ?_⟩
  · intro h
    exact x.property (Or.inl ⟨0, by norm_num [Metric.mem_closedBall], h.symm⟩)
  · intro h
    exact x.property (Or.inr ⟨0, by norm_num [Metric.mem_closedBall], h.symm⟩)

/-- These are actual maps covering every point of the original punctured normalization. -/
theorem puncturedNormalization_cover (B : BaseCharts X) (x : B.puncturedNormalization) :
    (∃ y, cuspExteriorInclusion B y = x) ∨
      (∃ z, firstCuspInclusion B z = x) ∨ ∃ z, secondCuspInclusion B z = x := by
  classical
  by_cases hx : (x : X) ∈ B.metricExterior
  · exact Or.inl ⟨⟨x, hx⟩, rfl⟩
  · have hd : (x : X) ∈ halfDeletedDisk B.first ∪ halfDeletedDisk B.second := by
      by_contra h
      exact hx h
    rcases hd with ⟨z, hz, heq⟩ | ⟨z, hz, heq⟩
    · have hz0 : z ≠ 0 := by
        intro h
        subst z
        exact x.property.1 heq.symm
      have hzn : ‖z‖ ≤ (1 / 2 : ℝ) := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hz
      exact Or.inr (Or.inl ⟨⟨z, hz0, by linarith⟩, Subtype.ext heq⟩)
    · have hz0 : z ≠ 0 := by
        intro h
        subst z
        exact x.property.2 heq.symm
      have hzn : ‖z‖ ≤ (1 / 2 : ℝ) := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hz
      exact Or.inr (Or.inr ⟨⟨z, hz0, by linarith⟩, Subtype.ext heq⟩)

omit [T2Space X] in
/-- The original inverse coordinate is an open embedding on the actual punctured unit disk. -/
theorem inverseCusp_openEmbedding (e : OpenPartialHomeomorph X ℂ)
    (hd : Metric.closedBall (0 : ℂ) 1 ⊆ e.target) :
    IsOpenEmbedding (fun z : cuspDisk => e.symm z) := by
  have hs : (e.symm.subtypeRestr cuspDisk_nonempty).source = univ := by
    rw [OpenPartialHomeomorph.subtypeRestr_source]
    ext z
    simp only [mem_preimage, OpenPartialHomeomorph.symm_source, mem_univ, iff_true]
    exact cusp_coordinate_target e hd z
  exact (e.symm.subtypeRestr cuspDisk_nonempty).to_isOpenEmbedding hs

/-- The first actual cusp chart embeds openly in the punctured normalization. -/
theorem firstCusp_openEmbedding (B : BaseCharts X) : IsOpenEmbedding (firstCuspInclusion B) :=
  IsOpenEmbedding.of_comp _ B.puncturedNormalization.isOpen.isOpenEmbedding_subtypeVal
    (inverseCusp_openEmbedding B.first B.first_disk)

/-- The second actual cusp chart embeds openly in the same punctured normalization. -/
theorem secondCusp_openEmbedding (B : BaseCharts X) : IsOpenEmbedding (secondCuspInclusion B) :=
  IsOpenEmbedding.of_comp _ B.puncturedNormalization.isOpen.isOpenEmbedding_subtypeVal
    (inverseCusp_openEmbedding B.second B.second_disk)

/-- The fixed metric exterior embeds openly in the actual punctured normalization. -/
theorem cuspExterior_openEmbedding (B : BaseCharts X) : IsOpenEmbedding (cuspExteriorInclusion B) :=
  IsOpenEmbedding.of_comp _ B.puncturedNormalization.isOpen.isOpenEmbedding_subtypeVal
    B.metricExterior.isOpen.isOpenEmbedding_subtypeVal

end ArithCoh.Jorgenson.Degeneration.Plumbing
