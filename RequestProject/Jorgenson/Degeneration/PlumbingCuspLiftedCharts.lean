module

public import RequestProject.Jorgenson.Degeneration.ConformalLiftedChartRestriction

/-! # Actual lifted cusp and exterior charts on the original punctured normalization -/

@[expose] public noncomputable section
open Set Topology TopologicalSpace
namespace ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.Conformal
variable {X : Type*} [TopologicalSpace X] [T2Space X]

theorem puncturedNormalization_nonempty (B : BaseCharts X) : Nonempty B.puncturedNormalization :=
  ⟨firstCuspInclusion B cuspDisk_nonempty.some⟩

/-- The original first cusp coordinate, lifted through its proved actual open embedding. -/
def firstCuspLiftedChart (B : BaseCharts X) : OpenPartialHomeomorph B.puncturedNormalization ℂ :=
  (cuspDisk.openPartialHomeomorphSubtypeCoe cuspDisk_nonempty).lift_openEmbedding
    (firstCusp_openEmbedding B)

/-- The original second cusp coordinate, lifted through its proved actual open embedding. -/
def secondCuspLiftedChart (B : BaseCharts X) : OpenPartialHomeomorph B.puncturedNormalization ℂ :=
  (cuspDisk.openPartialHomeomorphSubtypeCoe cuspDisk_nonempty).lift_openEmbedding
    (secondCusp_openEmbedding B)

/-- This is the SAME first marked chart restricted to its actual cusp image. -/
theorem firstCuspLiftedChart_original (B : BaseCharts X) :
    firstCuspLiftedChart B ≈
      (B.first.subtypeRestr (puncturedNormalization_nonempty B)).restr
        (range (firstCuspInclusion B)) := by
  apply liftedChart_eq_original_restriction
  · intro z
    constructor
    · intro _
      rw [OpenPartialHomeomorph.subtypeRestr_source]
      exact B.first.map_target (cusp_coordinate_target B.first B.first_disk z)
    · intro _
      exact mem_univ _
  · intro z _
    exact (B.first.right_inv (cusp_coordinate_target B.first B.first_disk z)).symm

/-- This is the SAME second marked chart restricted to its actual cusp image. -/
theorem secondCuspLiftedChart_original (B : BaseCharts X) :
    secondCuspLiftedChart B ≈
      (B.second.subtypeRestr (puncturedNormalization_nonempty B)).restr
        (range (secondCuspInclusion B)) := by
  apply liftedChart_eq_original_restriction
  · intro z
    constructor
    · intro _
      rw [OpenPartialHomeomorph.subtypeRestr_source]
      exact B.second.map_target (cusp_coordinate_target B.second B.second_disk z)
    · intro _
      exact mem_univ _
  · intro z _
    exact (B.second.right_inv (cusp_coordinate_target B.second B.second_disk z)).symm

variable [ChartedSpace ℂ X]

/-- Every actual lifted exterior chart is a restriction of the SAME original base chart. -/
theorem cuspExteriorLiftedChart_original (B : BaseCharts X) (i : BaseMetricIndex X) :
    ((i.val.subtypeRestr B.metricExterior_nonempty).lift_openEmbedding
      (cuspExterior_openEmbedding B)) ≈
      (i.val.subtypeRestr (puncturedNormalization_nonempty B)).restr
        (range (cuspExteriorInclusion B)) := by
  apply liftedChart_eq_original_restriction
  · intro x
    rfl
  · intro x _
    rfl

end ArithCoh.Jorgenson.Degeneration.Plumbing
