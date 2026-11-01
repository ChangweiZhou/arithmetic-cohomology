module

public import RequestProject.Jorgenson.Degeneration.PlumbingTotalOverlap
public import RequestProject.Jorgenson.Degeneration.GluingMap

/-! # The quotient total plumbing family including the nodal parameter

The total space glues the fixed exterior times the small parameter disk to
the open node model. Its projection is descended from the actual piecewise
projections, whose agreement on both sewing branches is proved.

The original nonzero carrier remains `Plumbing.Fiber`; identifying its whole
fiber with this projection's fiber is a separate theorem still to be proved.
-/

@[expose] public noncomputable section

open Set Topology

namespace ArithCoh.Jorgenson.Degeneration.Plumbing

variable {X : Type*} [TopologicalSpace X] [T2Space X]

theorem totalOverlap_first (B : BaseCharts X) (x : B.exterior × nodeParameterDisk)
    (hx : x ∈ (totalFirstBranch B).source) : totalOverlap B x = totalFirstBranch B x := by
  classical
  change (if x ∈ (totalFirstBranch B).source then totalFirstBranch B x else totalSecondBranch B x) = _
  exact if_pos hx

theorem totalOverlap_second (B : BaseCharts X) (x : B.exterior × nodeParameterDisk)
    (hx : x ∈ (totalSecondBranch B).source) : totalOverlap B x = totalSecondBranch B x := by
  classical
  change (if x ∈ (totalFirstBranch B).source then totalFirstBranch B x else totalSecondBranch B x) = _
  exact if_neg (fun h => Set.disjoint_left.mp (total_branch_sources_disjoint B) h hx)

theorem totalFirstBranch_projection (B : BaseCharts X) (x : B.exterior × nodeParameterDisk)
    (hx : x ∈ (totalFirstBranch B).source) : nodeProjection (totalFirstBranch B x) = x.2 := by
  apply Subtype.ext
  change (totalFirstBranch B x).val.1 * (totalFirstBranch B x).val.2 = (x.2 : ℂ)
  rw [totalFirstBranch_apply B x hx]
  have hz : B.first x.1 ≠ 0 := norm_pos_iff.mp (by
    linarith [B.exterior_norm_first x.1 (totalFirstBranch_source B x hx).1])
  field_simp

theorem totalSecondBranch_projection (B : BaseCharts X) (x : B.exterior × nodeParameterDisk)
    (hx : x ∈ (totalSecondBranch B).source) : nodeProjection (totalSecondBranch B x) = x.2 := by
  apply Subtype.ext
  change (totalSecondBranch B x).val.1 * (totalSecondBranch B x).val.2 = (x.2 : ℂ)
  rw [totalSecondBranch_apply B x hx]
  have hz : B.second x.1 ≠ 0 := norm_pos_iff.mp (by
    linarith [B.exterior_norm_second x.1 (totalSecondBranch_source B x hx).1])
  field_simp

theorem totalOverlap_projection (B : BaseCharts X) (x : B.exterior × nodeParameterDisk)
    (hx : x ∈ (totalOverlap B).source) : x.2 = nodeProjection (totalOverlap B x) := by
  change x ∈ (totalFirstBranch B).source ∪ (totalSecondBranch B).source at hx
  rcases hx with hx | hx
  · rw [totalOverlap_first B x hx, totalFirstBranch_projection B x hx]
  · rw [totalOverlap_second B x hx, totalSecondBranch_projection B x hx]

/-- Actual quotient total space of the plumbing construction. -/
def TotalSpace (B : BaseCharts X) := OpenGluing.Space (totalOverlap B)

instance totalSpaceTopology (B : BaseCharts X) : TopologicalSpace (TotalSpace B) :=
  inferInstanceAs (TopologicalSpace (OpenGluing.Space (totalOverlap B)))

def totalExteriorInclusion (B : BaseCharts X) : B.exterior × nodeParameterDisk → TotalSpace B :=
  OpenGluing.left (totalOverlap B)

def totalNeckInclusion (B : BaseCharts X) : nodeTotalDomain → TotalSpace B :=
  OpenGluing.right (totalOverlap B)

def totalProjection (B : BaseCharts X) : TotalSpace B → nodeParameterDisk :=
  OpenGluing.gluedMap (totalOverlap B) Prod.snd nodeProjection (totalOverlap_projection B)

theorem totalExterior_openEmbedding (B : BaseCharts X) : IsOpenEmbedding (totalExteriorInclusion B) :=
  OpenGluing.left_openEmbedding _

theorem totalNeck_openEmbedding (B : BaseCharts X) : IsOpenEmbedding (totalNeckInclusion B) :=
  OpenGluing.right_openEmbedding _

theorem totalCover (B : BaseCharts X) (p : TotalSpace B) :
    (∃ x, totalExteriorInclusion B x = p) ∨ ∃ z, totalNeckInclusion B z = p :=
  OpenGluing.cover _ p

theorem totalProjection_exterior (B : BaseCharts X) (x : B.exterior × nodeParameterDisk) :
    totalProjection B (totalExteriorInclusion B x) = x.2 := rfl

theorem totalProjection_neck (B : BaseCharts X) (p : nodeTotalDomain) :
    totalProjection B (totalNeckInclusion B p) = nodeProjection p := rfl

theorem totalProjection_continuous (B : BaseCharts X) : Continuous (totalProjection B) :=
  OpenGluing.gluedMap_continuous _ _ _ _ continuous_snd nodeProjection_continuous

/-- Fibers of the constructed total projection, including the central fiber. -/
abbrev TotalFiber (B : BaseCharts X) (τ : nodeParameterDisk) :=
  {p : TotalSpace B // totalProjection B p = τ}

/-- The ordinary node in the actual quotient total space. -/
def centralNode (B : BaseCharts X) : TotalSpace B :=
  totalNeckInclusion B ⟨(0, 0), by norm_num [nodeTotalDomain]⟩

theorem centralNode_projection (B : BaseCharts X) : totalProjection B (centralNode B) = nodeZero := by
  apply Subtype.ext
  change (0 : ℂ) * 0 = 0
  ring

end ArithCoh.Jorgenson.Degeneration.Plumbing
