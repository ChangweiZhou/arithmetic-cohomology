module

public import RequestProject.Jorgenson.Degeneration.PlumbingTotalFiber

/-! # The two branches of the global central plumbing fiber

Coordinate disks on the normalization map to the two axes of zw=0.
Their maps to the actual total projection's central fiber agree with the
fixed exterior map on the actual overlaps.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace

namespace ArithCoh.Jorgenson.Degeneration.Plumbing

def centralLeftNode (z : Metric.ball (0 : ℂ) 1) : NodeFiber nodeZero := by
  refine ⟨⟨((z : ℂ), 0), ?_⟩, ?_⟩
  · refine ⟨?_, by norm_num, by norm_num⟩
    simpa only [Metric.mem_ball, dist_zero_right] using z.property
  · apply Subtype.ext
    change (z : ℂ) * 0 = 0
    ring

def centralRightNode (z : Metric.ball (0 : ℂ) 1) : NodeFiber nodeZero := by
  refine ⟨⟨(0, (z : ℂ)), ?_⟩, ?_⟩
  · refine ⟨by norm_num, ?_, by norm_num⟩
    simpa only [Metric.mem_ball, dist_zero_right] using z.property
  · apply Subtype.ext
    change (0 : ℂ) * (z : ℂ) = 0
    ring

theorem centralLeftNode_continuous : Continuous centralLeftNode :=
  ((continuous_subtype_val.prodMk continuous_const).subtype_mk _).subtype_mk _

theorem centralRightNode_continuous : Continuous centralRightNode :=
  ((continuous_const.prodMk continuous_subtype_val).subtype_mk _).subtype_mk _

variable {X : Type*} [TopologicalSpace X] [T2Space X]

def coordinateDisk (e : OpenPartialHomeomorph X ℂ) : Opens X :=
  ⟨e.source ∩ e ⁻¹' Metric.ball 0 1, e.isOpen_inter_preimage Metric.isOpen_ball⟩

def diskCoordinate (e : OpenPartialHomeomorph X ℂ) (x : coordinateDisk e) : Metric.ball (0 : ℂ) 1 :=
  ⟨e x, x.property.2⟩

omit [T2Space X] in
theorem diskCoordinate_continuous (e : OpenPartialHomeomorph X ℂ) : Continuous (diskCoordinate e) := by
  apply Continuous.subtype_mk
  exact e.continuousOn.comp_continuous continuous_subtype_val (fun x => x.property.1)

def centralFirstInclusion (B : BaseCharts X) (x : coordinateDisk B.first) : TotalFiber B nodeZero :=
  nodeTotalFiberInclusion B nodeZero (centralLeftNode (diskCoordinate B.first x))

def centralSecondInclusion (B : BaseCharts X) (x : coordinateDisk B.second) : TotalFiber B nodeZero :=
  nodeTotalFiberInclusion B nodeZero (centralRightNode (diskCoordinate B.second x))

theorem centralFirstInclusion_continuous (B : BaseCharts X) : Continuous (centralFirstInclusion B) :=
  (nodeTotalFiber_openEmbedding B nodeZero).continuous.comp
    (centralLeftNode_continuous.comp (diskCoordinate_continuous B.first))

theorem centralSecondInclusion_continuous (B : BaseCharts X) : Continuous (centralSecondInclusion B) :=
  (nodeTotalFiber_openEmbedding B nodeZero).continuous.comp
    (centralRightNode_continuous.comp (diskCoordinate_continuous B.second))

theorem centralExterior_first (B : BaseCharts X) (x : coordinateDisk B.first) (he : (x : X) ∈ B.exterior) :
    exteriorTotalFiberInclusion B nodeZero ⟨x, he⟩ = centralFirstInclusion B x := by
  apply Subtype.ext
  change OpenGluing.left (totalOverlap B) (⟨x, he⟩, nodeZero) =
    OpenGluing.right (totalOverlap B) (centralLeftNode (diskCoordinate B.first x)).val
  apply (OpenGluing.left_eq_right _ _ _).mpr
  apply (totalOverlap_graph B _ _).mpr
  left
  constructor
  · exact (B.first.left_inv x.property.1).symm
  · apply Subtype.ext
    change (0 : ℂ) = B.first x * 0
    ring

theorem centralExterior_second (B : BaseCharts X) (x : coordinateDisk B.second) (he : (x : X) ∈ B.exterior) :
    exteriorTotalFiberInclusion B nodeZero ⟨x, he⟩ = centralSecondInclusion B x := by
  apply Subtype.ext
  change OpenGluing.left (totalOverlap B) (⟨x, he⟩, nodeZero) =
    OpenGluing.right (totalOverlap B) (centralRightNode (diskCoordinate B.second x)).val
  apply (OpenGluing.left_eq_right _ _ _).mpr
  apply (totalOverlap_graph B _ _).mpr
  right
  constructor
  · exact (B.second.left_inv x.property.1).symm
  · apply Subtype.ext
    change (0 : ℂ) = 0 * B.second x
    ring

end ArithCoh.Jorgenson.Degeneration.Plumbing
