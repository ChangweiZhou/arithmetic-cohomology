module

public import RequestProject.Jorgenson.Degeneration.PlumbingTotalHausdorff
public import RequestProject.Jorgenson.Degeneration.GluingHomeomorph
public import RequestProject.Jorgenson.Degeneration.PlumbingConnected
public import Mathlib.Topology.LocalAtTarget

/-! # The nonzero total fibers are the original plumbing fibers

Both pieces embed openly into a fiber of the total projection. Their exact
overlap is the already constructed single-parameter plumbing identification.
The gluing universal property yields an explicit homeomorphism, so no second
unrelated family of compact surfaces is introduced.
-/

@[expose] public noncomputable section

open Set Topology

namespace ArithCoh.Jorgenson.Degeneration.Plumbing

variable {X : Type*} [TopologicalSpace X] [T2Space X]

def exteriorSliceHomeomorph (B : BaseCharts X) (q : nodeParameterDisk) :
    B.exterior ≃ₜ {x : B.exterior × nodeParameterDisk // x.2 = q} where
  toFun x := ⟨(x, q), rfl⟩
  invFun x := x.val.1
  left_inv _ := rfl
  right_inv x := Subtype.ext (Prod.ext rfl x.property.symm)
  continuous_toFun := (continuous_id.prodMk continuous_const).subtype_mk _
  continuous_invFun := continuous_fst.comp continuous_subtype_val

def exteriorTotalFiberInclusion (B : BaseCharts X) (q : nodeParameterDisk)
    (x : B.exterior) : TotalFiber B q := ⟨totalExteriorInclusion B (x, q), rfl⟩

def nodeTotalFiberInclusion (B : BaseCharts X) (q : nodeParameterDisk)
    (p : NodeFiber q) : TotalFiber B q := ⟨totalNeckInclusion B p.val, p.property⟩

def neckTotalFiberInclusion (B : BaseCharts X) (τ : Parameter) (z : τ.neck) :
    TotalFiber B τ.toNodeParameter := nodeTotalFiberInclusion B τ.toNodeParameter (neckToNodeFiber τ z)

theorem exteriorTotalFiber_openEmbedding (B : BaseCharts X) (q : nodeParameterDisk) :
    IsOpenEmbedding (exteriorTotalFiberInclusion B q) :=
  ((totalExterior_openEmbedding B).restrictPreimage {p | totalProjection B p = q}).comp
    (exteriorSliceHomeomorph B q).isOpenEmbedding

theorem nodeTotalFiber_openEmbedding (B : BaseCharts X) (q : nodeParameterDisk) :
    IsOpenEmbedding (nodeTotalFiberInclusion B q) :=
  (totalNeck_openEmbedding B).restrictPreimage {p | totalProjection B p = q}

theorem neckTotalFiber_openEmbedding (B : BaseCharts X) (τ : Parameter) :
    IsOpenEmbedding (neckTotalFiberInclusion B τ) :=
  (nodeTotalFiber_openEmbedding B τ.toNodeParameter).comp (neckNodeFiberHomeomorph τ).isOpenEmbedding

theorem totalFiber_overlap_relation (B : BaseCharts X) (τ : Parameter) (x : B.exterior) (z : τ.neck) :
    exteriorTotalFiberInclusion B τ.toNodeParameter x = neckTotalFiberInclusion B τ z ↔
      x ∈ (overlap B τ).source ∧ overlap B τ x = z := by
  rw [Subtype.ext_iff]
  change totalExteriorInclusion B (x, τ.toNodeParameter) =
    totalNeckInclusion B (neckToNodeFiber τ z).val ↔ _
  unfold totalExteriorInclusion totalNeckInclusion
  rw [OpenGluing.left_eq_right, totalOverlap_graph, overlap_graph]
  rw [(neckToNodeFiber τ z).property]
  simp only [and_true]
  rfl

theorem totalFiber_cover (B : BaseCharts X) (τ : Parameter) (p : TotalFiber B τ.toNodeParameter) :
    (∃ x, exteriorTotalFiberInclusion B τ.toNodeParameter x = p) ∨
      ∃ z, neckTotalFiberInclusion B τ z = p := by
  rcases totalCover B p.val with ⟨⟨x, q⟩, he⟩ | ⟨y, he⟩
  · have hq : q = τ.toNodeParameter := by
      rw [← p.property, ← he, totalProjection_exterior]
    subst q
    exact Or.inl ⟨x, Subtype.ext he⟩
  · have hq : nodeProjection y = τ.toNodeParameter := by
      rw [← p.property, ← he, totalProjection_neck]
    let v : NodeFiber τ.toNodeParameter := ⟨y, hq⟩
    let z := (neckNodeFiberHomeomorph τ).symm v
    have hz : neckToNodeFiber τ z = v := (neckNodeFiberHomeomorph τ).apply_symm_apply v
    refine Or.inr ⟨z, Subtype.ext ?_⟩
    change totalNeckInclusion B (neckToNodeFiber τ z).val = p.val
    rw [hz]
    exact he

/-- The fibers used for all metric and core results are exactly the
nonzero fibers of the constructed Hausdorff total smoothing space. -/
def fiberTotalHomeomorph (B : BaseCharts X) (τ : Parameter) :
    Fiber B τ ≃ₜ TotalFiber B τ.toNodeParameter :=
  OpenGluing.homeomorphOfCover (overlap B τ) (exteriorTotalFiber_openEmbedding B τ.toNodeParameter)
    (neckTotalFiber_openEmbedding B τ) (totalFiber_overlap_relation B τ) (totalFiber_cover B τ)

theorem fiberTotalHomeomorph_exterior (B : BaseCharts X) (τ : Parameter) (x : B.exterior) :
    fiberTotalHomeomorph B τ (exteriorInclusion B τ x) =
      exteriorTotalFiberInclusion B τ.toNodeParameter x := rfl

theorem fiberTotalHomeomorph_neck (B : BaseCharts X) (τ : Parameter) (z : τ.neck) :
    fiberTotalHomeomorph B τ (neckInclusion B τ z) = neckTotalFiberInclusion B τ z := rfl

instance totalNonzeroFiberCompact (B : BaseCharts X) (τ : Parameter) [CompactSpace X] :
    CompactSpace (TotalFiber B τ.toNodeParameter) := (fiberTotalHomeomorph B τ).compactSpace

instance totalNonzeroFiberConnected (B : BaseCharts X) (τ : Parameter) [PreconnectedSpace X] :
    ConnectedSpace (TotalFiber B τ.toNodeParameter) :=
  (fiberTotalHomeomorph B τ).surjective.connectedSpace (fiberTotalHomeomorph B τ).continuous

end ArithCoh.Jorgenson.Degeneration.Plumbing
