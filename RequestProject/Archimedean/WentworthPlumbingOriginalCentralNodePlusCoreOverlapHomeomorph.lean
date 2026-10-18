module

public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralNodeFullCoreOverlapCoordinates
public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralNodePlusCoreOverlapIff
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.Maps.Basic

set_option autoImplicit false

/-!
# ACTUAL ORIGINAL POSITIVE NODE/CORE OVERLAP: OPEN IMAGE AND CONTINUOUS INVERSE

The source already constructs the positive relative node-to-old-core
coordinate map on the physical original smoothing annulus |z|>R0:
  (z,w) ↦ (t=zw, originalPlusMarkedChart.symm z).
It was proved jointly continuous, preserved the same true parameter,
and identified the very SAME old sewn point for nonzero t and at zero.

A continuous injective map with an arbitrary source is not an open
embedding. We now construct its exact original CORE image, with no
hypothetical holomorphic family input. For a genuine unchanged positive
full-disk exterior point (t,p) that lies in its old marked chart, put
z=originalPlusMarkedChart(p). Its node-overlap criterion is
  |z|<exp(b_plus) AND |t|<|z| exp(b_minus).
The lower inequality |z|>R0 follows ALREADY from p being outside the
original INITIAL closed marked disk. In particular z≠0.

That domain is OPEN in the ACTUAL original full-disk positive exterior
product by continuity of the old chosen marked chart ON ITS TRUE SOURCE.
The inverse coordinate formula is literally
  (t,p) ↦ (z=oldMarkedChart(p), w=t/z),
with original old chart right/left inverse laws and complex division
continuous since z≠0. Its image really lies in the PREVIOUS original
local node region Ω and original positive annular subset |z|>R0.

We prove these forward/inverse maps compose to the IDENTITY in both
directions. Therefore the node-to-core coordinate map is an ACTUAL
HOMEOMORPHISM onto an OPEN subset of the ORIGINAL positive full-disk
fixed exterior, and hence a genuine IsOpenEmbedding.

This is the first missing full-core pullback theorem for the CORRECTED
five-piece extended family topology. It does not rely on a free
IsOpenEmbedding of the global node attachment.

SOURCE ONLY; no Lean/lake compilation, CI or axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)
variable {a0 : ℝ} (P : OriginalFixedTwoCurvePlumbing σ a0)

local instance positiveNodeCoreCurveTopology :
    TopologicalSpace (ComplexRationalPoint P.plus.C σ) :=
  complexRationalPointTopology P.plus.C σ

/-- Exact original old positive fixed-curve product points (t,p)
lying in the SAME physical complex node/core annular overlap,
expressed with the actual original marked coordinate z(p). -/
def OriginalFixedTwoCurvePlumbing.plusFullCoreNodeOverlap :
    Set P.ExtendedPlusCore :=
  {x | x.2.val ∈ P.plus.originalChart.source ∧
    ‖P.plus.originalChart x.2.val‖ < Real.exp P.plus.b ∧
    ‖x.1.val‖ <
      ‖P.plus.originalChart x.2.val‖ * Real.exp P.minus.b}

/-- The ORIGINAL marked-coordinate partial-chart source is
an OPEN subset of the real unchanged positive projective-curve
full-disk exterior product. -/
theorem OriginalFixedTwoCurvePlumbing.plusFullCoreMarkedSource_isOpen :
    IsOpen {x : P.ExtendedPlusCore |
      x.2.val ∈ P.plus.originalChart.source} := by
  exact P.plus.originalChart.open_source.preimage
    (continuous_subtype_val.comp continuous_snd)

/-- The genuine marked chart is jointly continuous on the
product of the full complex parameter disk with the TRUE
old plus marked-source region, not globally outside its source. -/
theorem OriginalFixedTwoCurvePlumbing.plusFullCoreMarked_continuousOn :
    ContinuousOn
      (fun x : P.ExtendedPlusCore =>
        (x.1.val, P.plus.originalChart x.2.val))
      {x | x.2.val ∈ P.plus.originalChart.source} := by
  have hT : Continuous (fun x : P.ExtendedPlusCore => x.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have hP : Continuous (fun x : P.ExtendedPlusCore => x.2.val) :=
    continuous_subtype_val.comp continuous_snd
  have hZ : ContinuousOn
      (fun x : P.ExtendedPlusCore => P.plus.originalChart x.2.val)
      {x | x.2.val ∈ P.plus.originalChart.source} :=
    P.plus.originalChart.continuousOn.comp hP.continuousOn
      (fun x hx => hx)
  exact hT.continuousOn.prod hZ

/-- The ACTUAL positive old-core overlap is OPEN on the
entire source, including at complex t=0. Only strict original
marked-chart and original reciprocal cutoff inequalities occur. -/
theorem OriginalFixedTwoCurvePlumbing.plusFullCoreNodeOverlap_isOpen :
    IsOpen P.plusFullCoreNodeOverlap := by
  let S : Set P.ExtendedPlusCore :=
    {x | x.2.val ∈ P.plus.originalChart.source}
  let F : P.ExtendedPlusCore → ℂ × ℂ :=
    fun x => (x.1.val, P.plus.originalChart x.2.val)
  let T : Set (ℂ × ℂ) :=
    {v | ‖v.2‖ < Real.exp P.plus.b ∧
      ‖v.1‖ < ‖v.2‖ * Real.exp P.minus.b}
  have hS : IsOpen S := P.plusFullCoreMarkedSource_isOpen
  have hF : ContinuousOn F S := P.plusFullCoreMarked_continuousOn
  have hT : IsOpen T := by
    have h1 :
        IsOpen {v : ℂ × ℂ | ‖v.2‖ < Real.exp P.plus.b} :=
      isOpen_lt (continuous_norm.comp continuous_snd) continuous_const
    have h2 : IsOpen {v : ℂ × ℂ |
        ‖v.1‖ < ‖v.2‖ * Real.exp P.minus.b} :=
      isOpen_lt (continuous_norm.comp continuous_fst)
        ((continuous_norm.comp continuous_snd).mul continuous_const)
    exact h1.inter h2
  change IsOpen (S ∩ F ⁻¹' T)
  exact hF.isOpen_inter_preimage hS hT

/-- The true ORIGINAL marked coordinate of a point in the
full positive exterior AND old marked chart has |z|>R0>0;
this excludes the reciprocal's only analytic pole. -/
theorem OriginalFixedTwoCurvePlumbing.plusFullCoreNodeOverlap_zpos
    (x : P.ExtendedPlusCore)
    (hx : x ∈ P.plusFullCoreNodeOverlap) :
    0 < ‖P.plus.originalChart x.2.val‖ :=
  (Real.exp_pos a0).trans
    (P.plusExterior_chart_norm_gt x.2.val x.2.property hx.1)

/-- Every old PLUS full-core point satisfying the true overlap
inequalities yields an actual original zw=t local smoothing
coordinate point (z=oldMarked(p),w=t/z) with |z|>R0. -/
noncomputable def OriginalFixedTwoCurvePlumbing.plusFullCoreToNode
    (x : {v : P.ExtendedPlusCore // v ∈ P.plusFullCoreNodeOverlap}) :
    {v : P.CentralNodeLocal // v ∈ P.nodePlusCoreDomain} := by
  let t : ℂ := x.val.1.val
  let z : ℂ := P.plus.originalChart x.val.2.val
  have hzPos : 0 < ‖z‖ :=
    P.plusFullCoreNodeOverlap_zpos x.val x.property
  have hzNZ : z ≠ 0 := norm_pos_iff.mp hzPos
  have hwBound : ‖t / z‖ < Real.exp P.minus.b := by
    rw [norm_div]
    exact (div_lt_iff₀ hzPos).mpr x.property.2.2
  have hMul : z * (t / z) = t := by
    rw [mul_comm]
    exact div_mul_cancel₀ t hzNZ
  let zw : P.CentralNodeLocal :=
    ⟨(z,t / z),
      ⟨x.property.2.1,hwBound,by rw [hMul]; exact x.val.1.property⟩⟩
  exact ⟨zw,
    P.plusExterior_chart_norm_gt x.val.2.val x.val.2.property x.property.1⟩

/-- The ACTUAL inverse of the positive node/old-core coordinate
map is continuous in BOTH complex coordinates, including at t=0.
The old marked chart is used only on its genuine open source. -/
theorem OriginalFixedTwoCurvePlumbing.plusFullCoreToNode_continuous :
    Continuous P.plusFullCoreToNode := by
  have hT : Continuous
      (fun x : {v : P.ExtendedPlusCore // v ∈ P.plusFullCoreNodeOverlap} =>
        x.val.1.val) :=
    continuous_subtype_val.comp
      (continuous_fst.comp continuous_subtype_val)
  have hP : Continuous
      (fun x : {v : P.ExtendedPlusCore // v ∈ P.plusFullCoreNodeOverlap} =>
        x.val.2.val) :=
    continuous_subtype_val.comp
      (continuous_snd.comp continuous_subtype_val)
  have hZ : Continuous
      (fun x : {v : P.ExtendedPlusCore // v ∈ P.plusFullCoreNodeOverlap} =>
        P.plus.originalChart x.val.2.val) :=
    P.plus.originalChart.continuousOn.comp_continuous hP
      (fun x => x.property.1)
  have hZnz : ∀ x : {v : P.ExtendedPlusCore //
      v ∈ P.plusFullCoreNodeOverlap},
      P.plus.originalChart x.val.2.val ≠ 0 := by
    intro x
    exact norm_pos_iff.mp
      (P.plusFullCoreNodeOverlap_zpos x.val x.property)
  apply continuous_subtype_mk
  apply continuous_subtype_mk
  exact hZ.prodMk (hT.div hZ hZnz)

/-- The forward original node-to-plus-core coordinate map lands
EXACTLY in the old marked original core overlap, with its
inverse radial condition and no new original point choice. -/
theorem OriginalFixedTwoCurvePlumbing.nodePlusCoreCoordinates_mem_overlap
    (zw : {v : P.CentralNodeLocal // v ∈ P.nodePlusCoreDomain}) :
    P.nodePlusCoreCoordinates zw ∈ P.plusFullCoreNodeOverlap := by
  constructor
  · exact P.plus.originalChart.map_target
      (P.nodePlusCore_z_mem_target zw.val)
  constructor
  · rw [P.nodePlusCoreCoordinates_marked]
    exact zw.val.property.1
  · rw [P.nodePlusCoreCoordinates_parameter,
      P.nodePlusCoreCoordinates_marked,norm_mul]
    have hZpos : 0 < ‖zw.val.val.1‖ :=
      (Real.exp_pos a0).trans zw.property
    exact mul_lt_mul_of_pos_left zw.val.property.2.1 hZpos

/-- Forward then inverse is IDENTICALLY the same unchanged original
positive full-disk curve point and true complex parameter. -/
theorem OriginalFixedTwoCurvePlumbing.nodePlusCoreCoordinates_inverse
    (x : {v : P.ExtendedPlusCore // v ∈ P.plusFullCoreNodeOverlap}) :
    P.nodePlusCoreCoordinates (P.plusFullCoreToNode x) = x.val := by
  apply Prod.ext
  · apply Subtype.ext
    change
      (P.plus.originalChart x.val.2.val) *
        (x.val.1.val / P.plus.originalChart x.val.2.val) =
      x.val.1.val
    rw [mul_comm]
    exact div_mul_cancel₀ _ (norm_pos_iff.mp
      (P.plusFullCoreNodeOverlap_zpos x.val x.property))
  · apply Subtype.ext
    change P.plus.originalChart.symm
      (P.plus.originalChart x.val.2.val) = x.val.2.val
    exact P.plus.originalChart.left_inv x.property.1

/-- Inverse then forward also recovers the literal original
node smoothing point (z,w), with no noncentral restriction. -/
theorem OriginalFixedTwoCurvePlumbing.plusFullCoreToNode_inverse
    (zw : {v : P.CentralNodeLocal // v ∈ P.nodePlusCoreDomain}) :
    P.plusFullCoreToNode
      ⟨P.nodePlusCoreCoordinates zw,
        P.nodePlusCoreCoordinates_mem_overlap zw⟩ = zw := by
  apply Subtype.ext
  apply Subtype.ext
  apply Prod.ext
  · exact P.nodePlusCoreCoordinates_marked zw
  · change
      (zw.val.val.1 * zw.val.val.2) /
        (P.plus.originalChart
          (P.plus.originalChart.symm zw.val.val.1)) =
      zw.val.val.2
    rw [P.plus.originalChart.right_inv
      (P.nodePlusCore_z_mem_target zw.val),mul_comm]
    exact mul_div_cancel_left₀ _
      (P.nodePlusCore_z_ne_zero zw)

/-- The literal old original plus-core overlap set is EXACTLY
the range of the REAL node-to-original-positive-coordinate map. -/
theorem OriginalFixedTwoCurvePlumbing.nodePlusCoreCoordinates_range_eq :
    Set.range P.nodePlusCoreCoordinates =
      P.plusFullCoreNodeOverlap := by
  ext x
  constructor
  · rintro ⟨zw,rfl⟩
    exact P.nodePlusCoreCoordinates_mem_overlap zw
  · intro hx
    refine ⟨P.plusFullCoreToNode ⟨x,hx⟩,?_⟩
    exact P.nodePlusCoreCoordinates_inverse ⟨x,hx⟩

/-- Construct the ACTUAL original projective-curve marked-
coordinate node annulus ↔ full-disk positive-core overlap
HOMEOMORPHISM, both directions proved continuous. -/
noncomputable def OriginalFixedTwoCurvePlumbing.nodePlusCoreHomeomorph :
    {v : P.CentralNodeLocal // v ∈ P.nodePlusCoreDomain} ≃ₜ
      {x : P.ExtendedPlusCore // x ∈ P.plusFullCoreNodeOverlap} where
  toEquiv := {
    toFun := fun zw => ⟨P.nodePlusCoreCoordinates zw,
      P.nodePlusCoreCoordinates_mem_overlap zw⟩
    invFun := P.plusFullCoreToNode
    left_inv := P.plusFullCoreToNode_inverse
    right_inv := fun x => Subtype.ext
      (P.nodePlusCoreCoordinates_inverse x)
  }
  continuous_toFun := by
    apply continuous_subtype_mk
    exact P.nodePlusCoreCoordinates_continuous
  continuous_invFun := P.plusFullCoreToNode_continuous

/-- MAIN repaired-family original plus overlap interface:
the REAL physical node coordinate map (z,w)↦(zw,p_+(z))
is a genuine OPEN EMBEDDING into the full-disk ORIGINAL
positive fixed compact projective complex-curve product.

It is a homeomorphism onto the independently proved OPEN
old marked annular overlap image. This is precisely the
first extra final-topology overlap test for the corrected
global t=0 family, proved without abstract analytic
gluing compatibility assumptions. -/
theorem OriginalFixedTwoCurvePlumbing.nodePlusCoreCoordinates_isOpenEmbedding :
    IsOpenEmbedding P.nodePlusCoreCoordinates := by
  have hOpen :
      IsOpen P.plusFullCoreNodeOverlap :=
    P.plusFullCoreNodeOverlap_isOpen
  exact hOpen.isOpenEmbedding_subtypeVal.comp
    P.nodePlusCoreHomeomorph.isOpenEmbedding

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
