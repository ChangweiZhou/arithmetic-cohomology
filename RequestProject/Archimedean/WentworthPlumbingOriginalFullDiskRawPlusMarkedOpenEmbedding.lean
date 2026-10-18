module

public import RequestProject.Archimedean.WentworthPlumbingOriginalFullDiskRawMarkedNodeSameSewing
public import Mathlib.Topology.LocalAtTarget
public import Mathlib.Topology.Constructions.SumProd

set_option autoImplicit false

/-!
# ORIGINAL PLUS RAW MARKED NODE NEIGHBORHOOD IS OPEN IN THE FULL RAW CARRIER

The new full-disk raw family is a closed subset of the ORIGINAL
full complex base × disjoint sum of TWO fixed compact projective
complex curves, rather than a disjoint union of separate fixed-t
fibres. A local coordinate map defined on a particular source
product does NOT by itself prove continuity of fullRawSewing at
t=0; its source must be open in this ONE fixed raw topology.

The previous source built a true positive original retained
marked node domain, where z=oldPlusMarked(p), |z|<exp(b_plus),
the physical cut wedge holds, and the extended reciprocal
R(t,z) obeys |R(t,z)|<exp(b_minus). Its coordinate map to Ω
is jointly continuous and its physical raw sewing image is
LITERALLY the corrected central node attachment, including
at zero.

This file proves that domain is an OPEN RAW NEIGHBORHOOD,
without assuming continuity of the target sewn family map:

1. Restrict the REAL original full positive curve inclusion
   D×C_plus→D×(C_plus⊕C_minus), which is an OPEN EMBEDDING,
   to the preimage of the actual CLOSED moving raw allowed set.
   Mathlib's `Set.restrictPreimage_isOpenEmbedding` gives an
   OPEN EMBEDDING of the entire positive raw allowed component
   into the ONE full raw carrier, despite its closed cut condition.

2. On this positive raw component, the marked old chart source
   is OPEN. The true marked coordinate F(t,p)=(t,z(p)) is
   `ContinuousOn` on that source, and is contained in the
   already proved physical wedge by the actual moving cut.

3. Pull back the true `ContinuousOn` extended reciprocal R
   through F on this physical wedge. Both |z|<exp(b_plus)
   and |R|<exp(b_minus) are thus OPEN conditions RELATIVE to
   that original marked source and allowed raw carrier.

4. The original raw positive node domain is exactly the open
   subtype of that relative open marked region. Its literal
   map into `FullRawPoints` is the composition of TWO genuine
   open embeddings and a natural nested-subtype homeomorphism.

Consequently the previously proved physical equality with the
continuous real original node attachment yields a valid local
continuity theorem on an ACTUAL OPEN subset of FullRawPoints,
including the shrinking original marked node.

The negative curve is independent and requires the same theorem
using its original marked chart and reciprocal t/w.

SOURCE ONLY; no Lean/lake compilation, CI, axiom audit or new branch.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K]
  (σ : K →+* ℂ) {a0 : ℝ}
  (P : OriginalFixedTwoCurvePlumbing σ a0)

local instance rawPlusOpenTopology :
    TopologicalSpace (ComplexRationalPoint P.plus.C σ) :=
  complexRationalPointTopology P.plus.C σ
local instance rawMinusOpenTopology :
    TopologicalSpace (ComplexRationalPoint P.minus.C σ) :=
  complexRationalPointTopology P.minus.C σ
local instance rawFullOpenTopology :
    TopologicalSpace P.FullRawPoints := P.fullRawTopology

/-- A point on the fixed ORIGINAL positive projective curve
together with its exact REAL physical full-disk cut membership. -/
abbrev OriginalFixedTwoCurvePlumbing.FullPlusRawAllowed :=
  {x : P.FullParameter × ComplexRationalPoint P.plus.C σ //
    P.fullAmbientPlus x ∈ P.fullAllowedFixed}

/-- Restrict the ACTUAL old positive ambient OPEN EMBEDDING
to the physical allowed raw carrier. The ambient allowed
set need only be CLOSED, not open, for this restriction. -/
noncomputable def OriginalFixedTwoCurvePlumbing.fullPlusAllowedIntoRaw :
    P.FullPlusRawAllowed → P.FullRawPoints :=
  P.fullAllowedFixed.restrictPreimage P.fullAmbientPlus

theorem OriginalFixedTwoCurvePlumbing.fullPlusAllowedIntoRaw_isOpenEmbedding :
    IsOpenEmbedding P.fullPlusAllowedIntoRaw :=
  P.fullAllowedFixed.restrictPreimage_isOpenEmbedding
    P.fullAmbientPlus_isOpenEmbedding

/-- TRUE original positive marked-node coordinate conditions,
now as a subset of the real physically retained positive
raw component, so the original cut condition is automatic. -/
def OriginalFixedTwoCurvePlumbing.fullPlusMarkedOpenInAllowed :
    Set P.FullPlusRawAllowed :=
  {x |
    x.val.2 ∈ P.plus.originalChart.source ∧
    ‖P.plus.originalChart x.val.2‖ < Real.exp P.plus.b ∧
    ‖originalRawExtendedReciprocal
      (x.val.1.val,P.plus.originalChart x.val.2)‖ <
        Real.exp P.minus.b}

/-- MAIN original raw positive node neighborhood OPENNESS:
the two complex marked-coordinate cutoff inequalities are
jointly open ON THE PHYSICAL MOVING RAW CUT, including t=0,
by the existing continuous original chart and uniform
wedge-continuous reciprocal. -/
theorem OriginalFixedTwoCurvePlumbing.fullPlusMarkedOpenInAllowed_isOpen :
    IsOpen P.fullPlusMarkedOpenInAllowed := by
  let S : Set P.FullPlusRawAllowed :=
    {x | x.val.2 ∈ P.plus.originalChart.source}
  let F : P.FullPlusRawAllowed → ℂ × ℂ :=
    fun x => (x.val.1.val,P.plus.originalChart x.val.2)
  have hS : IsOpen S :=
    P.plus.originalChart.open_source.preimage
      (continuous_snd.comp continuous_subtype_val)
  have hT : Continuous
      (fun x : P.FullPlusRawAllowed => x.val.1.val) :=
    continuous_subtype_val.comp
      (continuous_fst.comp continuous_subtype_val)
  have hP : Continuous
      (fun x : P.FullPlusRawAllowed => x.val.2) :=
    continuous_snd.comp continuous_subtype_val
  have hZ : ContinuousOn
      (fun x : P.FullPlusRawAllowed =>
        P.plus.originalChart x.val.2) S :=
    P.plus.originalChart.continuousOn.comp
      hP.continuousOn (fun x hx => hx)
  have hF : ContinuousOn F S := hT.continuousOn.prod hZ
  have hWedge : ∀ x ∈ S, F x ∈ originalRawReciprocalWedge := by
    intro x hx
    change ‖x.val.1.val‖ ≤
      ‖P.plus.originalChart x.val.2‖ ^ 2
    exact P.fullAllowed_plus_sq_bound x.val.1 x.val.2
      x.property hx
  have hR : ContinuousOn
      (fun x : P.FullPlusRawAllowed =>
        originalRawExtendedReciprocal (F x)) S :=
    originalRawExtendedReciprocal_continuousOn_wedge.comp
      hF hWedge
  have hNorm : ContinuousOn
      (fun x : P.FullPlusRawAllowed =>
        (‖F x.2‖,‖originalRawExtendedReciprocal (F x)‖)) S :=
    (continuous_norm.comp_continuousOn hZ).prod
      (continuous_norm.comp_continuousOn hR)
  let V : Set (ℝ × ℝ) :=
    {v | v.1 < Real.exp P.plus.b ∧
      v.2 < Real.exp P.minus.b}
  have hV : IsOpen V :=
    (isOpen_lt continuous_fst continuous_const).inter
      (isOpen_lt continuous_snd continuous_const)
  change IsOpen (S ∩
    (fun x : P.FullPlusRawAllowed =>
      (‖F x.2‖,‖originalRawExtendedReciprocal (F x)‖)) ⁻¹' V)
  exact hNorm.isOpen_inter_preimage hS hV

/-- The natural positive marked raw source factorization
through the real original positive ALLOWED component, which
maps by a genuine open embedding into the full raw family. -/
def OriginalFixedTwoCurvePlumbing.fullPlusRawNodeToAllowed
    (x : P.FullPlusRawNode) : P.FullPlusRawAllowed :=
  ⟨x.val,x.property.1⟩

/-- The source is literally the nested OPEN marked
subtype of the original positive raw allowed component. -/
noncomputable def OriginalFixedTwoCurvePlumbing.fullPlusNodeOpenSubtypeHomeomorph :
    P.FullPlusRawNode ≃ₜ
      {x : P.FullPlusRawAllowed //
        x ∈ P.fullPlusMarkedOpenInAllowed} where
  toEquiv := {
    toFun := fun x => ⟨⟨x.val,x.property.1⟩,x.property.2⟩
    invFun := fun x => ⟨x.val.val,⟨x.val.property,x.property⟩⟩
    left_inv := by intro x; rfl
    right_inv := by intro x; rfl
  }
  continuous_toFun := by
    apply continuous_subtype_mk
    apply continuous_subtype_mk
    exact continuous_subtype_val
  continuous_invFun := by
    apply continuous_subtype_mk
    exact continuous_subtype_val.comp continuous_subtype_val

/-- The TRUE original plus marked chart source is OPEN
EMBEDDED in the ONE full raw moving-cut topology. This is
the missing topology fact needed to glue its locally
continuous physical raw sewing map through t=0. -/
theorem OriginalFixedTwoCurvePlumbing.fullPlusRawNodeIntoRaw_isOpenEmbedding :
    IsOpenEmbedding P.fullPlusRawNodeIntoRaw := by
  have hOpen : IsOpen P.fullPlusMarkedOpenInAllowed :=
    P.fullPlusMarkedOpenInAllowed_isOpen
  have hNested : IsOpenEmbedding P.fullPlusRawNodeToAllowed := by
    have hFact :
        P.fullPlusRawNodeToAllowed =
          (Subtype.val :
            {x : P.FullPlusRawAllowed //
              x ∈ P.fullPlusMarkedOpenInAllowed} →
              P.FullPlusRawAllowed) ∘
              P.fullPlusNodeOpenSubtypeHomeomorph := rfl
    rw [hFact]
    exact hOpen.isOpenEmbedding_subtypeVal.comp
      P.fullPlusNodeOpenSubtypeHomeomorph.isOpenEmbedding
  have hFact :
      P.fullPlusRawNodeIntoRaw =
        P.fullPlusAllowedIntoRaw ∘ P.fullPlusRawNodeToAllowed := rfl
  rw [hFact]
  exact P.fullPlusAllowedIntoRaw_isOpenEmbedding.comp hNested

/-- The full physically sewn map has genuine open-neighborhood
continuity on the REAL original plus marked raw region
containing the central positive old marked point. -/
theorem OriginalFixedTwoCurvePlumbing.fullRawSewing_plusMarked_openLocalContinuous :
    letI : TopologicalSpace P.ExtendedPoints :=
      P.extendedTotalTopologyWithCores
    IsOpenEmbedding P.fullPlusRawNodeIntoRaw ∧
      Continuous (P.fullRawSewing ∘ P.fullPlusRawNodeIntoRaw) := by
  letI : TopologicalSpace P.ExtendedPoints :=
    P.extendedTotalTopologyWithCores
  exact ⟨P.fullPlusRawNodeIntoRaw_isOpenEmbedding,
    P.fullRawSewing_plusMarked_continuous⟩

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
