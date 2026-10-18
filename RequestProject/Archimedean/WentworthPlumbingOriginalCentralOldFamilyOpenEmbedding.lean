module

public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralNodeOpenChart
public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralNoncentralOldFamily
public import Mathlib.Topology.Constructions.SumProd
public import Mathlib.Topology.Maps.Basic

set_option autoImplicit false

/-!
# The SAME OLD noncentral sewn Wentworth family embeds OPENLY into its unpunctured extension

The old family over D* was originally built from ONE fixed pair
of actual compact projective complex curves and their physical
reciprocal seam, with a total quotient topology and genuine
joint open analytic charts.

The newly source-constructed unpunctured family has an actual
analytic local node chart Ω with equation t=zw, continuously
and openly embedded across t=0 in ONE extended total topology.
It contains the old jointly sewn neck region as its t!=0 part.

To lift the already constructed old complex analytic core
charts into the new global family, we must prove the literal
inclusion
   oldIntoExtended : OldNoncentralTotal -> ExtendedTotal
is an OPEN EMBEDDING, not merely an injective continuous map.

This is a delicate original gluing-topology condition.
For ANY old open U, the image Sum.inl '' U has three
preimage tests in the extended FINAL quotient topology:
1. on the original old noncentral total family: U;
2. on the old central marked Quot: the empty set;
3. on the actual zw=t local node chart: an OPEN subset of
   the TRUE t!=0 region, since it pulls U back through
   the already proved continuous original noncentral
   model-to-old-joint-neck open embedding.

The third preimage openness is proved with an actual open
coordinate-set representation for the noncentral local
subtype, not by claiming separate fixed-t continuity.
Together these tests show images of EVERY original old
open subset remain open after adjoining the central node.

Thus `oldIntoExtended` is a TRUE OPEN EMBEDDING of the
entire original noncentral total analytic space in the
unpunctured extended family. Existing old chosen-core
charts may hence be transported without reselecting curves.

This is independent of proving the two ORIGINAL old fixed
core products extend OPENLY across t=0; that remains
the next geometry gate for a full global analytic atlas.

SOURCE ONLY: no Lean/lake compilation, CI or axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K]
  (σ : K →+* ℂ) {a0 : ℝ}
  (P : OriginalFixedTwoCurvePlumbing σ a0)

local instance oldExtendedSourceTopology :
    TopologicalSpace P.TotalPoints := P.totalSewnTopology
local instance oldExtendedCentralTopology :
    TopologicalSpace P.CentralPoints := P.centralTopology

/-- The noncentral part of the original marked node
coordinate domain Ω is OPEN in the full local analytic
smoothing topology, since multiplication zw is continuous. -/
theorem OriginalFixedTwoCurvePlumbing.centralLocal_nonzero_isOpen :
    IsOpen {zw : P.CentralNodeLocal |
      P.centralNodeParameter zw ≠ 0} := by
  have hNZ : IsOpen ({t : ℂ | t ≠ 0}) :=
    (isClosed_singleton : IsClosed ({0} : Set ℂ)).isOpen_compl
  exact hNZ.preimage P.centralNodeParameter_continuous

/-- An arbitrary open subset of the old ORIGINAL noncentral
family restricts to an OPEN subset of the SAME analytic
local node coordinate domain Ω, via the genuine already
constructed (zw,z) local-to-old sewn-neck map.

This is the crucial noncentral local test for the actual
unpunctured final quotient topology. -/
theorem OriginalFixedTwoCurvePlumbing.oldOpenSubset_localPreimage_isOpen
    (U : Set P.TotalPoints) (hU : IsOpen U) :
    IsOpen {zw : P.CentralNodeLocal |
      P.centralLocalIntoExtended zw ∈ P.oldIntoExtended '' U} := by
  let V : Set P.CentralNodeNoncentral :=
    P.centralNoncentralIntoOld ⁻¹' U
  have hV : IsOpen V :=
    hU.preimage P.centralNoncentralIntoOld_isOpenEmbedding.continuous
  obtain ⟨W,hW,hEqW⟩ := isOpen_induced_iff.mp hV
  have hW_iff (zwn : P.CentralNodeNoncentral) :
      zwn ∈ V ↔ zwn.val ∈ W := by
    change zwn ∈ V ↔ zwn ∈ (Subtype.val ⁻¹' W)
    rw [hEqW]
  let S : Set (ℂ × ℂ) :=
    {q | q ∈ P.centralNodeLocalSet ∧ q.1*q.2 ≠ 0}
  have hS : IsOpen S := by
    have hNZ : IsOpen ({t : ℂ | t ≠ 0}) :=
      (isClosed_singleton : IsClosed ({0} : Set ℂ)).isOpen_compl
    exact P.centralNodeLocalSet_isOpen.inter
      (hNZ.preimage (continuous_fst.mul continuous_snd))
  let W' : Set (ℂ × ℂ) := W ∩ S
  have hW' : IsOpen W' := hW.inter hS
  have hLocalEq :
      {zw : P.CentralNodeLocal |
        P.centralLocalIntoExtended zw ∈ P.oldIntoExtended '' U} =
      {zw : P.CentralNodeLocal | zw.val ∈ W'} := by
    ext zw
    constructor
    · rintro ⟨x,hx,hxEq⟩
      have ht : P.centralNodeParameter zw ≠ 0 := by
        intro h0
        rw [P.centralLocal_zero_eq ⟨zw,h0⟩] at hxEq
        exact Sum.inr_ne_inl hxEq
      have hOld : P.centralNoncentralIntoOld
          ⟨zw.val,zw.property,ht⟩ = x := by
        rw [P.centralLocalIntoExtended_nonzero zw ht] at hxEq
        exact Sum.inl.inj hxEq
      have hVmem :
          (⟨zw.val,zw.property,ht⟩ :
            P.CentralNodeNoncentral) ∈ V := by
        change P.centralNoncentralIntoOld
          ⟨zw.val,zw.property,ht⟩ ∈ U
        rw [hOld]
        exact hx
      exact ⟨(hW_iff ⟨zw.val,zw.property,ht⟩).mp hVmem,
        ⟨zw.property,ht⟩⟩
    · intro hRaw
      have hNZ : zw.val.1*zw.val.2 ≠ 0 := hRaw.2.2
      have hVmem :
          (⟨zw.val,zw.property,hNZ⟩ :
            P.CentralNodeNoncentral) ∈ V :=
        (hW_iff ⟨zw.val,zw.property,hNZ⟩).mpr hRaw.1
      refine ⟨P.centralNoncentralIntoOld
        ⟨zw.val,zw.property,hNZ⟩,hVmem,?_⟩
      rw [P.centralLocalIntoExtended_nonzero zw hNZ]
      rfl
  rw [hLocalEq]
  exact hW'.preimage continuous_subtype_val

/-- For EVERY open U in the TRUE old noncentral sewn
total family, its literal image inside the single
unpunctured original extension is OPEN. The proof
checks the old, central, and local-node components
of the actual coinduced extended topology directly. -/
theorem OriginalFixedTwoCurvePlumbing.oldIntoExtended_image_isOpen
    (U : Set P.TotalPoints) (hU : IsOpen U) :
    letI : TopologicalSpace P.ExtendedPoints :=
      P.extendedTotalTopology
    IsOpen (P.oldIntoExtended '' U) := by
  letI : TopologicalSpace P.ExtendedRaw := P.extendedRawTopology
  letI : TopologicalSpace P.ExtendedPoints :=
    P.extendedTotalTopology
  apply (isOpen_coinduced).mpr
  rw [isOpen_sum_iff]
  constructor
  · change IsOpen
      {x : P.TotalPoints |
        Sum.inl x ∈ P.oldIntoExtended '' U}
    have hEq :
        {x : P.TotalPoints |
          Sum.inl x ∈ P.oldIntoExtended '' U} = U := by
      ext x
      simp only [OriginalFixedTwoCurvePlumbing.oldIntoExtended,
        Set.mem_setOf_eq,Set.mem_image]
      constructor
      · rintro ⟨y,hy,heq⟩
        have hyx : y = x := Sum.inl.inj heq
        simpa only [hyx] using hy
      · intro hx
        exact ⟨x,hx,rfl⟩
    rw [hEq]
    exact hU
  · rw [isOpen_sum_iff]
    constructor
    · change IsOpen
        {c : P.CentralPoints |
          Sum.inr c ∈ P.oldIntoExtended '' U}
      have hEmpty :
          {c : P.CentralPoints |
            Sum.inr c ∈ P.oldIntoExtended '' U} = ∅ := by
        ext c
        constructor
        · rintro ⟨x,hx,hEq⟩
          exact False.elim (Sum.inl_ne_inr hEq)
        · intro h
          exact (Set.not_mem_empty c h).elim
      rw [hEmpty]
      exact isOpen_empty
    · exact P.oldOpenSubset_localPreimage_isOpen U hU

/-- The literal original noncentral sewn family is an
OPEN SUBSPACE of the newly extended one-piece
original nodal smoothing total space, retaining its
EXACT former topology, rather than being only
continuously injected as a disconnected component. -/
theorem OriginalFixedTwoCurvePlumbing.oldIntoExtended_isOpenEmbedding :
    letI : TopologicalSpace P.ExtendedPoints :=
      P.extendedTotalTopology
    IsOpenEmbedding P.oldIntoExtended := by
  letI : TopologicalSpace P.ExtendedPoints :=
    P.extendedTotalTopology
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap
  · exact P.oldIntoExtended_continuous
  · exact Sum.inl_injective
  · intro U hU
    exact P.oldIntoExtended_image_isOpen U hU

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
