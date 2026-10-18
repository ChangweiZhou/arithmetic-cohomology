module

public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralZeroAxisImageEquality
public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralNoncentralOldFamily
public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralExtendedTopology
public import Mathlib.Topology.Maps.Basic

set_option autoImplicit false

/-!
# EVERY open subset of the TRUE ORIGINAL node smoothing zw=t has OPEN sewn image

Earlier steps established three INDEPENDENT original-geometric facts:

(1) At t!=0, the new (z,w) local model is EXACTLY the
    previously built original Wentworth joint neck, through
    the true homeomorphism (z,w)↔(t=zw,z).
    Its image in the old ORIGINAL sewn total family is
    OPEN for any open subset of the real noncentral model,
    by the independently proved old joint neck open embedding.

(2) At t=0, an arbitrary complex-coordinate open W⊂Ω
    restricts to TWO open axis slices. Their images under
    the ORIGINAL marked plus/minus compact-curve inverse
    charts are open in their unchanged smooth projective
    complex curves. The two slices are saturated at the
    ONLY original central equivalence pair of marked points.
    Their union is OPEN in the original central Quot and
    was proved to be EXACTLY the t=0 local attachment image.

(3) On the local smoothing Ω itself, the inverse image of
    the image of an arbitrary U⊂Ω is exactly U, by the
    previously proved REAL local attachment injectivity.

These are precisely the THREE preimage tests for openness in
the previously constructed REAL final topology of the
unpunctured extended Wentworth sewn original family.

Here we prove all those facts simultaneously for arbitrary
open U in the ACTUAL two-complex-dimensional node-local
domain, derive that `centralLocalIntoExtended '' U`
is OPEN in the TRUE extended original family topology,
and hence prove that the literal local node attachment is
an OPEN MAP, without assuming any quotient map is generally open.

Together with the previous actual continuity and injection
theorems, this produces a REAL
`IsOpenEmbedding centralLocalIntoExtended`
ON THE WHOLE Ω INCLUDING t=0.

This closes the topological first leaf of G1C-3E. It is NOT
yet a proof of complex-analytic sheaf gluing, flatness or
properness across the central fibre, and does not claim
the central analytic local-ring isomorphism on stalks.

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

local instance arbitraryNodeOldTopology :
    TopologicalSpace P.TotalPoints := P.totalSewnTopology
local instance arbitraryNodeCentralTopology :
    TopologicalSpace P.CentralPoints := P.centralTopology

/-- Every open U in the TRUE original local analytic smoothing
subtype Ω is represented by an honest open ambient subset W
of ℂ² contained in Ω. This is NOT a new family of charts:
the resulting W is the literal original (z,w) coordinate
region on which the local attachment was already defined. -/
theorem OriginalFixedTwoCurvePlumbing.centralNode_open_representation
    (U : Set P.CentralNodeLocal) (hU : IsOpen U) :
    ∃ W : Set (ℂ × ℂ),
      IsOpen W ∧ W ⊆ P.centralNodeLocalSet ∧
      U = {zw : P.CentralNodeLocal | zw.val ∈ W} := by
  obtain ⟨V,hV,hEq⟩ := isOpen_induced_iff.mp hU
  let W := V ∩ P.centralNodeLocalSet
  have hW : IsOpen W :=
    hV.inter P.centralNodeLocalSet_isOpen
  refine ⟨W,hW,Set.inter_subset_right,?_⟩
  ext zw
  constructor
  · intro hz
    have hInV : zw.val ∈ V := by
      change zw ∈ (Subtype.val ⁻¹' V)
      rwa [hEq]
    exact ⟨hInV,zw.property⟩
  · intro hz
    have hIn : zw ∈ (Subtype.val ⁻¹' V) := hz.1
    rwa [hEq] at hIn

/-- A local open U restricts to an OPEN original noncentral
subset of the SAME model Ω at zw!=0, without choosing a
separate annulus, because it is the preimage under the
literal inclusion Ω^×→Ω. -/
def OriginalFixedTwoCurvePlumbing.centralLocalNoncentralPart
    (U : Set P.CentralNodeLocal) :
    Set P.CentralNodeNoncentral :=
  {zw | (⟨zw.val,zw.property.1⟩ : P.CentralNodeLocal) ∈ U}

theorem OriginalFixedTwoCurvePlumbing.centralLocalNoncentralPart_isOpen
    (U : Set P.CentralNodeLocal) (hU : IsOpen U) :
    IsOpen (P.centralLocalNoncentralPart U) := by
  have hInclusion : Continuous
      (fun zw : P.CentralNodeNoncentral =>
        (⟨zw.val,zw.property.1⟩ : P.CentralNodeLocal)) := by
    apply continuous_subtype_mk
    exact continuous_subtype_val
  exact hU.preimage hInclusion

/-- The original noncentral sewn FAMILY preimage of the
image of any local coordinate subset U equals the image
of U's genuine noncentral part under the OLD actual
open embedding of the real original compact-curve neck. -/
theorem OriginalFixedTwoCurvePlumbing.centralLocalSubset_old_preimage
    (U : Set P.CentralNodeLocal) :
    {x : P.TotalPoints | Sum.inl x ∈
      P.centralLocalIntoExtended '' U} =
      P.centralNoncentralIntoOld ''
        P.centralLocalNoncentralPart U := by
  ext x
  constructor
  · rintro ⟨zw,hU,hEq⟩
    by_cases ht : P.centralNodeParameter zw = 0
    · rw [P.centralLocal_zero_eq ⟨zw,ht⟩] at hEq
      exact False.elim (Sum.inr_ne_inl hEq)
    · rw [P.centralLocalIntoExtended_nonzero zw ht] at hEq
      have hOld : P.centralNoncentralIntoOld
          ⟨zw.val,zw.property,ht⟩ = x :=
        Sum.inl.inj hEq
      exact ⟨⟨zw.val,zw.property,ht⟩,hU,hOld⟩
  · rintro ⟨zwn,hU,hEq⟩
    let zw : P.CentralNodeLocal :=
      ⟨zwn.val,zwn.property.1⟩
    refine ⟨zw,hU,?_⟩
    rw [P.centralLocalIntoExtended_nonzero zw zwn.property.2]
    exact congrArg Sum.inl hEq

/-- Actual central ORIGINAL compact-node-Quot preimage of
a local coordinate-open subset, identified with the
previous source's exact open old marked-axis slice. -/
theorem OriginalFixedTwoCurvePlumbing.centralLocalSubset_central_preimage_set
    (U : Set P.CentralNodeLocal)
    (W : Set (ℂ × ℂ))
    (hSub : W ⊆ P.centralNodeLocalSet)
    (hEq : U = {zw : P.CentralNodeLocal | zw.val ∈ W}) :
    {c : P.CentralPoints | Sum.inr c ∈
      P.centralLocalIntoExtended '' U} =
        P.centralOriginalAxisQuotSlice W := by
  ext c
  rw [hEq]
  exact P.centralLocalSubset_central_preimage W hSub c

/-- The REAL original local attachment's full image-preimage
on Ω is EXACTLY U for every U, by the already proved
actual globally sewn node-model point injectivity.
This is the third (and essential) final-topology test. -/
theorem OriginalFixedTwoCurvePlumbing.centralLocalSubset_local_preimage
    (U : Set P.CentralNodeLocal) :
    P.centralLocalIntoExtended ⁻¹'
      (P.centralLocalIntoExtended '' U) = U := by
  ext zw
  constructor
  · rintro ⟨v,hV,hEq⟩
    have hVz : v = zw :=
      P.centralLocalIntoExtended_injective hEq
    simpa only [hVz] using hV
  · intro hU
    exact ⟨zw,hU,rfl⟩

/-- MAIN G1C-3E1 ARBITRARY-OPEN-IMAGE THEOREM:
for EVERY open U⊂Ω, the ACTUAL local node smoothing
map sends U into an OPEN subset of the ORIGINAL
unpunctured sewn extended total-family topology.

The proof checks the THREE original raw topological
summands directly, with genuine old plus/minus
marked-curve saturation and noncentral neck topology;
neither an abstract family nor a quotient open-map
assumption is introduced. -/
theorem OriginalFixedTwoCurvePlumbing.centralLocalSubset_image_isOpen
    (U : Set P.CentralNodeLocal) (hU : IsOpen U) :
    letI : TopologicalSpace P.ExtendedPoints :=
      P.extendedTotalTopology
    IsOpen (P.centralLocalIntoExtended '' U) := by
  letI : TopologicalSpace P.ExtendedRaw := P.extendedRawTopology
  letI : TopologicalSpace P.ExtendedPoints :=
    P.extendedTotalTopology
  obtain ⟨W,hW,hSub,hRepresentation⟩ :=
    P.centralNode_open_representation U hU
  apply (isOpen_coinduced).mpr
  rw [isOpen_sum_iff]
  constructor
  · change IsOpen
      {x : P.TotalPoints | Sum.inl x ∈
        P.centralLocalIntoExtended '' U}
    rw [P.centralLocalSubset_old_preimage U]
    exact P.centralNoncentralIntoOld_isOpenEmbedding.isOpenMap
      _ (P.centralLocalNoncentralPart_isOpen U hU)
  · rw [isOpen_sum_iff]
    constructor
    · change IsOpen
        {c : P.CentralPoints | Sum.inr c ∈
          P.centralLocalIntoExtended '' U}
      rw [P.centralLocalSubset_central_preimage_set
        U W hSub hRepresentation]
      exact P.centralOriginalAxisQuotSlice_isOpen W hW hSub
    · change IsOpen
        (P.centralLocalIntoExtended ⁻¹'
          (P.centralLocalIntoExtended '' U))
      rw [P.centralLocalSubset_local_preimage U]
      exact hU

/-- The actual original local analytic node attachment
is an OPEN MAP on its WHOLE genuine complex
two-dimensional coordinate domain, INCLUDING t=0,
not merely a continuous injection with an open range. -/
theorem OriginalFixedTwoCurvePlumbing.centralLocalIntoExtended_isOpenMap :
    letI : TopologicalSpace P.ExtendedPoints :=
      P.extendedTotalTopology
    IsOpenMap P.centralLocalIntoExtended := by
  letI : TopologicalSpace P.ExtendedPoints :=
    P.extendedTotalTopology
  intro U hU
  exact P.centralLocalSubset_image_isOpen U hU

/-- FIRST G1C-3E TOPOLOGICAL ENDPOINT:
the ACTUAL original coordinate chart (z,w), t=zw,
is a genuine OPEN TOPOLOGICAL EMBEDDING into the
ONE extended projective-curve sewn family.

This follows from three SEPARATELY established
theorems: continuity in the original quotient
topology, physical no-collapse injection at t=0
and t!=0, and OPENNESS OF ALL LOCAL OPEN SUBSETS
proved above. No IsOpenEmbedding field is postulated
in the original plumbing input data.

The noncentral extension, global analytic atlas,
central local analytic ring and flatness are still
separate remaining mathematical gates. -/
theorem OriginalFixedTwoCurvePlumbing.centralLocalIntoExtended_isOpenEmbedding :
    letI : TopologicalSpace P.ExtendedPoints :=
      P.extendedTotalTopology
    IsOpenEmbedding P.centralLocalIntoExtended := by
  letI : TopologicalSpace P.ExtendedPoints :=
    P.extendedTotalTopology
  exact IsOpenEmbedding.of_continuous_injective_isOpenMap
    P.centralLocalIntoExtended_continuous
    P.centralLocalIntoExtended_injective
    P.centralLocalIntoExtended_isOpenMap

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
