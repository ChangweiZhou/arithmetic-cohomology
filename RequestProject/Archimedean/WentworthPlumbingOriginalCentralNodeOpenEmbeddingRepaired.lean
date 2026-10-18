module

public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralNodePlusCoreOverlapHomeomorph
public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralNodeMinusCoreOverlapHomeomorph
public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralArbitraryLocalOpenEmbedding
public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralTopologyWithCores
public import Mathlib.Topology.Constructions.SumProd
public import Mathlib.Topology.Maps.Basic

set_option autoImplicit false

/-!
# REPAIR THE TRUE CENTRAL zw=t LOCAL OPEN EMBEDDING IN THE FIVE-SOURCE TOPOLOGY

The first source for the unpunctured original family had the wrong
topological gluing input: old t!=0 family + old central Quot +
node Ω without the TWO entire original projective compact-curve
fixed exterior families across t=0. The later FIVE-SOURCE final
topology repairs that mathematical omission but invalidated any
unjustified automatic reuse of the former local node IsOpenEmbedding.

This file establishes the LOCAL node IsOpenEmbedding AFRESH in the
corrected topology, for ANY open U of the genuine complex smoothing
region Ω. All FIVE actual source-space preimages are open.

1. OLD t!=0 sewn compact-curve total: the old previously proved
   open embedding Ω^×↔ original joint physical neck, restricted to U.
2. CENTRAL old marked Quot: the exact pair of old original marked
   axis-open subsets of U, proven saturated at the unique old node.
3. LOCAL Ω itself: exactly U, by literal actual central attachment
   no-collapse over t!=0 and at the true original marked node.
4. FULL PLUS original fixed projective curve exterior: image of
   U∩Ω_plus under the genuine OPEN EMBEDDING
      (z,w) ↦ (zw, oldPlusMarkedChart.symm(z)).
   This is a theorem of the SAME real old sewn family, including t=0.
5. FULL MINUS original fixed projective curve exterior: image of
   U∩Ω_minus under the independently genuine OPEN EMBEDDING
      (z,w) ↦ (zw, oldMinusMarkedChart.symm(w)).

The last two tests use the COMPLETE original core/node equality iff
theorems from the actual old quotient, not a separately imposed
geometric compatibility or abstract sheaf-gluing axiom.

Apply the five-piece REAL coinduced topology's universal property.
Every actual Ω-open local set has OPEN image in the CORRECTED total
family. Combine with the separately source-proved corrected
continuous attachment and true physical injectivity, to derive a
NEW `IsOpenEmbedding` specifically for
`P.extendedTotalTopologyWithCores`.

This is the honest repaired first critical topology theorem.
The old three-piece theorem remains historical, and no proof is
silently transported across two DIFFERENT topology instances.

SOURCE ONLY, no Lean/lake compilation, CI or axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K]
  (σ : K →+* ℂ) {a0 : ℝ}
  (P : OriginalFixedTwoCurvePlumbing σ a0)

local instance repairedNodeOldTopology :
    TopologicalSpace P.TotalPoints := P.totalSewnTopology
local instance repairedNodeCentralTopology :
    TopologicalSpace P.CentralPoints := P.centralTopology

/-- The full original positive compact-curve CORE preimage of
the image of an ARBITRARY node-local U is EXACTLY the image
of the true positive annular overlap U∩Ω_plus under its
independently proved original open coordinate embedding. -/
theorem OriginalFixedTwoCurvePlumbing.centralSubset_plusCorePreimage
    (U : Set P.CentralNodeLocal) :
    {x : P.ExtendedPlusCore |
      P.extendedPlusCoreIntoTotal x ∈
        P.centralLocalIntoExtended '' U} =
      P.nodePlusCoreCoordinates ''
        {v : {z : P.CentralNodeLocal // z ∈ P.nodePlusCoreDomain} |
          v.val ∈ U} := by
  ext x
  constructor
  · rintro ⟨zw,hU,hSame⟩
    obtain ⟨hR,hx⟩ :=
      (P.extendedPlusNode_overlap_iff x zw).mp hSame.symm
    exact ⟨⟨zw,hR⟩,hU,hx.symm⟩
  · rintro ⟨v,hV,hX⟩
    refine ⟨v.val,hV,?_⟩
    rw [← hX]
    exact (P.nodePlusCore_actualSameSewnPoint v).symm

/-- Arbitrary real original node-local opens have OPEN
positive ORIGINAL full-disk core preimages, by the actual
|z|>R0 annular coordinate OPEN EMBEDDING. -/
theorem OriginalFixedTwoCurvePlumbing.centralSubset_plusCorePreimage_isOpen
    (U : Set P.CentralNodeLocal) (hU : IsOpen U) :
    IsOpen {x : P.ExtendedPlusCore |
      P.extendedPlusCoreIntoTotal x ∈
        P.centralLocalIntoExtended '' U} := by
  rw [P.centralSubset_plusCorePreimage U]
  have hRestr : Continuous
      (fun v : {z : P.CentralNodeLocal // z ∈ P.nodePlusCoreDomain} =>
        v.val) :=
    continuous_subtype_val
  exact P.nodePlusCoreCoordinates_isOpenEmbedding.isOpenMap _
    (hU.preimage hRestr)

/-- Same exact five-source image-preimage equality on the
ORIGINAL NEGATIVE full-disk compact curve, using its
genuine |w|>R0 annulus and reciprocal t/w seam geometry. -/
theorem OriginalFixedTwoCurvePlumbing.centralSubset_minusCorePreimage
    (U : Set P.CentralNodeLocal) :
    {x : P.ExtendedMinusCore |
      P.extendedMinusCoreIntoTotal x ∈
        P.centralLocalIntoExtended '' U} =
      P.nodeMinusCoreCoordinates ''
        {v : {z : P.CentralNodeLocal // z ∈ P.nodeMinusCoreDomain} |
          v.val ∈ U} := by
  ext x
  constructor
  · rintro ⟨zw,hU,hSame⟩
    obtain ⟨hR,hx⟩ :=
      (P.extendedMinusNode_overlap_iff x zw).mp hSame.symm
    exact ⟨⟨zw,hR⟩,hU,hx.symm⟩
  · rintro ⟨v,hV,hX⟩
    refine ⟨v.val,hV,?_⟩
    rw [← hX]
    exact (P.nodeMinusCore_actualSameSewnPoint v).symm

/-- Actual negative old compact-curve full-disk core preimage
of ANY Ω-open node image is OPEN, using the independent
negative marked inverse-coordinate homeomorphism on |w|>R0. -/
theorem OriginalFixedTwoCurvePlumbing.centralSubset_minusCorePreimage_isOpen
    (U : Set P.CentralNodeLocal) (hU : IsOpen U) :
    IsOpen {x : P.ExtendedMinusCore |
      P.extendedMinusCoreIntoTotal x ∈
        P.centralLocalIntoExtended '' U} := by
  rw [P.centralSubset_minusCorePreimage U]
  have hRestr : Continuous
      (fun v : {z : P.CentralNodeLocal // z ∈ P.nodeMinusCoreDomain} =>
        v.val) :=
    continuous_subtype_val
  exact P.nodeMinusCoreCoordinates_isOpenEmbedding.isOpenMap _
    (hU.preimage hRestr)

/-- MAIN CORRECTED FIVE-SOURCE ORIGINAL NODE LOCAL OPEN IMAGE.
EVERY local Ω-open U maps to a TRUE open subset of the real
extended family with BOTH unchanged projective-curve core
sources now included in the final topology. No old three-piece
IsOpenEmbedding is invoked or transported without proof. -/
theorem OriginalFixedTwoCurvePlumbing.centralLocalSubset_image_isOpen_repaired
    (U : Set P.CentralNodeLocal) (hU : IsOpen U) :
    letI : TopologicalSpace P.ExtendedPoints :=
      P.extendedTotalTopologyWithCores
    IsOpen (P.centralLocalIntoExtended '' U) := by
  letI : TopologicalSpace P.ExtendedRawWithCores :=
    P.extendedRawWithCoresTopology
  letI : TopologicalSpace P.ExtendedPoints :=
    P.extendedTotalTopologyWithCores
  obtain ⟨W,hW,hSub,hRepresentation⟩ :=
    P.centralNode_open_representation U hU
  apply (isOpen_coinduced).mpr
  rw [isOpen_sum_iff]
  constructor
  · change IsOpen {x : P.TotalPoints |
      Sum.inl x ∈ P.centralLocalIntoExtended '' U}
    rw [P.centralLocalSubset_old_preimage U]
    exact P.centralNoncentralIntoOld_isOpenEmbedding.isOpenMap _
      (P.centralLocalNoncentralPart_isOpen U hU)
  · rw [isOpen_sum_iff]
    constructor
    · change IsOpen {c : P.CentralPoints |
        Sum.inr c ∈ P.centralLocalIntoExtended '' U}
      rw [P.centralLocalSubset_central_preimage_set
        U W hSub hRepresentation]
      exact P.centralOriginalAxisQuotSlice_isOpen W hW hSub
    · rw [isOpen_sum_iff]
      constructor
      · change IsOpen
          (P.centralLocalIntoExtended ⁻¹'
            (P.centralLocalIntoExtended '' U))
        rw [P.centralLocalSubset_local_preimage U]
        exact hU
      · rw [isOpen_sum_iff]
        constructor
        · change IsOpen {x : P.ExtendedPlusCore |
            P.extendedPlusCoreIntoTotal x ∈
              P.centralLocalIntoExtended '' U}
          exact P.centralSubset_plusCorePreimage_isOpen U hU
        · change IsOpen {x : P.ExtendedMinusCore |
            P.extendedMinusCoreIntoTotal x ∈
              P.centralLocalIntoExtended '' U}
          exact P.centralSubset_minusCorePreimage_isOpen U hU

/-- The TRUE original complex node region is an OPEN MAP
into the CORRECTED five-source t=0 total family, not just
the historical and mathematically inadequate three-source space. -/
theorem OriginalFixedTwoCurvePlumbing.centralLocalIntoExtended_isOpenMap_repaired :
    letI : TopologicalSpace P.ExtendedPoints :=
      P.extendedTotalTopologyWithCores
    IsOpenMap P.centralLocalIntoExtended := by
  letI : TopologicalSpace P.ExtendedPoints :=
    P.extendedTotalTopologyWithCores
  intro U hU
  exact P.centralLocalSubset_image_isOpen_repaired U hU

/-- REPAIRED G1C-3E NODE-TO-FULL ORIGINAL FAMILY ENDPOINT:
the LITERAL physical original node-local smoothing attachment
is a true OPEN EMBEDDING in the new FIVE-SOURCE relative
family topology, not the defective legacy topology.

Its entire t=0 marked old curve identification and all nonzero
t original reciprocal-sewn fibres are unchanged. The proof
uses the genuine plus and minus original annular homeomorphisms
to check both additional t-varying core overlaps. -/
theorem OriginalFixedTwoCurvePlumbing.centralLocalIntoExtended_isOpenEmbedding_repaired :
    letI : TopologicalSpace P.ExtendedPoints :=
      P.extendedTotalTopologyWithCores
    IsOpenEmbedding P.centralLocalIntoExtended := by
  letI : TopologicalSpace P.ExtendedPoints :=
    P.extendedTotalTopologyWithCores
  exact IsOpenEmbedding.of_continuous_injective_isOpenMap
    P.centralLocalIntoExtended_continuous_repaired
    P.centralLocalIntoExtended_injective
    P.centralLocalIntoExtended_isOpenMap_repaired

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
