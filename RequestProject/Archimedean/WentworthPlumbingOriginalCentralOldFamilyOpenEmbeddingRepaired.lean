module

public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralOldFamilyCoreTestsRepaired
public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralOldFamilyOpenEmbedding
public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralTopologyWithCores
public import Mathlib.Topology.Constructions.SumProd
public import Mathlib.Topology.Maps.Basic

set_option autoImplicit false

/-!
# THE TRUE OLD ORIGINAL D* SEWN FAMILY EMBEDS OPENLY INTO THE REPAIRED t=0 FAMILY

The old original noncentral total family had source-level complex
two-dimensional charts from one fixed pair of compact projective
complex curves and their physical sewn quotient. Its literal
inclusion was OPEN in the now superseded three-source topology.
After repairing the full central topology to include both original
projective-curve full-disk exterior products, that proof does NOT
automatically transfer.

This file REPROVES OPENNESS IN THE CORRECTED FIVE-SOURCE TOPOLOGY.
For EVERY old-family open U, the five actual gluing-preimages are:

  (1) old noncentral family: U, since Sum.inl is injective;
  (2) original central marked Quot: EMPTY, since a nonzero-t point
      never equals a t=0 central point;
  (3) actual local node Ω: the open nonzero-t preimage of U under
      the previously proved genuine (z,w)↔(zw,z) old joint neck,
      which was proved WITHOUT assuming the total extended topology;
  (4) original full positive fixed exterior over the ENTIRE disk:
      the OPEN t≠0 subset whose corresponding old sewn plus-core
      point lies in U, proved in the preceding repaired source;
  (5) independent old negative full-disk compact curve exterior:
      the analogous old negative sewn-core OPEN restriction.

Thus the original noncentral map has OPEN image for arbitrary open U
even after adding both required original t-continuous curve families.
Combined with the repaired continuous inclusion and literal Sum.inl
injectivity this gives `oldIntoExtended_isOpenEmbedding_repaired`.

The old relative ℂ² chosen/neck charts may be lifted into the CORRECTED
t=0 total topology only through THIS new actual embedding, not the
historical legacy instance.

SOURCE ONLY; no Lean/lake compilation, CI or axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)
variable {a0 : ℝ} (P : OriginalFixedTwoCurvePlumbing σ a0)

local instance repairedOldSewnTopology :
    TopologicalSpace P.TotalPoints := P.totalSewnTopology
local instance repairedOldCentralTopology :
    TopologicalSpace P.CentralPoints := P.centralTopology

/-- ALL FIVE actual original source-preimage tests show that
the image of EVERY old noncentral original sewn-family OPEN
subset is OPEN in the CORRECTED unpunctured five-source space. -/
theorem OriginalFixedTwoCurvePlumbing.oldIntoExtended_image_isOpen_repaired
    (U : Set P.TotalPoints) (hU : IsOpen U) :
    letI : TopologicalSpace P.ExtendedPoints :=
      P.extendedTotalTopologyWithCores
    IsOpen (P.oldIntoExtended '' U) := by
  letI : TopologicalSpace P.ExtendedRawWithCores :=
    P.extendedRawWithCoresTopology
  letI : TopologicalSpace P.ExtendedPoints :=
    P.extendedTotalTopologyWithCores
  apply (isOpen_coinduced).mpr
  rw [isOpen_sum_iff]
  constructor
  · change IsOpen {x : P.TotalPoints |
      Sum.inl x ∈ P.oldIntoExtended '' U}
    have hEq : {x : P.TotalPoints |
        Sum.inl x ∈ P.oldIntoExtended '' U} = U := by
      ext x
      constructor
      · rintro ⟨y,hy,hVal⟩
        have hyx : y = x := Sum.inl.inj hVal
        simpa only [hyx] using hy
      · intro hx
        exact ⟨x,hx,rfl⟩
    rw [hEq]
    exact hU
  · rw [isOpen_sum_iff]
    constructor
    · change IsOpen {c : P.CentralPoints |
        Sum.inr c ∈ P.oldIntoExtended '' U}
      have hEmpty : {c : P.CentralPoints |
        Sum.inr c ∈ P.oldIntoExtended '' U} = ∅ := by
        ext c
        constructor
        · rintro ⟨y,hy,hEq⟩
          exact False.elim (Sum.inl_ne_inr hEq)
        · intro h
          exact (Set.not_mem_empty c h).elim
      rw [hEmpty]
      exact isOpen_empty
    · rw [isOpen_sum_iff]
      constructor
      · change IsOpen {zw : P.CentralNodeLocal |
          P.centralLocalIntoExtended zw ∈
            P.oldIntoExtended '' U}
        exact P.oldOpenSubset_localPreimage_isOpen U hU
      · rw [isOpen_sum_iff]
        constructor
        · change IsOpen {x : P.ExtendedPlusCore |
            P.extendedPlusCoreIntoTotal x ∈
              P.oldIntoExtended '' U}
          exact P.oldSubset_fullPlusPreimage_isOpen U hU
        · change IsOpen {x : P.ExtendedMinusCore |
            P.extendedMinusCoreIntoTotal x ∈
              P.oldIntoExtended '' U}
          exact P.oldSubset_fullMinusPreimage_isOpen U hU

/-- CORRECTED original noncentral real family OPEN EMBEDDING:
the exact previously constructed two-curve sewn total space
over D* is literally an OPEN subspace of the new true
five-source t=0 extended-family topology.

Neither a new pair of original compact curves nor an abstract
holomorphic family is introduced by this identity inclusion. -/
theorem OriginalFixedTwoCurvePlumbing.oldIntoExtended_isOpenEmbedding_repaired :
    letI : TopologicalSpace P.ExtendedPoints :=
      P.extendedTotalTopologyWithCores
    IsOpenEmbedding P.oldIntoExtended := by
  letI : TopologicalSpace P.ExtendedPoints :=
    P.extendedTotalTopologyWithCores
  exact IsOpenEmbedding.of_continuous_injective_isOpenMap
    P.oldIntoExtended_continuous_repaired
    Sum.inl_injective
    (by
      intro U hU
      exact P.oldIntoExtended_image_isOpen_repaired U hU)

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
