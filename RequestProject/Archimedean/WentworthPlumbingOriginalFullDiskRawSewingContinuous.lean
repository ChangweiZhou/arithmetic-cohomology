module

public import RequestProject.Archimedean.WentworthPlumbingOriginalFullDiskRawFiveRegionCover
public import RequestProject.Archimedean.WentworthPlumbingOriginalFullDiskPropernessReduction
public import Mathlib.Topology.Closure

set_option autoImplicit false

/-!
# FULL ORIGINAL PHYSICAL RAW SEWING IS JOINTLY CONTINUOUS ACROSS t=0

The actual original full-disk moving-cut RAW carrier is CLOSED in
one fixed complex base × the SAME two old projective compact
curves. Its physical `fullRawSewing` map is parameter-preserving,
surjective, uses the previously constructed reciprocal seam
CutGlued quotient for t!=0, and at zero uses precisely the old
two-curve primitive marked Quot.

Continuity of its restrictions separately to t!=0 and t=0 does
NOT imply continuity as physical moving seam points approach
the central marked node. The preceding source modules solve
the missing local geometry with actual, not hypothetical, charts:

 (1) Old raw t!=0 space is OPEN EMBEDDED in the full raw carrier.
     The full physical sewing restriction is jointly continuous
     through the OLD real noncentral original quotient map.

 (2) Both old ORIGINAL fixed compact curve exteriors over the FULL
     complex disk are OPEN EMBEDDED in that SAME full raw space,
     and their physical sewing equals the independently
     source-proved corrected continuous extended core maps.

 (3) Both ORIGINAL marked raw node neighborhoods are OPEN
     EMBEDDED in the full raw space. Their real original old
     marked coordinate pairs obey the true physical wedge
       ||t|| ≤ ||z||² or ||t|| ≤ ||w||².
     The extended reciprocal R(t,z)=t/z for z!=0,
     R(t,0)=0 is jointly continuous ON that physical wedge,
     including at the central node, from uniform bound
       ||R(t,z)|| ≤ ||z||.
     Composing with the unchanged old marked charts gives
     jointly continuous (z,R(t,z)) or (R(t,w),w) in the TRUE
     local analytic zw=t smoothing domain. The previous
     SAME-SEWN-POINT theorems prove the ORIGINAL full physical
     raw sewing is exactly the corrected continuous node
     attachment of those coordinates for t!=0 and t=0 alike.

 (4) Every full original raw point belongs to one of these
     FIVE ACTUALLY OPEN regions; the two full original central
     curves are covered by the old fixed exteriors and
     original initial marked disks, and all t!=0 moving
     cuts are in the noncentral region.

This file proves a generic open-embedding-local continuity
lemma by exhibiting an OPEN target-preimage neighborhood at
every source point. It then applies this lemma to each of
the five true original open regions and their actual physical
raw sewing identities, yielding the sought UNCONDITIONAL
source-level `Continuous P.fullRawSewing` in the CORRECTED
five-source total family topology.

No abstract compact-space properness or continuity hypothesis
is introduced. The only mathematical inputs are the SAME
original fixed projective complex curves, their actual moving
balanced cuts, the physical sewn equivalence, and the
already constructed corrected original zw=t atlas.

The full sewn compact-preimage conclusion is obtained in the
next short module by plugging this concrete theorem into the
existing exact closed-raw compactness/physical-surjectivity
reduction. Total-space Hausdorffness remains a separate gap.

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

local instance globalRawPlusTopology :
    TopologicalSpace (ComplexRationalPoint P.plus.C σ) :=
  complexRationalPointTopology P.plus.C σ
local instance globalRawMinusTopology :
    TopologicalSpace (ComplexRationalPoint P.minus.C σ) :=
  complexRationalPointTopology P.minus.C σ
local instance globalRawOldTopology :
    TopologicalSpace P.TotalPreglued := P.totalRawTopology
local instance globalRawFullTopology :
    TopologicalSpace P.FullRawPoints := P.fullRawTopology
local instance globalSewnTopology :
    TopologicalSpace P.ExtendedPoints :=
  P.extendedTotalTopologyWithCores

/-- Genuine OPEN-EMBEDDING local-continuity producer: an actual
physical map F known continuous on one OPEN embedded source
region has an open target-preimage neighborhood around every
point of that region. No false closed/open stratification
pasting theorem is invoked. -/
private theorem openNeighborhood_of_openEmbedding_continuity
    {A : Type*} [TopologicalSpace A]
    (g : A → P.FullRawPoints)
    (hg : IsOpenEmbedding g)
    (hf : Continuous (P.fullRawSewing ∘ g))
    (U : Set P.ExtendedPoints) (hU : IsOpen U)
    (a : A) (ha : P.fullRawSewing (g a) ∈ U) :
    ∃ V : Set P.FullRawPoints,
      V ⊆ P.fullRawSewing ⁻¹' U ∧
      IsOpen V ∧ g a ∈ V := by
  let V : Set P.FullRawPoints :=
    g '' ((P.fullRawSewing ∘ g) ⁻¹' U)
  have hOpen : IsOpen V :=
    hg.isOpenMap _ (hU.preimage hf)
  have hSub : V ⊆ P.fullRawSewing ⁻¹' U := by
    rintro x ⟨b,hb,rfl⟩
    exact hb
  exact ⟨V,hSub,hOpen,⟨a,ha,rfl⟩⟩

/-- MAIN PHYSICAL ORIGINAL FULL-DISK CONTINUITY ENDPOINT:
the TRUE full moving-cut RAW→SEWN map is jointly continuous
in the SAME complex smoothing parameter t and BOTH old compact
projective curve point variables, EVEN THROUGH t=0 and the
collapsing balanced physical seam, for the CORRECTED family
topology which includes the entire original central curves.

Continuity follows from a genuine five-OPEN-region cover of
the original raw carrier and the original physical exact
local sewn maps, not from continuity separately on two
nonclosed parameter strata. -/
theorem OriginalFixedTwoCurvePlumbing.fullRawSewing_continuous :
    Continuous P.fullRawSewing := by
  rw [continuous_def]
  intro U hU
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  rcases P.fullRaw_five_region_cover x with
    ⟨a,ha⟩ | ⟨a,ha⟩ | ⟨a,ha⟩ | ⟨a,ha⟩ | ⟨a,ha⟩
  · have hAt : P.fullRawSewing (P.oldRawIntoFullRaw a) ∈ U := by
      rw [ha]
      exact hx
    obtain ⟨V,hSub,hOpen,hMem⟩ :=
      openNeighborhood_of_openEmbedding_continuity P
        P.oldRawIntoFullRaw P.oldRawIntoFullRaw_isOpenEmbedding
        (by
          have hNon := P.fullRawSewing_nonzero_continuous
          have hEq :
              P.fullRawSewing ∘ P.oldRawIntoFullRaw =
              (P.fullRawSewing ∘
                (Subtype.val : P.FullRawNonzero → P.FullRawPoints)) ∘
                 P.oldRawIntoFullRawNonzero := rfl
          rw [hEq]
          exact hNon.comp P.oldRawIntoFullRawNonzero_continuous)
        U hU a hAt
    refine ⟨V,hSub,hOpen,?_⟩
    rw [← ha]
    exact hMem
  · have hAt : P.fullRawSewing (P.fullPlusCoreIntoRaw a) ∈ U := by
      rw [ha]
      exact hx
    obtain ⟨V,hSub,hOpen,hMem⟩ :=
      openNeighborhood_of_openEmbedding_continuity P
        P.fullPlusCoreIntoRaw
        P.fullPlusCoreIntoRaw_isOpenEmbedding
        P.fullRawSewing_plusCore_continuous U hU a hAt
    refine ⟨V,hSub,hOpen,?_⟩
    rw [← ha]
    exact hMem
  · have hAt : P.fullRawSewing (P.fullMinusCoreIntoRaw a) ∈ U := by
      rw [ha]
      exact hx
    obtain ⟨V,hSub,hOpen,hMem⟩ :=
      openNeighborhood_of_openEmbedding_continuity P
        P.fullMinusCoreIntoRaw
        P.fullMinusCoreIntoRaw_isOpenEmbedding
        P.fullRawSewing_minusCore_continuous U hU a hAt
    refine ⟨V,hSub,hOpen,?_⟩
    rw [← ha]
    exact hMem
  · have hAt : P.fullRawSewing (P.fullPlusRawNodeIntoRaw a) ∈ U := by
      rw [ha]
      exact hx
    obtain ⟨V,hSub,hOpen,hMem⟩ :=
      openNeighborhood_of_openEmbedding_continuity P
        P.fullPlusRawNodeIntoRaw
        P.fullPlusRawNodeIntoRaw_isOpenEmbedding
        P.fullRawSewing_plusMarked_continuous U hU a hAt
    refine ⟨V,hSub,hOpen,?_⟩
    rw [← ha]
    exact hMem
  · have hAt : P.fullRawSewing (P.fullMinusRawNodeIntoRaw a) ∈ U := by
      rw [ha]
      exact hx
    obtain ⟨V,hSub,hOpen,hMem⟩ :=
      openNeighborhood_of_openEmbedding_continuity P
        P.fullMinusRawNodeIntoRaw
        P.fullMinusRawNodeIntoRaw_isOpenEmbedding
        P.fullRawSewing_minusMarked_continuous U hU a hAt
    refine ⟨V,hSub,hOpen,?_⟩
    rw [← ha]
    exact hMem

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
