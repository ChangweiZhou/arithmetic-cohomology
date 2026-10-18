module

public import RequestProject.Archimedean.WentworthPlumbingOriginalFullDiskSewingKernelExact
public import RequestProject.Archimedean.WentworthPlumbingOriginalFullDiskSeamRawGraphCompact
public import RequestProject.Archimedean.WentworthPlumbingOriginalFullDiskRawClosedCompact
public import Mathlib.Topology.Separation.Hausdorff

set_option autoImplicit false

/-!
# THE EXACT ORIGINAL FULL-DISK PHYSICAL EQUIVALENCE GRAPH IS CLOSED OVER EACH COMPACT BASE

The prior original geometric sources now construct a single TRUE
full moving-cut raw carrier from TWO unchanged compact projective
complex curves, with the exact literal physical fullRawSewing
map to the corrected t=0 sewn family. Its kernel was proved to
be precisely identity or one of TWO orientations of the true
balanced physical seam triple
  |z|=|w|=sqrt(|t|), zw=t,
INCLUDING at zero, where z=w=0 forces the two original marked
centers and no other central-curve points.

This module establishes the first GLOBAL CLOSEDNESS theorem for
that entire kernel, relative to ANY compact K of the FULL complex
parameter disk (not just a single fixed fibre).

The relation of raw sewing equality over K is EXACTLY the union:
  (1) DIAGONAL pairs of real original RAW points with t∈K;
  (2) the positive→negative ACTUAL physical seam pair graph
      over K, with the original marked inverse charts;
  (3) the reversed negative→positive physical seam pair graph
      over that SAME K.

The diagonal over K is the continuous diagonal image of
the already source-proved COMPACT original raw parameter
preimage over K. Both directed physical seam graphs are
continuous images of the genuinely COMPACT balanced complex
coordinate domain over K; their compactness was proved without
a discontinuous global choice of real argument t.arg.

Because the original full RAW carrier is a subtype of a
Hausdorff fixed complex parameter×old compact curve product,
all three compact graph pieces are CLOSED. Their finite union
is CLOSED. This yields the WHOLE true generated physical
equivalence graph over EVERY compact base K, including sets
that contain or approach central t=0.

This is NOT YET a proof that the original corrected sewn
global total space is Hausdorff: the topology of its
five-source chart gluing still has to be compared to the
quotient topology of this closed relation. We deliberately
do not invoke the compact Hausdorff quotient theorem on
a different topology without constructing that comparison.

SOURCE ONLY. No Lean/lake compilation, CI/Actions, axiom audit
or new Git branch.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K]
  (σ : K →+* ℂ) {a0 : ℝ}
  (P : OriginalFixedTwoCurvePlumbing σ a0)

local instance exactGraphPlusTopology :
    TopologicalSpace (ComplexRationalPoint P.plus.C σ) :=
  complexRationalPointTopology P.plus.C σ
local instance exactGraphMinusTopology :
    TopologicalSpace (ComplexRationalPoint P.minus.C σ) :=
  complexRationalPointTopology P.minus.C σ
local instance exactGraphRawTopology :
    TopologicalSpace P.FullRawPoints := P.fullRawTopology
local instance exactGraphPlusHausdorff :
    T2Space (ComplexRationalPoint P.plus.C σ) :=
  complexRationalPoint_t2Space P.plus.C σ
local instance exactGraphMinusHausdorff :
    T2Space (ComplexRationalPoint P.minus.C σ) :=
  complexRationalPoint_t2Space P.minus.C σ

/-- The TRUE original full raw diagonal over the specified
complex base K, as a continuous image of the real original
raw K-preimage, rather than a formal assumed closed diagonal. -/
def OriginalFixedTwoCurvePlumbing.fullRawDiagonalOver
    (D : Set P.FullParameter) :
    Set (P.FullRawPoints × P.FullRawPoints) :=
  (fun x : P.FullRawPoints => (x,x)) ''
    {x : P.FullRawPoints | x.val.1 ∈ D}

/-- The diagonal graph over any compact base K is COMPACT
from the earlier actual original compact raw moving-cut
source over K, including t=0. -/
theorem OriginalFixedTwoCurvePlumbing.fullRawDiagonalOver_compact
    (D : Set P.FullParameter) (hD : IsCompact D) :
    IsCompact (P.fullRawDiagonalOver D) := by
  have hRaw : IsCompact {x : P.FullRawPoints | x.val.1 ∈ D} :=
    P.fullRaw_compact_over D hD
  exact hRaw.image (continuous_id.prodMk continuous_id)

/-- The negative→positive graph is the reverse orientation of
the SAME original physical compact seam coordinate image over K. -/
def OriginalFixedTwoCurvePlumbing.fullSeamRawGraphBackwardOver
    (D : Set P.FullParameter) :
    Set (P.FullRawPoints × P.FullRawPoints) :=
  (fun xy : P.FullRawPoints × P.FullRawPoints => (xy.2,xy.1)) ''
    P.fullSeamRawGraphOver D

theorem OriginalFixedTwoCurvePlumbing.fullSeamRawGraphBackwardOver_compact
    (D : Set P.FullParameter) (hD : IsCompact D) :
    IsCompact (P.fullSeamRawGraphBackwardOver D) :=
  (P.fullSeamRawGraphOver_compact D hD).image
    (continuous_snd.prodMk continuous_fst)

/-- EXACT ACTUAL ORIGINAL FULL PHYSICAL SEWING KERNEL over
K: equality under the real full moving-cut sewing AND
the unchanged first raw base parameter lies in K. -/
def OriginalFixedTwoCurvePlumbing.fullRawSewingKernelOver
    (D : Set P.FullParameter) :
    Set (P.FullRawPoints × P.FullRawPoints) :=
  {xy | P.fullRawSewing xy.1 = P.fullRawSewing xy.2 ∧
    xy.1.val.1 ∈ D}

/-- The whole real original physical full-disk equivalence
relation over any parameter subset D is literally the
diagonal plus BOTH actual orientations of the balanced
seam image, with NO spurious original compact-curve collapse. -/
theorem OriginalFixedTwoCurvePlumbing.fullRawSewingKernelOver_eq
    (D : Set P.FullParameter) :
    P.fullRawSewingKernelOver D =
      (P.fullRawDiagonalOver D ∪
        P.fullSeamRawGraphOver D) ∪
        P.fullSeamRawGraphBackwardOver D := by
  ext ⟨x,y⟩
  change (P.fullRawSewing x = P.fullRawSewing y ∧
    x.val.1 ∈ D) ↔ _
  rw [P.fullRawSewing_eq_iff_diagonal_or_seam x y]
  constructor
  · rintro ⟨h,hD⟩
    rcases h with heq | ⟨s,hp,hq⟩ | ⟨s,hq,hp⟩
    · subst y
      exact Or.inl (Or.inl ⟨x,hD,rfl⟩)
    · have hs : s.val.1 ∈ D := by
        rw [hp] at hD
        exact hD
      exact Or.inl (Or.inr
        ⟨s,hs,Prod.ext hp.symm hq.symm⟩)
    · have hs : s.val.1 ∈ D := by
        rw [hq] at hD
        exact hD
      exact Or.inr
        ⟨(P.fullSeamPlusRaw s,P.fullSeamMinusRaw s),
          ⟨s,hs,rfl⟩,Prod.ext hq.symm hp.symm⟩
  · rintro (⟨x',hx',hDiag⟩ | ⟨s,hs,hSeam⟩ |
      ⟨pair,⟨s,hs,hPair⟩,hSwap⟩)
    · have hXY : x=y := by
        have hh := hDiag
        exact (congrArg Prod.fst hh).symm.trans (congrArg Prod.snd hh)
      have hBase : x.val.1 ∈ D := by
        have hx : x=x' := (congrArg Prod.fst hDiag).symm
        rw [hx]
        exact hx'
      exact ⟨by rw [hXY],hBase⟩
    · have hx : x = P.fullSeamPlusRaw s := by
        exact (congrArg Prod.fst hSeam).symm
      have hy : y = P.fullSeamMinusRaw s := by
        exact (congrArg Prod.snd hSeam).symm
      rw [hx,hy]
      exact ⟨P.fullSeamRawPair_sameSewn s,hs⟩
    · have hx : x = P.fullSeamMinusRaw s := by
        rw [← hPair] at hSwap
        exact (congrArg Prod.fst hSwap).symm
      have hy : y = P.fullSeamPlusRaw s := by
        rw [← hPair] at hSwap
        exact (congrArg Prod.snd hSwap).symm
      rw [hx,hy]
      exact ⟨(P.fullSeamRawPair_sameSewn s).symm,hs⟩

/-- The exact full original physical sewing equivalence graph
over ANY compact K⊂the FULL complex base is COMPACT.
This includes all shrinking nonzero seams converging to the
old original marked node at t=0. -/
theorem OriginalFixedTwoCurvePlumbing.fullRawSewingKernelOver_compact
    (D : Set P.FullParameter) (hD : IsCompact D) :
    IsCompact (P.fullRawSewingKernelOver D) := by
  rw [P.fullRawSewingKernelOver_eq]
  exact ((P.fullRawDiagonalOver_compact D hD).union
    (P.fullSeamRawGraphOver_compact D hD)).union
    (P.fullSeamRawGraphBackwardOver_compact D hD)

/-- MAIN COMPLETE SOURCE-LEVEL G1C-3E3a-R5 GRAPH RESULT:
for every compact full-disk base K the original sewn
equivalence kernel graph is CLOSED in the Hausdorff
product of the two identical real original full raw carriers.

The target Hausdorff property requires the separate
quotient-topology comparison; the source does NOT claim
that a continuous surjection onto an arbitrary
non-Hausdorff quotient is automatically Hausdorff. -/
theorem OriginalFixedTwoCurvePlumbing.fullRawSewingKernelOver_isClosed
    (D : Set P.FullParameter) (hD : IsCompact D) :
    IsClosed (P.fullRawSewingKernelOver D) := by
  letI : T2Space P.FullRawPoints := inferInstance
  exact (P.fullRawSewingKernelOver_compact D hD).isClosed

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
