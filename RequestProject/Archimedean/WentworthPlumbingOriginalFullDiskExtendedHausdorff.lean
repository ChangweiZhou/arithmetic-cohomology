module

public import RequestProject.Archimedean.WentworthPlumbingOriginalFullDiskSewingClosedMap
public import RequestProject.Archimedean.WentworthPlumbingOriginalFullDiskRawClosedCompact
public import RequestProject.Archimedean.WentworthPlumbingOriginalFullDiskSewingKernelGloballyClosed
public import Mathlib.Topology.Separation.Hausdorff

set_option autoImplicit false

/-!
# THE CORRECTED ORIGINAL FULL-DISK WENTWORTH SEWN TOTAL FAMILY IS HAUSDORFF

This is the genuine G1C-3E3a-R5 global T2 separation endpoint for
the SAME original two-projective-compact-curve physical smoothing,
not a different analytic model or an arbitrarily chosen quotient.

The previous original geometry now has SOURCE-CANDIDATE proofs of:
- a single TRUE full moving-cut raw family from the two unchanged
  compact Hausdorff complex projective curve point spaces;
- the literal original raw sewing map, SURJECTIVE, jointly
  CONTINUOUS at and across t=0, exact parameter preservation;
- the comparison proving the CORRECTED five-source sewn topology
  is the genuine QUOTIENT topology of this same physical map;
- the EXACT full kernel relation, with only the diagonal and
  the positive/negative moving balanced reciprocal seam pairs;
- global CLOSEDNESS of that relation, including its shrinking
  limit consisting only of the two original marked centers;
- compact raw inverse images over every compact parameter set,
  and the resultant CLOSEDNESS of the physical quotient map.

For any two DISTINCT points u,v of the CORRECTED sewn total:
choose actual original raw representatives x,w via the
proved physical map surjectivity. Their raw equivalence
classes are the inverse images of {u} and {v} under that
SAME literal physical fullRawSewing map.

Each equivalence class is CLOSED in the original raw space
because the full physical equality kernel graph is CLOSED:
hold one original raw coordinate fixed and take a continuous
preimage of that closed graph. Every class lies entirely in
the raw fibre over its representative's ONE complex t, by
true original parameter conservation. That raw fibre is
COMPACT as the inverse image of the compact singleton
parameter, using the original closed full-disk moving-cut
raw compactness. Thus both classes are COMPACT.

The two classes are DISJOINT since u≠v. The original RAW
space is Hausdorff as a subtype of the fixed original
complex parameter × sum of two Hausdorff original compact
projective curves. Hence their compact classes have
DISJOINT OPEN raw neighborhoods U,V, by the same Mathlib
`SeparatedNhds.of_isCompact_isCompact` producer used in
the previous ORIGINAL fixed-fibre Hausdorff construction.

Use the CLOSED ORIGINAL physical sewing projection to push
the complements Uᶜ,Vᶜ down to CLOSED sewn subsets, and define
the OPEN target neighborhoods
  U' = (fullRawSewing '' Uᶜ)ᶜ,
  V' = (fullRawSewing '' Vᶜ)ᶜ.
These contain u,v respectively, since their complete
original raw equivalence classes lie inside U,V. They are
DISJOINT: any sewn point in their intersection has a
raw representative by genuine surjectivity, necessarily
inside BOTH disjoint raw neighborhoods, impossible.

This constructs actual disjoint OPEN neighborhoods of every
distinct original sewn pair, proving
  T2Space P.ExtendedPoints
with the CORRECTED five-source unpunctured topology and its
true central marked two-curve Quot. It is NOT inferred from
local analyticity, raw compactness alone, or Hausdorff
individual fibres.

This closes the first geometric proper/topological
Hausdorffness mathematical gap at SOURCE-CANDIDATE level.
Together with prior compact-preimage results it supports a
full topologically proper map between Hausdorff spaces,
but analytic flatness and convergent nodal local ring
identification remain independent OPEN mathematical gaps.

SOURCE ONLY. No Lean/lake compilation, CI/Actions, new branch
or recursive axiom audit. Kernel acceptance is NOT asserted.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K]
  (σ : K →+* ℂ) {a0 : ℝ}
  (P : OriginalFixedTwoCurvePlumbing σ a0)

local instance hausdorffPlusPointTopology :
    TopologicalSpace (ComplexRationalPoint P.plus.C σ) :=
  complexRationalPointTopology P.plus.C σ
local instance hausdorffMinusPointTopology :
    TopologicalSpace (ComplexRationalPoint P.minus.C σ) :=
  complexRationalPointTopology P.minus.C σ
local instance hausdorffPlusT2 :
    T2Space (ComplexRationalPoint P.plus.C σ) :=
  complexRationalPoint_t2Space P.plus.C σ
local instance hausdorffMinusT2 :
    T2Space (ComplexRationalPoint P.minus.C σ) :=
  complexRationalPoint_t2Space P.minus.C σ
local instance hausdorffRawTopology :
    TopologicalSpace P.FullRawPoints := P.fullRawTopology
local instance hausdorffRawT2 :
    T2Space P.FullRawPoints := inferInstance

/-- Every exact physical FULL raw equivalence class is CLOSED:
it is a one-sided continuous section of the independently
proved globally closed original balanced-seam kernel graph. -/
theorem OriginalFixedTwoCurvePlumbing.fullRawSewing_class_isClosed
    (x : P.FullRawPoints) :
    IsClosed {r : P.FullRawPoints |
      P.fullRawSewing r = P.fullRawSewing x} := by
  have hClosed : IsClosed P.fullRawSewingKernel :=
    P.fullRawSewingKernel_isClosed
  exact hClosed.preimage (continuous_id.prodMk continuous_const)

/-- Every exact original physical equivalence class is COMPACT,
not by assuming a globally compact FULL open-disk family, but
because its real parameter is the SAME fixed t and the
FULL original raw fibre over that singleton t is compact. -/
theorem OriginalFixedTwoCurvePlumbing.fullRawSewing_class_isCompact
    (x : P.FullRawPoints) :
    IsCompact {r : P.FullRawPoints |
      P.fullRawSewing r = P.fullRawSewing x} := by
  have hFibre : IsCompact
      {r : P.FullRawPoints | r.val.1 ∈
        ({x.val.1} : Set P.FullParameter)} :=
    P.fullRaw_compact_over {x.val.1} isCompact_singleton
  have hClosed :=
    P.fullRawSewing_class_isClosed x
  have hSub :
      {r : P.FullRawPoints |
        P.fullRawSewing r = P.fullRawSewing x} ⊆
      {r : P.FullRawPoints |
        r.val.1 ∈ ({x.val.1} : Set P.FullParameter)} := by
    intro r hr
    exact P.fullRawSewing_eq_parameter r x hr
  exact hFibre.of_isClosed_subset hClosed hSub

/-- MAIN G1C-3E3a-R5 ORIGINAL FULL COMPLEX FAMILY T2 ENDPOINT:
the actual CORRECTED sewn total-space topology is HAUSDORFF.
It is the SAME genuine physical two-original-curve cut-and-sewn
family including the original compact marked nodal central fibre.

The global relation is closed and the actual full raw sewing
projection closed/quotient, with each class compact. This is a
real separatedness theorem and does not assume an already
Hausdorff target to prove itself. -/
theorem OriginalFixedTwoCurvePlumbing.originalExtendedTotal_t2Space_repaired :
    letI : TopologicalSpace P.ExtendedPoints :=
      P.extendedTotalTopologyWithCores
    T2Space P.ExtendedPoints := by
  letI : TopologicalSpace P.ExtendedPoints :=
    P.extendedTotalTopologyWithCores
  have hClosedMap : IsClosedMap P.fullRawSewing :=
    P.fullRawSewing_isClosedMap
  refine ⟨?_⟩
  intro y z hyz
  obtain ⟨x,hx⟩ := P.fullRawSewing_surjective y
  obtain ⟨w,hw⟩ := P.fullRawSewing_surjective z
  let Fx : Set P.FullRawPoints :=
    {r | P.fullRawSewing r = P.fullRawSewing x}
  let Fw : Set P.FullRawPoints :=
    {r | P.fullRawSewing r = P.fullRawSewing w}
  have hFx : IsCompact Fx :=
    P.fullRawSewing_class_isCompact x
  have hFw : IsCompact Fw :=
    P.fullRawSewing_class_isCompact w
  have hDisjoint : Disjoint Fx Fw := by
    apply Set.disjoint_left.mpr
    intro r hrx hrw
    apply hyz
    calc
      y = P.fullRawSewing x := hx.symm
      _ = P.fullRawSewing r := hrx.symm
      _ = P.fullRawSewing w := hrw
      _ = z := hw
  obtain ⟨U,V,hUOpen,hVOpen,hFxU,hFwV,hUVDis⟩ :=
    SeparatedNhds.of_isCompact_isCompact hFx hFw hDisjoint
  let U' : Set P.ExtendedPoints :=
    (P.fullRawSewing '' Uᶜ)ᶜ
  let V' : Set P.ExtendedPoints :=
    (P.fullRawSewing '' Vᶜ)ᶜ
  have hU'Open : IsOpen U' :=
    (hClosedMap Uᶜ hUOpen.isClosed_compl).isOpen_compl
  have hV'Open : IsOpen V' :=
    (hClosedMap Vᶜ hVOpen.isClosed_compl).isOpen_compl
  have hyU' : y ∈ U' := by
    intro hBad
    obtain ⟨r,hr,hEq⟩ := hBad
    have hrFx : r ∈ Fx := hEq.trans hx.symm
    exact hr (hFxU hrFx)
  have hzV' : z ∈ V' := by
    intro hBad
    obtain ⟨r,hr,hEq⟩ := hBad
    have hrFw : r ∈ Fw := hEq.trans hw.symm
    exact hr (hFwV hrFw)
  have hUV : Disjoint U' V' := by
    apply Set.disjoint_left.mpr
    intro p hpU hpV
    obtain ⟨r,hr⟩ := P.fullRawSewing_surjective p
    have hrU : r ∈ U := by
      by_contra hNot
      exact hpU ⟨r,hNot,hr⟩
    have hrV : r ∈ V := by
      by_contra hNot
      exact hpV ⟨r,hNot,hr⟩
    exact (Set.disjoint_left.mp hUVDis) hrU hrV
  exact ⟨U',V',hU'Open,hV'Open,hyU',hzV',hUV⟩

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
