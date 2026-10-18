module

public import RequestProject.Archimedean.WentworthPlumbingOriginalFullDiskSewingKernelGloballyClosed
public import RequestProject.Archimedean.WentworthPlumbingOriginalFullDiskSewingQuotientTopology
public import Mathlib.Topology.Compactness.LocallyCompact
public import Mathlib.Topology.Separation.Hausdorff

set_option autoImplicit false

/-!
# THE TRUE ORIGINAL PHYSICAL FULL-DISK RAW QUOTIENT MAP IS CLOSED

Previous sources establish:
- ONE actual full raw moving-cut carrier from TWO old compact
  projective complex curves, compact over every compact subset
  of the original full complex parameter disk;
- exact original physical sewing equivalence kernel, diagonal
  plus BOTH orientations of the reciprocal physical seam;
- that graph COMPACT/CLOSED over every compact base K, and
  globally CLOSED using local compactness of the complex base;
- literal full raw sewing `fullRawSewing` CONTINUOUS, SURJECTIVE
  and a genuine QUOTIENT MAP onto the CORRECTED five-source
  original sewn family, rather than only a continuous surjection.

To derive TOTAL Hausdorffness from a closed equivalence, we still
need the physical quotient map to be CLOSED, since the full
unpunctured parameter disk is NOT globally compact. This source
establishes it without falsely applying a compact-domain theorem
to the noncompact total family.

For any CLOSED A in the SAME original full raw point space,
its saturation under actual sewing is
  Sat(A) = fullRawSewing⁻¹(fullRawSewing '' A).

For each compact K in the original FULL complex parameter base,
the restricted saturation `Sat(A)∩fullRaw_K` is the second
projection of the true closed subset
  { (x,y) in KernelOver(K) : x∈A }.
The entire KernelOver(K) is COMPACT, and A is CLOSED, so that
intersection is COMPACT; its projection is COMPACT and therefore
CLOSED in the original Hausdorff full raw carrier. This proof
uses the *actual* physical equality relation and exact parameter
preservation, not an abstract proper-fibre assumption.

To pass from compact K to the whole open disk, use actual LOCAL
COMPACTNESS of `FullParameter`: at each raw x outside Sat(A),
choose a compact base neighborhood K of its parameter.
The open interior of its raw parameter inverse image,
intersected with the complement of the proved CLOSED
`Sat(A)∩fullRaw_K`, is an OPEN neighborhood of x avoiding
the global saturation. Thus Sat(A) is GLOBALLY CLOSED.

The already proved physical quotient-topology comparison gives
  IsClosed (fullRawSewing '' A)
    ↔ IsClosed (fullRawSewing⁻¹(fullRawSewing '' A)).
Therefore the ORIGINAL physical sewing projection is a CLOSED
MAP. Together with closed kernel and compact original raw
equivalence classes, this is the final topological input for
separating any two distinct actual sewn points by disjoint
open neighborhoods (the next file).

SOURCE ONLY. No Lean/lake compilation, CI/Actions or axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set Filter
open ArithCoh.Curves
open scoped Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K]
  (σ : K →+* ℂ) {a0 : ℝ}
  (P : OriginalFixedTwoCurvePlumbing σ a0)

local instance closedMapPlusTopology :
    TopologicalSpace (ComplexRationalPoint P.plus.C σ) :=
  complexRationalPointTopology P.plus.C σ
local instance closedMapMinusTopology :
    TopologicalSpace (ComplexRationalPoint P.minus.C σ) :=
  complexRationalPointTopology P.minus.C σ
local instance closedMapRawTopology :
    TopologicalSpace P.FullRawPoints := P.fullRawTopology
local instance closedMapSewnTopology :
    TopologicalSpace P.ExtendedPoints :=
  P.extendedTotalTopologyWithCores
local instance closedMapPlusT2 :
    T2Space (ComplexRationalPoint P.plus.C σ) :=
  complexRationalPoint_t2Space P.plus.C σ
local instance closedMapMinusT2 :
    T2Space (ComplexRationalPoint P.minus.C σ) :=
  complexRationalPoint_t2Space P.minus.C σ
local instance closedMapRawT2 :
    T2Space P.FullRawPoints := inferInstance

/-- The actual saturation of an arbitrary subset of the
one full moving-cut raw original compact-curve family under
the SAME physical full-disk sewing equivalence. -/
def OriginalFixedTwoCurvePlumbing.fullRawSaturation
    (A : Set P.FullRawPoints) :
    Set P.FullRawPoints :=
  P.fullRawSewing ⁻¹' (P.fullRawSewing '' A)

/-- Exact real saturation over compact base K, i.e. only raw
points whose original parameter belongs to K and whose
sewn equivalence class meets the arbitrary original set A. -/
def OriginalFixedTwoCurvePlumbing.fullRawSaturationOver
    (A : Set P.FullRawPoints)
    (D : Set P.FullParameter) :
    Set P.FullRawPoints :=
  P.fullRawSaturation A ∩ {x | x.val.1 ∈ D}

/-- The compact-base saturation is EXACTLY the image under
the SECOND original raw projection of the genuine compact
physical equality kernel graph, intersected with the
closed requirement that its FIRST old curve point is in A. -/
theorem OriginalFixedTwoCurvePlumbing.fullRawSaturationOver_eq_image
    (A : Set P.FullRawPoints) (D : Set P.FullParameter) :
    P.fullRawSaturationOver A D =
      (fun xy : P.FullRawPoints × P.FullRawPoints => xy.2) ''
        (P.fullRawSewingKernelOver D ∩
          {xy | xy.1 ∈ A}) := by
  ext y
  constructor
  · rintro ⟨⟨x,hx,hSame⟩,hyD⟩
    have hParam : x.val.1 = y.val.1 :=
      P.fullRawSewing_eq_parameter x y hSame
    refine ⟨(x,y),⟨⟨hSame,?_⟩,hx⟩,rfl⟩
    rw [hParam]
    exact hyD
  · rintro ⟨⟨x,z⟩,⟨⟨hSame,hxD⟩,hA⟩,hz⟩
    have hZ : z=y := hz
    subst z
    have hyD : y.val.1 ∈ D := by
      rw [← P.fullRawSewing_eq_parameter x y hSame]
      exact hxD
    exact ⟨⟨x,hA,hSame⟩,hyD⟩

/-- Over ANY compact parameter K, saturation of a CLOSED
original raw A is COMPACT, hence CLOSED, in the actual raw
Hausdorff topology. This does NOT require target T2. -/
theorem OriginalFixedTwoCurvePlumbing.fullRawSaturationOver_isCompact
    (A : Set P.FullRawPoints) (hA : IsClosed A)
    (D : Set P.FullParameter) (hD : IsCompact D) :
    IsCompact (P.fullRawSaturationOver A D) := by
  have hKernel : IsCompact (P.fullRawSewingKernelOver D) :=
    P.fullRawSewingKernelOver_compact D hD
  have hFirstClosed : IsClosed
      {xy : P.FullRawPoints × P.FullRawPoints | xy.1 ∈ A} :=
    hA.preimage continuous_fst
  have hGraph : IsCompact
      (P.fullRawSewingKernelOver D ∩
        {xy : P.FullRawPoints × P.FullRawPoints | xy.1 ∈ A}) :=
    hKernel.inter_right hFirstClosed
  rw [P.fullRawSaturationOver_eq_image]
  exact hGraph.image continuous_snd

theorem OriginalFixedTwoCurvePlumbing.fullRawSaturationOver_isClosed
    (A : Set P.FullRawPoints) (hA : IsClosed A)
    (D : Set P.FullParameter) (hD : IsCompact D) :
    IsClosed (P.fullRawSaturationOver A D) :=
  (P.fullRawSaturationOver_isCompact A hA D hD).isClosed

/-- GLOBAL saturation of a CLOSED original full raw set is
CLOSED. The argument uses compact parameter NEIGHBORHOODS,
not the invalid assertion that an arbitrary union of
compact-base closed saturations is automatically closed. -/
theorem OriginalFixedTwoCurvePlumbing.fullRawSaturation_isClosed
    (A : Set P.FullRawPoints) (hA : IsClosed A) :
    IsClosed (P.fullRawSaturation A) := by
  letI : LocallyCompactSpace P.FullParameter :=
    P.fullParameter_locallyCompact
  have hParam : Continuous
      (fun x : P.FullRawPoints => x.val.1) :=
    continuous_fst.comp continuous_subtype_val
  have hOpen : IsOpen (P.fullRawSaturation A)ᶜ := by
    apply isOpen_iff_forall_mem_open.mpr
    intro x hx
    obtain ⟨D,hD,hDnhd⟩ :=
      exists_compact_mem_nhds x.val.1
    let W : Set P.FullRawPoints :=
      {y | y.val.1 ∈ D}
    have hWnhd : W ∈ 𝓝 x :=
      hParam.continuousAt.preimage_mem_nhds hDnhd
    have hInterior : x ∈ interior W :=
      mem_interior_iff_mem_nhds.mpr hWnhd
    have hClosedSlice : IsClosed
        (P.fullRawSaturationOver A D) :=
      P.fullRawSaturationOver_isClosed A hA D hD
    let O : Set P.FullRawPoints :=
      interior W ∩ (P.fullRawSaturationOver A D)ᶜ
    have hOOpen : IsOpen O :=
      isOpen_interior.inter hClosedSlice.isOpen_compl
    have hOMem : x ∈ O := by
      refine ⟨hInterior,?_⟩
      intro hSat
      exact hx hSat.1
    have hOSub : O ⊆ (P.fullRawSaturation A)ᶜ := by
      intro y hy hSat
      have hDmem : y.val.1 ∈ D :=
        interior_subset hy.1
      exact hy.2 ⟨hSat,hDmem⟩
    exact ⟨O,hOSub,hOOpen,hOMem⟩
  exact isClosed_iff_isOpen_compl.mpr hOpen

/-- The actual original full-disk physical RAW→SEWN quotient
map is CLOSED: every original raw CLOSED set has CLOSED
sewn image in the SAME corrected five-source family topology.
This conclusion uses the independently proved quotient-topology
equivalence and the true globally closed physical saturation. -/
theorem OriginalFixedTwoCurvePlumbing.fullRawSewing_isClosedMap :
    IsClosedMap P.fullRawSewing := by
  intro A hA
  have hSat : IsClosed
      (P.fullRawSewing ⁻¹' (P.fullRawSewing '' A)) :=
    P.fullRawSaturation_isClosed A hA
  have hOpen :
      IsOpen (P.fullRawSewing '' A)ᶜ := by
    apply (P.fullRawSewing_isOpen_iff _).mpr
    simpa only [Set.preimage_compl] using hSat.isOpen_compl
  exact hOpen.isClosed_compl

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
