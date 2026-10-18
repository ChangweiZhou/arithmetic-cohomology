module

public import RequestProject.Jorgenson.ForwardSpinCoverPhysicalExactTwoSheets
public import RequestProject.Jorgenson.ForwardSpinCoverPhysicalAreaPushforward
public import Mathlib.Topology.Covering.Quotient
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.Separation.Basic

/-!
# ORIGINAL complex-period x/y/diagonal maps are ACTUAL topological double coverings

The old original-object sources have already PROVED the actual
continuous surjective physical complex quotient homomorphisms

  P_c : C/Lambda_cover(c) -> C/Lambda_base

and their EXACT kernels {0, nonzero physical deck point}.  The
geometric base is the original complex-period quotient, not an
independently substituted abstract torus.

Merely knowing every fibre has two points does not prove a covering
map.  This source supplies the missing topological argument using
Mathlib's genuine general theorem for a quotient map of topological
groups with DISCRETE KERNEL:

  Topology.IsQuotientMap.
    isAddQuotientCoveringMap_of_isDiscrete_ker_addMonoidHom.

Here the physical source is COMPACT, because its actual complex
quotient homeomorphism maps it onto the compact two-torus.  The target
is HAUSDORFF for the corresponding original base quotient reason.
Hence the continuous surjective original geometric P_c is a
QUOTIENT MAP.  Its exact TWO-ELEMENT kernel is discrete, so the
general theorem produces an ACTUAL IsCoveringMap certificate, with
local evenly-covered trivializations over EVERY base point.

This is a noncircular local covering theorem: no sheet atlas,
IsCoveringMap, or bundle structure is passed as a hypothesis.
It consumes the existing independently constructed quotient,
deck-point and degree-two kernel only.

New source-level Lean candidates; NO Lean/Lake compilation or CI.
-/

@[expose] public noncomputable section

open Set Topology

namespace ArithCoh.Jorgenson.ForwardFlatTorus

/-- The physical original covering quotient is a compact space
because its genuine two-complex-period coordinate homeomorphism
takes it onto the compact Fourier torus. -/
theorem originalSpinPhysicalCover_compactSpace
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    CompactSpace (OriginalSpinPhysicalCover c a b hb) :=
  (originalCoverPhysicalQuotientHomeomorph c a b hb).symm.compactSpace

/-- The original base complex-period torus is Hausdorff, again
derived from the old actual complex quotient coordinate chart. -/
theorem originalSpinGeometricBase_t2Space
    (a b : ℝ) (hb : 0 < b) :
    T2Space (OriginalSpinGeometricBase a b hb) :=
  (flatComplexQuotientHomeomorph a b hb.ne').symm.t2Space

/-- The physical deck-point kernel has exactly TWO elements,
hence it is finite and discrete.  This theorem uses the
independently proved original physical degree-two kernel, not a
free discrete-subgroup assumption. -/
theorem originalCoverPhysicalToBase_kernel_finite
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    ((originalCoverPhysicalToBaseHom c a b hb).ker :
      Set (OriginalSpinPhysicalCover c a b hb)).Finite := by
  let d := originalCoverPhysicalDeckPoint c a b hb
  have hsubset :
      ((originalCoverPhysicalToBaseHom c a b hb).ker :
        Set (OriginalSpinPhysicalCover c a b hb)) ⊆ {0,d} := by
    intro x hx
    obtain hzero | hdeck :=
      (originalCoverPhysicalToBaseHom_kernel_exact c a b hb x).mp hx
    · exact (Set.mem_insert_iff).mpr (Or.inl hzero)
    · exact (Set.mem_insert_iff).mpr
        (Or.inr (Set.mem_singleton_iff.mpr hdeck))
  exact (Set.toFinite ({0, d} : Set (OriginalSpinPhysicalCover c a b hb))).subset hsubset

/-- The genuine physical deck subgroup is DISCRETE in its
original complex quotient topology, since it consists of the
two distinct values 0 and delta. -/
theorem originalCoverPhysicalToBase_kernel_isDiscrete
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    IsDiscrete
      ((originalCoverPhysicalToBaseHom c a b hb).ker :
        Set (OriginalSpinPhysicalCover c a b hb)) := by
  letI : T2Space (OriginalSpinPhysicalCover c a b hb) :=
    (originalCoverPhysicalQuotientHomeomorph c a b hb).symm.t2Space
  exact (originalCoverPhysicalToBase_kernel_finite c a b hb).isDiscrete

/-- The original 2-to-1 geometric complex quotient map is a
TRUE quotient map.  The proof uses genuine compactness,
Hausdorffness, continuity and SURJECTIVITY, not a postulated
quotient topology equality. -/
theorem originalCoverPhysicalToBase_isQuotientMap
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    Topology.IsQuotientMap (originalCoverPhysicalToBaseHom c a b hb) := by
  letI : CompactSpace (OriginalSpinPhysicalCover c a b hb) :=
    originalSpinPhysicalCover_compactSpace c a b hb
  letI : T2Space (OriginalSpinGeometricBase a b hb) :=
    originalSpinGeometricBase_t2Space a b hb
  exact IsClosedMap.isQuotientMap
    (originalCoverPhysicalToBaseHom_continuous c a b hb).isClosedMap
    (originalCoverPhysicalToBaseHom_continuous c a b hb)
    (originalCoverPhysicalToBaseHom_surjective c a b hb)

/-- The ORIGINAL physical complex-period 2-sheet map is a
genuine quotient covering map for its ACTUAL discrete geometric
deck subgroup.  No IsCoveringMap hypothesis appears. -/
theorem originalCoverPhysicalToBase_isAddQuotientCoveringMap
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    IsAddQuotientCoveringMap
      (originalCoverPhysicalToBaseHom c a b hb)
      (originalCoverPhysicalToBaseHom c a b hb).ker :=
  (originalCoverPhysicalToBase_isQuotientMap c a b hb).isAddQuotientCoveringMap_of_isDiscrete_ker_addMonoidHom
      (originalCoverPhysicalToBase_kernel_isDiscrete c a b hb)

/-- MAIN J09d2c TOPLOGICAL ENDPOINT: the actual original
physical x/y/diagonal complex-period quotient-to-base map is
an evenly covered topological double covering, with its
previously proved exactly TWO distinct geometric fibre points. -/
theorem originalCoverPhysicalToBase_isCoveringMap
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    IsCoveringMap (originalCoverPhysicalToBaseHom c a b hb) :=
  (originalCoverPhysicalToBase_isAddQuotientCoveringMap c a b hb).isCoveringMap

/-- At EACH ACTUAL original base point the covering has an
evenly-covered neighborhood.  The underlying local charts are
obtained from Mathlib's constructive covering trivialization
and the source-proved physical period quotient map. -/
theorem originalCoverPhysicalToBase_evenlyCovered
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (y : OriginalSpinGeometricBase a b hb) :
    IsEvenlyCovered
      (originalCoverPhysicalToBaseHom c a b hb) y
      ((originalCoverPhysicalToBaseHom c a b hb) ⁻¹' {y}) :=
  originalCoverPhysicalToBase_isCoveringMap c a b hb y

/-- In particular, the true physical two-fold cover is locally
a homeomorphism and an open map. This removes the prior J09d2c
topological-covering obstruction for the genuine original base. -/
theorem originalCoverPhysicalToBase_isLocalHomeomorph
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    IsLocalHomeomorph (originalCoverPhysicalToBaseHom c a b hb) :=
  (originalCoverPhysicalToBase_isCoveringMap c a b hb).isLocalHomeomorph

end ArithCoh.Jorgenson.ForwardFlatTorus
