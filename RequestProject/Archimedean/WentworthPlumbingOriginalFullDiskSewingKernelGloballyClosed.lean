module

public import RequestProject.Archimedean.WentworthPlumbingOriginalFullDiskSewingQuotientTopology
public import RequestProject.Archimedean.WentworthPlumbingOriginalFullDiskSewingKernelCompactClosed
public import Mathlib.Topology.Compactness.LocallyCompact
public import Mathlib.Topology.Closure

set_option autoImplicit false

/-!
# THE ENTIRE ORIGINAL FULL-DISK PHYSICAL SEWING KERNEL IS CLOSED, NOT JUST OVER FIXED K

The preceding source proves the exact physical full-disk sewing
equivalence graph is the DIAGONAL plus BOTH orientations of the
actual original balanced reciprocal seam, with no extra raw point
collapse; the seam collapses continuously to only the two original
marked centers at t=0. For EVERY compact parameter set K in the
FULL disk, this entire graph above K is COMPACT and CLOSED in the
Hausdorff original full raw product.

The remaining step to global closedness is LOCAL properness in the
complex parameter, not a false assertion that an infinite union
of compact-base closed kernels is closed. The ORIGINAL full disk D
is an OPEN subset of the locally compact complex plane ℂ and
therefore is itself locally compact.

Given a raw pair (x,y) outside the physical kernel:
- if its two smoothing parameters are different, the open set
  where those parameters differ separates the pair from EVERY
  physical relation point, since the real seam never changes t;
- if both have the same t, choose a COMPACT neighborhood K of t
  inside the FULL disk. The inverse image of that neighborhood
  under the continuous first raw parameter projection is a
  neighborhood of (x,y). Shrink it to its OPEN interior and
  intersect with the complement of the previously proved
  CLOSED compact-base physical equivalence graph over K.
  This OPEN neighborhood contains (x,y) and is disjoint from
  the GLOBAL equivalence graph, since any sewn equality in it
  would necessarily lie in the compact-base kernel over K.

Thus the complement of the global actual physical sewing kernel
is OPEN, and that equivalence graph is globally CLOSED in the
true ORIGINAL Hausdorff raw product. This is not inferred from
fibrewise closedness, but uses explicit local compactness and
the actual uniform shrinking-seam compact graph results.

The target corrected five-source sewn topology is NOW also
source-proved equal to the physical raw quotient topology.
Global Hausdorffness still needs a suitable closed-quotient
separation theorem, because the FULL open parameter disk is
not compact. The next step derives a closed physical quotient
map from the compact raw preimages over local compact base
neighborhoods and then separates distinct classes.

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

local instance fullKernelPlusTopology :
    TopologicalSpace (ComplexRationalPoint P.plus.C σ) :=
  complexRationalPointTopology P.plus.C σ
local instance fullKernelMinusTopology :
    TopologicalSpace (ComplexRationalPoint P.minus.C σ) :=
  complexRationalPointTopology P.minus.C σ
local instance fullKernelRawTopology :
    TopologicalSpace P.FullRawPoints := P.fullRawTopology

/-- The actual entire original physical sewing equivalence
kernel as a set of ordered pairs of points of the SAME full
moving-cut raw family, including all nonzero and central t. -/
def OriginalFixedTwoCurvePlumbing.fullRawSewingKernel :
    Set (P.FullRawPoints × P.FullRawPoints) :=
  {xy | P.fullRawSewing xy.1 = P.fullRawSewing xy.2}

/-- The REAL smoothing base FullParameter is locally compact
because it is the unchanged open complex disk. Its local
compactness is the missing global (not fibrewise) closedness
input for the full physical seam equivalence graph. -/
theorem OriginalFixedTwoCurvePlumbing.fullParameter_locallyCompact :
    LocallyCompactSpace P.FullParameter :=
  P.fullAdmissible_isOpen.locallyCompactSpace

/-- MAIN global physical original equivalence graph CLOSEDNESS.
No infinite union of compact graphs or extra t-dependent
relation is asserted. The proof uses compact neighborhoods
of each same-parameter raw pair and different-parameter
open separation, applying the exact compact-base kernel
closedness theorem from the previous original source. -/
theorem OriginalFixedTwoCurvePlumbing.fullRawSewingKernel_isClosed :
    IsClosed P.fullRawSewingKernel := by
  letI : LocallyCompactSpace P.FullParameter :=
    P.fullParameter_locallyCompact
  let R : Set (P.FullRawPoints × P.FullRawPoints) :=
    P.fullRawSewingKernel
  have hFirst : Continuous
      (fun xy : P.FullRawPoints × P.FullRawPoints => xy.1.val.1) :=
    (continuous_fst.comp continuous_subtype_val).comp continuous_fst
  have hSecond : Continuous
      (fun xy : P.FullRawPoints × P.FullRawPoints => xy.2.val.1) :=
    (continuous_fst.comp continuous_subtype_val).comp continuous_snd
  have hOpen : IsOpen Rᶜ := by
    apply isOpen_iff_forall_mem_open.mpr
    intro xy hOut
    have hNo : P.fullRawSewing xy.1 ≠
        P.fullRawSewing xy.2 := hOut
    by_cases hEqT : xy.1.val.1 = xy.2.val.1
    · obtain ⟨D,hD,hDnhd⟩ :=
        exists_compact_mem_nhds xy.1.val.1
      let W : Set (P.FullRawPoints × P.FullRawPoints) :=
        {ab | ab.1.val.1 ∈ D}
      have hWnhd : W ∈ 𝓝 xy := by
        exact hFirst.continuousAt.preimage_mem_nhds hDnhd
      have hInterior : xy ∈ interior W :=
        mem_interior_iff_mem_nhds.mpr hWnhd
      have hClosedK : IsClosed (P.fullRawSewingKernelOver D) :=
        P.fullRawSewingKernelOver_isClosed D hD
      let O : Set (P.FullRawPoints × P.FullRawPoints) :=
        interior W ∩ (P.fullRawSewingKernelOver D)ᶜ
      have hOOpen : IsOpen O :=
        isOpen_interior.inter hClosedK.isOpen_compl
      have hOMem : xy ∈ O := by
        refine ⟨hInterior,?_⟩
        intro hk
        exact hNo hk.1
      have hOSub : O ⊆ Rᶜ := by
        intro uv huv
        have hDuv : uv.1.val.1 ∈ D :=
          (interior_subset huv.1)
        intro hEq
        have hIn : uv ∈ P.fullRawSewingKernelOver D :=
          ⟨hEq,hDuv⟩
        exact huv.2 hIn
      exact ⟨O,hOSub,hOOpen,hOMem⟩
    · let O : Set (P.FullRawPoints × P.FullRawPoints) :=
        {ab | ab.1.val.1 ≠ ab.2.val.1}
      have hOOpen : IsOpen O :=
        (isClosed_eq hFirst hSecond).isOpen_compl
      have hOSub : O ⊆ Rᶜ := by
        intro uv huv heq
        exact huv (P.fullRawSewing_eq_parameter uv.1 uv.2 heq)
      exact ⟨O,hOSub,hOOpen,hEqT⟩
  exact isClosed_iff_isOpen_compl.mpr hOpen

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
