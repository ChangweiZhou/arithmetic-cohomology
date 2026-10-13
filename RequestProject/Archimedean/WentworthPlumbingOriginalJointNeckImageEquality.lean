module

public import RequestProject.Archimedean.WentworthPlumbingOriginalJointSeamSaturation
public import RequestProject.Archimedean.WentworthPlumbingOriginalJointHolomorphicNeck
public import RequestProject.Archimedean.WentworthPlumbingOriginalNeckImageEquivalence

set_option autoImplicit false

/-!
# The TRUE joint original neck image equals the moving-cut open sewing slice

The preceding source proves the original moving-parameter
prequotient neck slices are open and saturated in ONE fixed
complex curve pair. But the quotient of these slices must
be identified with the ACTUAL previously constructed
`jointNeckPoint : JointNeckCoordinate -> TotalPoints`,
or no open-chart statement about the genuine map follows.

For any W subset of the already constructed JOINT original
complex coordinate neck domain, the section W_t at one true
parameter t lies in the old original `neckCoordinateSet`
of the SAME recut compact projective curves. This is proved
by the previous original joint marked-chart membership.

On each genuine fibre, `neckPoint_image_eq_quotient_slices`
already equates the original sewn neck image and the
geometric positive/negative original chart-slice quotient.

This file transports that equality through the ACTUAL
dependent total family, preserving the true complex t and
its parameter-dependent quotient rather than treating the
family as a disjoint array of unrelated surface models.

MAIN IDENTITY, for every W subset of the real joint neck:
 jointNeckPoint '' (W restricted to the neck subtype)
   = totalSewingProjection '' jointRawNeckSlice(W).

The right-hand side was PROVED open for OPEN W by the
new genuine total-family topological saturation argument.

This is the exact geometric input for proving the new
joint neck map is OPEN on its whole domain. Continuity
and analytic extension over the two physically closed
balanced half-collars are separate next lemmas.

SOURCE ONLY. No Lean/lake compilation, CI or axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K]
  (σ : K →+* ℂ) {a0 : ℝ}
  (P : OriginalFixedTwoCurvePlumbing σ a0)

/-- If a joint (t,z)-coordinate belongs to an actual subset W
of the real ORIGINAL joint neck, then the same z belongs to
the previous genuine original fixed-t neckCoordinateSet.
The two projective curves and marked charts are unchanged. -/
theorem OriginalFixedTwoCurvePlumbing.jointSliceAt_subset_fibreNeck
    (W : Set (ℂ × ℂ)) (hW : W ⊆ P.jointNeckSet)
    (t : P.Parameter) :
    P.jointSliceAt W t ⊆
      (P.fibreData t.val t.property).neckCoordinateSet := by
  intro z hz
  let tz : P.JointNeckCoordinate :=
    ⟨(t.val,z),hW hz⟩
  exact P.jointNeck_mem_fibre tz

/-- The true ORIGINAL joint neck map at an explicit parameter
and original joint coordinate has, by its literal construction,
the SAME original fibrewise physical neckPoint previously
proved to have the precise original open image. -/
theorem OriginalFixedTwoCurvePlumbing.jointNeckPoint_fibre
    (t : P.Parameter) (z : ℂ)
    (hJ : (t.val,z) ∈ P.jointNeckSet) :
    P.jointNeckPoint ⟨(t.val,z),hJ⟩ =
      (⟨t,(P.fibreData t.val t.property).neckPoint
        ⟨z,P.jointNeck_mem_fibre ⟨(t.val,z),hJ⟩⟩⟩ :
          P.TotalPoints) := rfl

/-- Every joint original-curve sewn neck image point belongs
to the ORIGINAL sewn image of the jointly open moving-cut
raw chart slices, retaining its actual parameter. -/
theorem OriginalFixedTwoCurvePlumbing.jointNeckPoint_image_subset_rawSewing
    (W : Set (ℂ × ℂ)) (hW : W ⊆ P.jointNeckSet) :
    P.jointNeckPoint '' {tz : P.JointNeckCoordinate | tz.val ∈ W} ⊆
      P.totalSewingProjection '' P.jointRawNeckSlice W := by
  rintro y ⟨tz,htz,rfl⟩
  let t : P.Parameter := P.jointParameter tz
  let pl := P.fibreData t.val t.property
  let z : pl.NeckCoordinate :=
    ⟨tz.val.2,P.jointNeck_mem_fibre tz⟩
  have hSlice :
      z ∈ {v : pl.NeckCoordinate |
        v.val ∈ P.jointSliceAt W t} := htz
  have hEq :
      pl.neckPoint z ∈
        (fun u : pl.Preglued =>
          (Quot.mk pl.seamRelation u : pl.CutGlued)) ''
        pl.neckSliceUnion (P.jointSliceAt W t) := by
    rw [← pl.neckPoint_image_eq_quotient_slices
      (P.jointSliceAt W t)
      (P.jointSliceAt_subset_fibreNeck W hW t)]
    exact ⟨z,hSlice,rfl⟩
  obtain ⟨u,hu,hvalue⟩ := hEq
  refine ⟨⟨t,u⟩,?_,?_⟩
  · exact (P.jointRawNeckSlice_fibre W t u).mpr hu
  · change (⟨t,Quot.mk pl.seamRelation u⟩ : P.TotalPoints) =
      ⟨t,pl.neckPoint z⟩
    exact congrArg (fun v : pl.CutGlued =>
      (⟨t,v⟩ : P.TotalPoints)) hvalue

/-- Every original cut-point in a jointly open saturated
family chart slice is in fact the already constructed
ACTUAL jointNeckPoint image. The proof reduces it to the
previously proved SAME ORIGINAL fixed-t neck image identity;
the complex t-index is not modified. -/
theorem OriginalFixedTwoCurvePlumbing.jointRawSewing_image_subset_neckPoint
    (W : Set (ℂ × ℂ)) (hW : W ⊆ P.jointNeckSet) :
    P.totalSewingProjection '' P.jointRawNeckSlice W ⊆
      P.jointNeckPoint '' {tz : P.JointNeckCoordinate | tz.val ∈ W} := by
  rintro y ⟨⟨t,u⟩,hu,rfl⟩
  let pl := P.fibreData t.val t.property
  have huFibre : u ∈ pl.neckSliceUnion
      (P.jointSliceAt W t) :=
    (P.jointRawNeckSlice_fibre W t u).mp hu
  have hImage :
      (Quot.mk pl.seamRelation u : pl.CutGlued) ∈
        pl.neckPoint '' {z : pl.NeckCoordinate |
          z.val ∈ P.jointSliceAt W t} := by
    rw [pl.neckPoint_image_eq_quotient_slices
      (P.jointSliceAt W t)
      (P.jointSliceAt_subset_fibreNeck W hW t)]
    exact ⟨u,huFibre,rfl⟩
  obtain ⟨z,hz,hvalue⟩ := hImage
  have hJoint : (t.val,z.val) ∈ P.jointNeckSet :=
    hW hz
  let tz : P.JointNeckCoordinate :=
    ⟨(t.val,z.val),hJoint⟩
  refine ⟨tz,hz,?_⟩
  change P.jointNeckPoint tz =
      (⟨t,Quot.mk pl.seamRelation u⟩ : P.TotalPoints)
  rw [P.jointNeckPoint_fibre t z.val hJoint]
  exact congrArg (fun v : pl.CutGlued =>
    (⟨t,v⟩ : P.TotalPoints)) hvalue.symm

/-- MAIN actual ORIGINAL parameter-dependent neck image
identity, derived from fixed original complex curves,
true moving balanced disk cuts and the actual sewn quotient.
This identity is needed to prove a JOINT open embedding. -/
theorem OriginalFixedTwoCurvePlumbing.jointNeckPoint_image_eq_rawSewing
    (W : Set (ℂ × ℂ)) (hW : W ⊆ P.jointNeckSet) :
    P.jointNeckPoint '' {tz : P.JointNeckCoordinate | tz.val ∈ W} =
      P.totalSewingProjection '' P.jointRawNeckSlice W :=
  Set.Subset.antisymm
    (P.jointNeckPoint_image_subset_rawSewing W hW)
    (P.jointRawSewing_image_subset_neckPoint W hW)

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
