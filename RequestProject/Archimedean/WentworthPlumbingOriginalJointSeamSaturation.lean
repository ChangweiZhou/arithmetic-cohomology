module

public import RequestProject.Archimedean.WentworthPlumbingOriginalJointRawNeckSlices
public import RequestProject.Archimedean.WentworthPlumbingOriginalNeckOpenSaturation
public import Mathlib.Topology.Constructions

set_option autoImplicit false

/-!
# Joint moving-parameter original neck OPEN slices are fully SATURATED under sewing

The previous module constructed an ACTUAL open family neck slice in
one fixed complex parameter × (original plus curve ⊔ original minus
curve) ambient topological space. It is the inverse image of the
same open source through the genuine parameter-dependent original
cut prequotient inclusion, not a collection of unrelated fixed-t
opens.

A quotient image of an open set need not be open in general.
The first crucial missing family-level theorem is that the
ORIGINAL plus/minus parameter-dependent neck slice is SATURATED
under the true original varying-parameter seam equivalence.

If two prequotient points give the SAME sewn total-family point,
then the complex parameters are equal (by the sigma constructor
index) and the two original cut points are related by the same
fixed-t real geometric EqvGen original sewing relation.
The earlier source already proved that the ORIGINAL fixed-t
two-curve chart-neck slice is invariant under this EXACT EqvGen,
not just under its generating seam pairs.

Because our joint moving slice restricts at t to the SAME old
original fixed-t slice, the total family slice is saturated
under the ACTUAL totalSewingProjection.

Consequently the image of EVERY genuine joint (t,z) OPEN set
under this original sewing quotient is OPEN in the actual
coinduced total-family topology. This does not rely on a
fictitious globally open sewing map or a disjoint fibre topology.

The next source will identify these actual quotient opens
with the image of the ALREADY constructed jointNeckPoint
map, proving a relative open-chart theorem.

SOURCE ONLY. No Lean/lake compilation, CI, or axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K]
  (σ : K →+* ℂ) {a0 : ℝ}
  (P : OriginalFixedTwoCurvePlumbing σ a0)

local instance totalSeamPlusTopology :
    TopologicalSpace (ComplexRationalPoint P.plus.C σ) :=
  complexRationalPointTopology P.plus.C σ
local instance totalSeamMinusTopology :
    TopologicalSpace (ComplexRationalPoint P.minus.C σ) :=
  complexRationalPointTopology P.minus.C σ

/-- Equality of TWO TOTAL original sewn quotient points
forces equality of their ACTUAL complex parameters and,
after that equality, equality of their true original
fixed-t Quot seam classes. There is no new free
parameter-dependent equivalence relation. -/
theorem OriginalFixedTwoCurvePlumbing.totalSewing_same_parameter_and_fibre
    (t s : P.Parameter)
    (u : (P.fibreData t.val t.property).Preglued)
    (v : (P.fibreData s.val s.property).Preglued)
    (h : P.totalSewingProjection ⟨t,u⟩ =
      P.totalSewingProjection ⟨s,v⟩) :
    t = s := by
  exact congrArg Sigma.fst h

/-- On one specific true complex t, equality of total
sewing classes reduces to equality in the SAME ORIGINAL
previously constructed fibrewise quotient. -/
theorem OriginalFixedTwoCurvePlumbing.totalSewing_same_fibre_quotient
    (t : P.Parameter)
    (u v : (P.fibreData t.val t.property).Preglued)
    (h : P.totalSewingProjection ⟨t,u⟩ =
      P.totalSewingProjection ⟨t,v⟩) :
    (Quot.mk (P.fibreData t.val t.property).seamRelation u :
      (P.fibreData t.val t.property).CutGlued) =
    Quot.mk (P.fibreData t.val t.property).seamRelation v := by
  have hSigma :
      (⟨t,Quot.mk (P.fibreData t.val t.property).seamRelation u⟩ :
          P.TotalPoints) =
      ⟨t,Quot.mk (P.fibreData t.val t.property).seamRelation v⟩ := h
  exact (Sigma.mk.inj_iff.mp hSigma).2 rfl

/-- Every original joint moving-cut neck slice is
SATURATED UNDER ALL genuine parameter-dependent original
complex curve seam identifications, not merely fibrewise
under an assumed family of unrelated angular homeomorphisms. -/
theorem OriginalFixedTwoCurvePlumbing.jointRawNeckSlice_saturated
    (W : Set (ℂ × ℂ))
    (x y : P.TotalPreglued)
    (hSame : P.totalSewingProjection x =
      P.totalSewingProjection y) :
    x ∈ P.jointRawNeckSlice W ↔
    y ∈ P.jointRawNeckSlice W := by
  obtain ⟨t,u⟩ := x
  obtain ⟨s,v⟩ := y
  have ht : t = s :=
    P.totalSewing_same_parameter_and_fibre t s u v hSame
  cases ht
  have hQuot :=
    P.totalSewing_same_fibre_quotient t u v hSame
  have hRel : Relation.EqvGen
      (P.fibreData t.val t.property).seamRelation u v :=
    Quot.exact (P.fibreData t.val t.property).seamRelation hQuot
  rw [P.jointRawNeckSlice_fibre W t u,
    P.jointRawNeckSlice_fibre W t v]
  exact (P.fibreData t.val t.property).neckSlice_equivalence_invariant
    (P.jointSliceAt W t) u v hRel

/-- The full original total sewing quotient PREIMAGE of the
joint original neck slice image is exactly the SAME
moving-parameter original pre-sewing slice. -/
theorem OriginalFixedTwoCurvePlumbing.jointRawNeckSlice_preimage
    (W : Set (ℂ × ℂ)) :
    P.totalSewingProjection ⁻¹'
      (P.totalSewingProjection '' P.jointRawNeckSlice W) =
    P.jointRawNeckSlice W := by
  ext x
  constructor
  · rintro ⟨y,hy,heq⟩
    exact (P.jointRawNeckSlice_saturated W y x heq).mp hy
  · intro hx
    exact ⟨x,hx,rfl⟩

/-- The total ORIGINAL sewn quotient of the joint REAL
two-curve neck slice is OPEN in the genuine jointly
parameter-varying sewing quotient topology.

The proof uses actual original curve fixed-ambient openness
and the genuine saturation theorem; an arbitrary quotient
projection need not send every open set to an open image. -/
theorem OriginalFixedTwoCurvePlumbing.jointSewingSlice_image_isOpen
    (W : Set (ℂ × ℂ)) (hW : IsOpen W) :
    letI : TopologicalSpace P.TotalPoints := P.totalSewnTopology
    IsOpen (P.totalSewingProjection '' P.jointRawNeckSlice W) := by
  letI : TopologicalSpace P.TotalPreglued := P.totalRawTopology
  letI : TopologicalSpace P.TotalPoints := P.totalSewnTopology
  apply (isOpen_coinduced).mpr
  rw [P.jointRawNeckSlice_preimage]
  exact P.jointRawNeckSlice_isOpen W hW

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
