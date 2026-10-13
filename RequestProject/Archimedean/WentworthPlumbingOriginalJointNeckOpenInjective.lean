module

public import RequestProject.Archimedean.WentworthPlumbingOriginalJointNeckImageEquality
public import RequestProject.Archimedean.WentworthPlumbingOriginalJointSeamSaturation
public import Mathlib.Topology.Maps.Basic

set_option autoImplicit false

/-!
# ORIGINAL joint family neck is INJECTIVE and OPEN in its true total topology

The preceding family-level producers proved, for arbitrary open W
in the true joint (t,z) neck, the exact ORIGINAL geometric equality:

  jointNeckPoint '' W
    = totalSewingProjection '' jointRawNeckSlice(W),

where jointRawNeckSlice(W) was proved open and SATURATED
under the actual varying-parameter physical sewing quotient.

It follows that the original already defined jointNeckPoint
is an OPEN MAP on the ACTUAL jointly varying quotient topology.

Its injectivity is also derived mathematically, not supplied:
equality of joint sewn images forces equality of original
complex parameters by the actual family projection. In the
SAME original recut fibre at that parameter, equality of
the original neck images forces equality of complex
coordinates by the previously source-proved fixed-t
original neckPoint injectivity. No arbitrary inverse
family of abstract annuli is assumed.

Thus we have genuinely proved, at SOURCE LEVEL, the two
nontrivial topological properties of the ORIGINAL relative
two-dimensional neck coordinate map. The third property,
JOINT CONTINUITY across the varying balanced seam, is
proved separately via original half-collar closed pasting.
Only then may we claim an actual relative open embedding.

SOURCE ONLY; no Lean/lake compilation, CI or axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K]
  (σ : K →+* ℂ) {a0 : ℝ}
  (P : OriginalFixedTwoCurvePlumbing σ a0)

local instance jointOpenPlusTopology :
    TopologicalSpace (ComplexRationalPoint P.plus.C σ) :=
  complexRationalPointTopology P.plus.C σ
local instance jointOpenMinusTopology :
    TopologicalSpace (ComplexRationalPoint P.minus.C σ) :=
  complexRationalPointTopology P.minus.C σ

/-- Any open subset of the ACTUAL relative joint neck
coordinate subtype is the restriction of an ACTUAL
open subset of ℂ×ℂ already contained in the genuine
joint two-original-curve complex coordinate domain. -/
theorem OriginalFixedTwoCurvePlumbing.jointNeck_open_representation
    (U : Set P.JointNeckCoordinate) (hU : IsOpen U) :
    ∃ W : Set (ℂ × ℂ), IsOpen W ∧
      W ⊆ P.jointNeckSet ∧
      U = {tz : P.JointNeckCoordinate | tz.val ∈ W} := by
  obtain ⟨V,hV,hEq⟩ := isOpen_induced_iff.mp hU
  let W := V ∩ P.jointNeckSet
  have hW : IsOpen W :=
    hV.inter P.jointNeckSet_isOpen
  refine ⟨W,hW,Set.inter_subset_right,?_⟩
  ext tz
  constructor
  · intro ht
    have hInV : tz.val ∈ V := by
      change tz ∈ (Subtype.val ⁻¹' V)
      rwa [hEq]
    exact ⟨hInV,tz.property⟩
  · intro ht
    have hIn : tz ∈ (Subtype.val ⁻¹' V) := ht.1
    rwa [hEq] at hIn

/-- The ACTUAL moving-parameter original-curve sewn
neckPoint is an OPEN MAP from its JOINT complex
(t,z)-domain to the one genuine parameter-varying
original quotient topology.

No invariance-of-domain principle, arbitrary relative
annulus model, or assumed open sewing projection
was used: openness comes from literal original
joint chart-open slices and exact seam saturation. -/
theorem OriginalFixedTwoCurvePlumbing.jointNeckPoint_isOpenMap :
    letI : TopologicalSpace P.TotalPoints := P.totalSewnTopology
    IsOpenMap P.jointNeckPoint := by
  letI : TopologicalSpace P.TotalPreglued := P.totalRawTopology
  letI : TopologicalSpace P.TotalPoints := P.totalSewnTopology
  intro U hU
  obtain ⟨W,hW,hSub,hEq⟩ :=
    P.jointNeck_open_representation U hU
  rw [hEq,P.jointNeckPoint_image_eq_rawSewing W hSub]
  exact P.jointSewingSlice_image_isOpen W hW

/-- If two ACTUAL joint neck coordinates have equal
total sewn images, they have the SAME true complex
plumbing parameter t. -/
theorem OriginalFixedTwoCurvePlumbing.jointNeckPoint_parameter_injective
    (x y : P.JointNeckCoordinate)
    (h : P.jointNeckPoint x = P.jointNeckPoint y) :
    x.val.1 = y.val.1 := by
  have he := congrArg P.parameterProjection h
  rw [P.jointNeckPoint_over_parameter,
    P.jointNeckPoint_over_parameter] at he
  exact he

/-- INJECTIVITY of the actual JOINT original relative
neck coordinate map: equality in the dependent
family quotient first fixes the true t and then
reduces to the existing genuine one-fibre original
neckPoint injectivity. There are no spurious
cross-parameter physical seam identifications. -/
theorem OriginalFixedTwoCurvePlumbing.jointNeckPoint_injective :
    Function.Injective P.jointNeckPoint := by
  intro x y heq
  obtain ⟨⟨t,z⟩,hx⟩ := x
  obtain ⟨⟨s,w⟩,hy⟩ := y
  have ht : t = s :=
    P.jointNeckPoint_parameter_injective
      ⟨(t,z),hx⟩ ⟨(s,w),hy⟩ heq
  subst s
  let τ : P.Parameter := ⟨t,hx.1⟩
  let pl := P.fibreData τ.val τ.property
  have hzw : pl.neckPoint
      ⟨z,P.jointNeck_mem_fibre ⟨(t,z),hx⟩⟩ =
      pl.neckPoint
      ⟨w,P.jointNeck_mem_fibre ⟨(t,w),hy⟩⟩ := by
    have hSigma :
      (⟨τ,pl.neckPoint
        ⟨z,P.jointNeck_mem_fibre ⟨(t,z),hx⟩⟩⟩ :
          P.TotalPoints) =
      ⟨τ,pl.neckPoint
        ⟨w,P.jointNeck_mem_fibre ⟨(t,w),hy⟩⟩⟩ := heq
    exact (Sigma.mk.inj_iff.mp hSigma).2 rfl
  have hz : z = w :=
    congrArg Subtype.val (pl.neckPoint_injective hzw)
  apply Subtype.ext
  exact Prod.ext rfl hz

/-- The genuine joint neck point image is OPEN in the
parameter-dependent original sewn total space; this
includes an entire two-dimensional complex neighborhood
of every physical noncentral seam point, not merely
a collection of open fibrewise necks. -/
theorem OriginalFixedTwoCurvePlumbing.jointNeckPoint_range_isOpen :
    letI : TopologicalSpace P.TotalPoints := P.totalSewnTopology
    IsOpen (Set.range P.jointNeckPoint) := by
  letI : TopologicalSpace P.TotalPoints := P.totalSewnTopology
  exact P.jointNeckPoint_isOpenMap.isOpen_range

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
