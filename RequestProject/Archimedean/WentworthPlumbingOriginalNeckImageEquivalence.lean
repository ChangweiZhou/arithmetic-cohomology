module

public import RequestProject.Archimedean.WentworthPlumbingOriginalNeckOpenSaturation
public import RequestProject.Archimedean.WentworthPlumbingOriginalNeckContinuous
public import RequestProject.Archimedean.WentworthPlumbingOriginalNeckAnalyticOverlap
public import Mathlib.Topology.Constructions

set_option autoImplicit false

/-!
# ORIGINAL sewn neckPoint image = image of actual saturated chart-open slices

The previous module proved that the plus and minus original
cut-curve chart slices associated to an open complex neck
coordinate subset W have an OPEN image in the genuine final
sewing quotient, because their union is saturated under
the actual z_plus*z_minus=t seam relation.

We now show this is EXACTLY the image of the already
constructed genuine piecewise original-chart map
  neckPoint : NeckCoordinate -> CutGlued.

For the original positive cut points use z=chart_plus(p);
the original cut condition forces |z|>=sqrt(|t|).
For original negative cut points use z=t/chart_minus(q);
the ORIGINAL minus cut condition forces |z|<=sqrt(|t|),
and the proven reciprocal involution recovers q.

Conversely every neckPoint value is represented by exactly
one of those two original chart slices, according to its
physical radial side. At the balanced seam, the old actual
seam-gluing theorem makes the representations agree.

No OPEN-MAP hypothesis, abstract chart homeomorphism or
arbitrary geometric boundary identification is introduced.
This is the exact source-level identification needed to
deduce neckPoint is an OPEN EMBEDDING in the next producer.

SOURCE ONLY, no Lean/lake compilation, CI or axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)
variable {a : ℝ} (pl : OriginalBalancedCutPlumbing σ a)

local instance positiveOriginalNeckImageTopology :
    TopologicalSpace (ComplexRationalPoint pl.plus.C σ) :=
  complexRationalPointTopology pl.plus.C σ
local instance negativeOriginalNeckImageTopology :
    TopologicalSpace (ComplexRationalPoint pl.minus.C σ) :=
  complexRationalPointTopology pl.minus.C σ

/-- Each ACTUAL original positive cut-curve chart slice
is represented by the PREVIOUS original neckPoint, using
the original coordinate value z_plus=chart_plus(p). -/
theorem OriginalBalancedCutPlumbing.positiveNeckSlice_mem_image
    (W : Set ℂ) (hSub : W ⊆ pl.neckCoordinateSet)
    (p : pl.plus.CutPoint)
    (hp : p ∈ pl.positiveNeckSlice W) :
    ∃ z : pl.NeckCoordinate,
      z.val ∈ W ∧ pl.neckPoint z = pl.inclPlus p := by
  let z : pl.NeckCoordinate :=
    ⟨pl.plus.originalChart p.val, hSub hp.2⟩
  have hR : Real.exp a ≤ ‖z.val‖ := p.property hp.1
  have hOriginal :
      pl.plusCutOfOuter z hR = p := by
    apply Subtype.ext
    change pl.plus.originalChart.symm
      (pl.plus.originalChart p.val) = p.val
    exact pl.plus.originalChart.left_inv hp.1
  refine ⟨z,hp.2,?_⟩
  rw [pl.neckPoint_outer z hR,hOriginal]

/-- Each ACTUAL negative compact-curve chart slice is also
represented by the SAME neckPoint, with genuine positive-side
coordinate z=t/chart_minus(q), not an independently supplied
minus-coordinate parametrization. -/
theorem OriginalBalancedCutPlumbing.negativeNeckSlice_mem_image
    (W : Set ℂ) (hSub : W ⊆ pl.neckCoordinateSet)
    (q : pl.minus.CutPoint)
    (hq : q ∈ pl.negativeNeckSlice W) :
    ∃ z : pl.NeckCoordinate,
      z.val ∈ W ∧ pl.neckPoint z = pl.inclMinus q := by
  let w : ℂ := pl.minus.originalChart q.val
  have hw : w ≠ 0 := hq.2.1
  let z : pl.NeckCoordinate :=
    ⟨pl.t/w, hSub hq.2.2⟩
  have hR : Real.exp a ≤ ‖w‖ := q.property hq.1
  have hwPos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hInner : ‖z.val‖ ≤ Real.exp a := by
    change ‖pl.t/w‖ ≤ Real.exp a
    rw [norm_div]
    apply (div_le_iff₀ hwPos).mpr
    calc
      ‖pl.t‖ = (Real.exp a)^2 :=
        pl.norm_parameter_eq_cutRadius_sq
      _ = Real.exp a * Real.exp a := pow_two _
      _ ≤ Real.exp a * ‖w‖ :=
        mul_le_mul_of_nonneg_left hR (Real.exp_pos a).le
      _ = ‖w‖ * Real.exp a := mul_comm _ _
  have hInv : pl.t/z.val = w := by
    change pl.t/(pl.t/w) = w
    exact plumbingExchange_involutive pl.t w pl.ht hw
  have hOriginal :
      pl.minusCutOfInner z hInner = q := by
    apply Subtype.ext
    change pl.minus.originalChart.symm
      (pl.t/z.val) = q.val
    rw [hInv]
    exact pl.minus.originalChart.left_inv hq.1
  refine ⟨z,hq.2.2,?_⟩
  rw [pl.neckPoint_inner_of_le z hInner,hOriginal]

/-- The image of the ACTUAL two-original-curve chart slices
is contained in the ORIGINAL neckPoint image for EVERY
set W of actual common chart coordinates. -/
theorem OriginalBalancedCutPlumbing.neckSlice_image_subset
    (W : Set ℂ) (hSub : W ⊆ pl.neckCoordinateSet) :
    ((fun x : pl.Preglued =>
      (Quot.mk pl.seamRelation x : pl.CutGlued)) ''
       pl.neckSliceUnion W) ⊆
    pl.neckPoint '' {z : pl.NeckCoordinate | z.val ∈ W} := by
  rintro y ⟨x,hx,rfl⟩
  cases x with
  | inl p =>
    obtain ⟨z,hW,hValue⟩ :=
      pl.positiveNeckSlice_mem_image W hSub p hx
    exact ⟨z,hW,hValue⟩
  | inr q =>
    obtain ⟨z,hW,hValue⟩ :=
      pl.negativeNeckSlice_mem_image W hSub q hx
    exact ⟨z,hW,hValue⟩

/-- Conversely every point of the ORIGINAL geometric neck map
comes from one of the two ACTUAL original cut-surface chart slices,
not an arbitrary additional quotient chart point. -/
theorem OriginalBalancedCutPlumbing.neckPoint_image_subset
    (W : Set ℂ) (hSub : W ⊆ pl.neckCoordinateSet) :
    (pl.neckPoint '' {z : pl.NeckCoordinate | z.val ∈ W}) ⊆
      ((fun x : pl.Preglued =>
        (Quot.mk pl.seamRelation x : pl.CutGlued)) ''
          pl.neckSliceUnion W) := by
  rintro y ⟨z,hW,rfl⟩
  by_cases hOuter : Real.exp a ≤ ‖z.val‖
  · let p : pl.plus.CutPoint :=
      pl.plusCutOfOuter z hOuter
    have hpSource :
        p.val ∈ pl.plus.originalChart.source :=
      pl.plus.originalChart.map_target z.property.2.1
    have hpCoord :
        pl.plus.originalChart p.val = z.val :=
      pl.plusCutOfOuter_chart z hOuter
    refine ⟨Sum.inl p, ?_, ?_⟩
    · refine ⟨hpSource, ?_⟩
      rw [hpCoord]
      exact hW
    · exact (pl.neckPoint_outer z hOuter).symm
  · have hInner : ‖z.val‖ < Real.exp a :=
      lt_of_not_ge hOuter
    let q : pl.minus.CutPoint :=
      pl.minusCutOfInner z hInner.le
    have hqSource :
        q.val ∈ pl.minus.originalChart.source :=
      pl.minus.originalChart.map_target z.property.2.2
    have hqCoord :
        pl.minus.originalChart q.val = pl.t/z.val :=
      pl.minusCutOfInner_chart z hInner.le
    have hw : pl.t/z.val ≠ 0 :=
      div_ne_zero pl.ht z.property.1
    have hRecip : pl.t/(pl.t/z.val) = z.val :=
      plumbingExchange_involutive pl.t z.val pl.ht z.property.1
    refine ⟨Sum.inr q, ?_, ?_⟩
    · refine ⟨hqSource, ?_, ?_⟩
      · rw [hqCoord]
        exact hw
      · rw [hqCoord, hRecip]
        exact hW
    · exact (pl.neckPoint_inner z hInner).symm

/-- KEY EXACT SOURCE IDENTITY: the image of ANY original
common-coordinate subset W under the piecewise original
neckPoint is literally the quotient of the saturated two
original compact-curve marked chart slices.

In particular, the output of the older quotient-open theorem
is the image of the ACTUAL neckPoint, not merely a related
pre-existing open neighborhood. -/
theorem OriginalBalancedCutPlumbing.neckPoint_image_eq_quotient_slices
    (W : Set ℂ) (hSub : W ⊆ pl.neckCoordinateSet) :
    (pl.neckPoint '' {z : pl.NeckCoordinate | z.val ∈ W}) =
      ((fun x : pl.Preglued =>
        (Quot.mk pl.seamRelation x : pl.CutGlued)) ''
          pl.neckSliceUnion W) :=
  Set.Subset.antisymm
    (pl.neckPoint_image_subset W hSub)
    (pl.neckSlice_image_subset W hSub)

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
