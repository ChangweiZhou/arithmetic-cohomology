module

public import RequestProject.Archimedean.WentworthPlumbingOriginalMixedChartPointwise
public import RequestProject.Archimedean.WentworthPlumbingOriginalNeckOpenChart
public import RequestProject.Archimedean.WentworthPlumbingOriginalExteriorOpenEmbeddings
public import Mathlib.Analysis.Analytic.Basic

set_option autoImplicit false

/-!
# The FULL positive original-core / physical sewn-neck holomorphic overlap

For ANY original positive compact-curve chosen chart p the
actual sewn quotient carries two independently constructed
OpenPartialHomeomorphs:
  E_p : CutGlued ⇀ ℂ (lifted original chosen curve chart)
  N_t : CutGlued ⇀ ℂ (true reciprocal plumbing neck).

The previous source established their exact geometric
pointwise transition formula for original overlap witnesses,
but it did not show that EVERY point in the genuine partial
homeomorphism transition source arises from such a witness.
That distinction is essential to prove AnalyticOnNhd on the
ENTIRE transition, rather than a claimed scalar model formula.

Here we recover from any z∈(E_p.symm.trans N_t).source:
  - its ACTUAL original positive exterior curve point u,
    by the genuine lifted-chart source as an image of an
    original open exterior;
  - the original chosen source membership of u and
    original chosen coordinate u_p=z;
  - an ACTUAL geometric neck coordinate w, from the true
    neck chart source = range(neckPoint);
  - the OUTER side condition |w|>=sqrt(|t|), forced by the
    fact that u is in the positive OPEN exterior, which
    cannot be represented by an original negative cut point;
  - equality of u's actual original cut point with the
    original plus inverse chart at w by noncollapse.

Consequently the original mixed sewn transition equals
the RESTRICTED original chosen-to-marked analytic transition
on every point of its TRUE open source, and so is analytic
there. There are NO extra seam/gluing/regularity hypotheses.

This is one of the four nontrivial chart transition cases
required for global complex IsManifold compatibility.
The negative mixed overlap uses the actual t/z factor and
is handled separately.

SOURCE ONLY; no Lean/lake compilation, CI or axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K]
  (σ : K →+* ℂ) {a : ℝ}
  (pl : OriginalBalancedCutPlumbing σ a)

local instance plusMixedAnalyticCurveTopology :
    TopologicalSpace (ComplexRationalPoint pl.plus.C σ) :=
  complexRationalPointTopology pl.plus.C σ
local instance minusMixedAnalyticCurveTopology :
    TopologicalSpace (ComplexRationalPoint pl.minus.C σ) :=
  complexRationalPointTopology pl.minus.C σ
local instance plusMixedAnalyticSewnTopology :
    TopologicalSpace pl.CutGlued := pl.gluedTopology

/-- Source-exhaustiveness theorem: EVERY point of the
ACTUAL positive lifted-original-core to actual sewn-neck
transition admits an original curve point and an actual
OUTER complex neck coordinate determining that SAME point.
No free boundary compatibility input is postulated. -/
theorem OriginalBalancedCutPlumbing.plusCoreNeck_overlap_witness
    (p : {x : ComplexRationalPoint pl.plus.C σ //
      x ∈ pl.plus.originalExteriorOpen})
    (z : ℂ)
    (hz : z ∈ ((pl.plusOriginalCoreChartAt p).symm.trans
      pl.originalNeckOpenChart).source) :
    ∃ (u : {x : ComplexRationalPoint pl.plus.C σ //
        x ∈ pl.plus.originalExteriorOpen})
      (w : pl.NeckCoordinate)
      (huOld : u.val ∈ (complexFibreGlobalChartAt
        pl.plus.C σ pl.plus.hSmooth p.val).source)
      (hwOuter : Real.exp a ≤ ‖w.val‖),
      complexFibreGlobalChartAt
        pl.plus.C σ pl.plus.hSmooth p.val u.val = z ∧
      pl.plus.openExteriorToCut u =
        pl.plusCutOfOuter w hwOuter := by
  let E := pl.plusOriginalCoreChartAt p
  let N := pl.originalNeckOpenChart
  let old := complexFibreGlobalChartAt
    pl.plus.C σ pl.plus.hSmooth p.val
  have hzE : z ∈ E.target := hz.1
  have hNeck : E.symm z ∈ N.source := hz.2
  let s : TopologicalSpace.Opens
      (ComplexRationalPoint pl.plus.C σ) :=
    ⟨pl.plus.originalExteriorOpen,
      pl.plus.originalExteriorOpen_isOpen⟩
  let hs : Nonempty s := ⟨p⟩
  let e : OpenPartialHomeomorph s
      (ComplexRationalPoint pl.plus.C σ) :=
    s.openPartialHomeomorphSubtypeCoe hs
  have hEsource : E.symm z ∈ E.source := E.map_target hzE
  have hLift :
      E = (e.trans old).lift_openEmbedding
        pl.plusExterior_isOpenEmbedding := rfl
  rw [hLift, OpenPartialHomeomorph.lift_openEmbedding_source] at hEsource
  obtain ⟨u,huRestr,huImage⟩ := hEsource
  have huOld : u.val ∈ old.source := by
    have h := huRestr
    rw [OpenPartialHomeomorph.trans_source] at h
    simpa only
      [e, TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_coe]
      using h.2
  have hzOld : old u.val = z := by
    have hRight := E.right_inv hzE
    rw [← huImage,
        pl.plusOriginalCoreChart_eval p u huOld] at hRight
    exact hRight
  rw [pl.originalNeckOpenChart_source_eq_range] at hNeck
  obtain ⟨w,hwImage⟩ := hNeck
  have hSewn : pl.plusExteriorToSewn u =
      pl.neckPoint w :=
    huImage.trans hwImage.symm
  have hwOuter : Real.exp a ≤ ‖w.val‖ := by
    by_contra h
    have hwInner : ‖w.val‖ < Real.exp a :=
      lt_of_not_ge h
    have hBad : pl.plusExteriorToSewn u ∈
        Set.range pl.inclMinus := by
      refine ⟨pl.minusCutOfInner w hwInner.le,?_⟩
      exact (hSewn.trans (pl.neckPoint_inner w hwInner)).symm
    exact (pl.plusExterior_image_mem_plusCore u) hBad
  have huPoint :
      pl.plus.openExteriorToCut u =
        pl.plusCutOfOuter w hwOuter := by
    apply pl.inclPlus_injective
    exact hSewn.trans (pl.neckPoint_outer w hwOuter)
  exact ⟨u,w,huOld,hwOuter,hzOld,huPoint⟩

/-- The EXACT sewn positive original-core / genuine neck comparison
on the WHOLE original transition source, retaining BOTH source
containment in the original marked-coordinate transition and
literal equality of the functions. This is used independently
for the reverse-direction holomorphic transition. -/
theorem OriginalBalancedCutPlumbing.plusCore_to_neck_originalComparison
    (p : {x : ComplexRationalPoint pl.plus.C σ //
      x ∈ pl.plus.originalExteriorOpen}) :
    let old := complexFibreGlobalChartAt
      pl.plus.C σ pl.plus.hSmooth p.val
    let R := old.symm.trans pl.plus.originalChart
    let T := (pl.plusOriginalCoreChartAt p).symm.trans
      pl.originalNeckOpenChart
    T.source ⊆ R.source ∧ Set.EqOn T R T.source := by
  let old := complexFibreGlobalChartAt
    pl.plus.C σ pl.plus.hSmooth p.val
  let R : OpenPartialHomeomorph ℂ ℂ :=
    old.symm.trans pl.plus.originalChart
  let T : OpenPartialHomeomorph ℂ ℂ :=
    (pl.plusOriginalCoreChartAt p).symm.trans
      pl.originalNeckOpenChart
  have hSource : T.source ⊆ R.source := by
    intro z hz
    obtain ⟨u,w,huOld,hwOuter,hzOld,hSame⟩ :=
      pl.plusCoreNeck_overlap_witness p z hz
    have hOldTarget : z ∈ old.target := by
      rw [← hzOld]
      exact old.map_source huOld
    have hMarked : u.val ∈
        pl.plus.originalChart.source := by
      have hVal : u.val =
          (pl.plusCutOfOuter w hwOuter).val :=
        congrArg Subtype.val hSame
      rw [hVal]
      exact pl.plus.originalChart.map_target w.property.2.1
    have hInv : old.symm z = u.val := by
      rw [← hzOld]
      exact old.left_inv huOld
    exact ⟨hOldTarget,hInv ▸ hMarked⟩
  have hEq : Set.EqOn T R T.source := by
    intro z hz
    obtain ⟨u,w,huOld,hwOuter,hzOld,hSame⟩ :=
      pl.plusCoreNeck_overlap_witness p z hz
    have hVal :=
      pl.plusChosen_to_neck_overlap_value
        p u huOld w hwOuter hSame
    change T (old u.val) = R (old u.val) at hVal
    rw [hzOld] at hVal
    exact hVal
  exact ⟨hSource,hEq⟩

/-- The actual sewn positive-core-to-neck transition is
holomorphic on its FULL real source. It is not enough to
show the original chosen-to-marked transition is analytic
somewhere: the preceding overlap-witness theorem supplies
the domain containment and SAME-GEOMETRY function equality
required by AnalyticOnNhd.congr. -/
theorem OriginalBalancedCutPlumbing.plusCore_to_neck_analyticOnNhd
    (p : {x : ComplexRationalPoint pl.plus.C σ //
      x ∈ pl.plus.originalExteriorOpen}) :
    let T := (pl.plusOriginalCoreChartAt p).symm.trans
      pl.originalNeckOpenChart
    AnalyticOnNhd ℂ T T.source := by
  let old := complexFibreGlobalChartAt
    pl.plus.C σ pl.plus.hSmooth p.val
  let R : OpenPartialHomeomorph ℂ ℂ :=
    old.symm.trans pl.plus.originalChart
  let T : OpenPartialHomeomorph ℂ ℂ :=
    (pl.plusOriginalCoreChartAt p).symm.trans
      pl.originalNeckOpenChart
  obtain ⟨hSource,hEq⟩ :=
    pl.plusCore_to_neck_originalComparison p
  have hOriginal : AnalyticOnNhd ℂ R R.source :=
    pl.plus.originalChosen_to_marked_analyticOnNhd p.val
  exact AnalyticOnNhd.congr T.open_source
    (hOriginal.mono hSource) hEq

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
