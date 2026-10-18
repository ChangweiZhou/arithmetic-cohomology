module

public import RequestProject.Archimedean.WentworthPlumbingOriginalPlusCoreNeckAnalytic
public import RequestProject.Archimedean.WentworthPlumbingOriginalMixedChartPointwise
public import RequestProject.Archimedean.WentworthPlumbingOriginalCoreNeckAnalyticComposition
public import Mathlib.Analysis.Analytic.Constructions

set_option autoImplicit false

/-!
# FULL negative original-core / actual sewn-neck holomorphic transition

The positive original-core-to-neck transition has now been
source-level identified on the ENTIRE sewn transition source
with the original chosen-to-marked analytic transition.

The NEGATIVE cap cannot use the same identity map: its
actual original holomorphic sewing chart transition is
  z_neck = t / w_minus,
where w_minus is the unchanged marked compact-curve coordinate.
Replacing this with complex conjugation or an abstract Fourier
frequency reversal would give the WRONG complex structure.

This module proves the genuine negative overlap theorem on
its complete real source. An arbitrary point z in the true
partial-homeomorphism source
  (sewnMinusCoreChart_p).symm.trans(sewnNeckChart)
gives:
  * an actual ORIGINAL negative exterior curve point u;
  * its unchanged chosen coordinate z;
  * an actual NECK point w of the same global quotient;
  * |w|<sqrt(|t|), since the negative open exterior cannot
    equal a positive cut image;
  * equality of u's actual negative cut point with the
    original reciprocal inverse chart at t/w.

On this complete source the sewn negative transition is
exactly the analytic complex function
  z ↦ t / (originalMarked ∘ originalChosen_p^{-1})(z).
Its denominator is nonzero as a CONSEQUENCE of the actual
original noncentral plumbing coordinate, not a formal
invertibility assumption.

The original chosen-to-marked analyticity plus analyticity
of inversion proves AnalyticOnNhd on the WHOLE sewn
transition source, by actual source containment and EqOn.
No separately supplied holomorphic sewing atlas is assumed.

This is the remaining mixed original-core-to-neck
forward-direction analytic producer. Reverse directions
come next from the same two partial homeomorphisms.

SOURCE ONLY, no Lean/lake compilation, CI or axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K]
  (σ : K →+* ℂ) {a : ℝ}
  (pl : OriginalBalancedCutPlumbing σ a)

local instance negativeMixedOriginalPlusTopology :
    TopologicalSpace (ComplexRationalPoint pl.plus.C σ) :=
  complexRationalPointTopology pl.plus.C σ
local instance negativeMixedOriginalMinusTopology :
    TopologicalSpace (ComplexRationalPoint pl.minus.C σ) :=
  complexRationalPointTopology pl.minus.C σ
local instance negativeMixedOriginalSewnTopology :
    TopologicalSpace pl.CutGlued := pl.gluedTopology

/-- SOURCE EXHAUSTIVENESS for the negative original chosen-core
to physical sewn-neck overlap: every actual transition source
point comes from ONE and the SAME original negative exterior
curve point u and its uniquely paired INNER original geometric
neck coordinate w.

The inner-side STRICT inequality is forced by the proved open
negative exterior disjointness from the whole positive cut
image, so even the physical seam cannot be an extra point
of the original open exterior overlap. -/
theorem OriginalBalancedCutPlumbing.minusCoreNeck_overlap_witness
    (p : {x : ComplexRationalPoint pl.minus.C σ //
      x ∈ pl.minus.originalExteriorOpen})
    (z : ℂ)
    (hz : z ∈ ((pl.minusOriginalCoreChartAt p).symm.trans
      pl.originalNeckOpenChart).source) :
    ∃ (u : {x : ComplexRationalPoint pl.minus.C σ //
        x ∈ pl.minus.originalExteriorOpen})
      (w : pl.NeckCoordinate)
      (huOld : u.val ∈ (complexFibreGlobalChartAt
        pl.minus.C σ pl.minus.hSmooth p.val).source)
      (hwInner : ‖w.val‖ < Real.exp a),
      complexFibreGlobalChartAt
        pl.minus.C σ pl.minus.hSmooth p.val u.val = z ∧
      pl.minus.openExteriorToCut u =
        pl.minusCutOfInner w hwInner.le := by
  let E := pl.minusOriginalCoreChartAt p
  let N := pl.originalNeckOpenChart
  let old := complexFibreGlobalChartAt
    pl.minus.C σ pl.minus.hSmooth p.val
  have hzE : z ∈ E.target := hz.1
  have hNeck : E.symm z ∈ N.source := hz.2
  let s : TopologicalSpace.Opens
      (ComplexRationalPoint pl.minus.C σ) :=
    ⟨pl.minus.originalExteriorOpen,
      pl.minus.originalExteriorOpen_isOpen⟩
  let hs : Nonempty s := ⟨p⟩
  let e : OpenPartialHomeomorph s
      (ComplexRationalPoint pl.minus.C σ) :=
    s.openPartialHomeomorphSubtypeCoe hs
  have hEsource : E.symm z ∈ E.source := E.map_target hzE
  have hLift :
      E = (e.trans old).lift_openEmbedding
        pl.minusExterior_isOpenEmbedding := rfl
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
        pl.minusOriginalCoreChart_eval p u huOld] at hRight
    exact hRight
  rw [pl.originalNeckOpenChart_source_eq_range] at hNeck
  obtain ⟨w,hwImage⟩ := hNeck
  have hSewn : pl.minusExteriorToSewn u =
      pl.neckPoint w :=
    huImage.trans hwImage.symm
  have hwInner : ‖w.val‖ < Real.exp a := by
    by_contra h
    have hwOuter : Real.exp a ≤ ‖w.val‖ :=
      le_of_not_gt h
    have hBad : pl.minusExteriorToSewn u ∈
        Set.range pl.inclPlus := by
      refine ⟨pl.plusCutOfOuter w hwOuter,?_⟩
      exact (hSewn.trans (pl.neckPoint_outer w hwOuter)).symm
    exact (by
      change pl.minusExteriorToSewn u ∈ pl.minusCore
      exact pl.minusExterior_range_eq_minusCore ▸
        Set.mem_range_self u) hBad
  have huPoint :
      pl.minus.openExteriorToCut u =
        pl.minusCutOfInner w hwInner.le := by
    apply pl.inclMinus_injective
    exact hSewn.trans (pl.neckPoint_inner w hwInner)
  exact ⟨u,w,huOld,hwInner,hzOld,huPoint⟩

/-- The actual sewn negative-core-to-neck transition is
holomorphic on its entire real OpenPartialHomeomorph source.
The TRUE source is contained in the original chosen-to-marked
analytic source with NONZERO marked denominator.

The equality there is the SAME complex scalar function t/w,
proved through the original negative exterior witness, not
a separately invented analytic sewing map. -/
theorem OriginalBalancedCutPlumbing.minusCore_to_neck_analyticOnNhd
    (p : {x : ComplexRationalPoint pl.minus.C σ //
      x ∈ pl.minus.originalExteriorOpen}) :
    let T := (pl.minusOriginalCoreChartAt p).symm.trans
      pl.originalNeckOpenChart
    AnalyticOnNhd ℂ T T.source := by
  let old := complexFibreGlobalChartAt
    pl.minus.C σ pl.minus.hSmooth p.val
  let F : OpenPartialHomeomorph ℂ ℂ :=
    old.symm.trans pl.minus.originalChart
  let T : OpenPartialHomeomorph ℂ ℂ :=
    (pl.minusOriginalCoreChartAt p).symm.trans
      pl.originalNeckOpenChart
  let S : Set ℂ :=
    {z | z ∈ F.source ∧ F z ≠ 0}
  have hSource : T.source ⊆ S := by
    intro z hz
    obtain ⟨u,w,huOld,hwInner,hzOld,hSame⟩ :=
      pl.minusCoreNeck_overlap_witness p z hz
    have hOldTarget : z ∈ old.target := by
      rw [← hzOld]
      exact old.map_source huOld
    have hMarked : u.val ∈
        pl.minus.originalChart.source := by
      have h := pl.minus.originalChart.map_target w.property.2.2
      have hVal : u.val =
          (pl.minusCutOfInner w hwInner.le).val :=
        congrArg Subtype.val hSame
      rw [hVal]
      exact h
    have hInv : old.symm z = u.val := by
      rw [← hzOld]
      exact old.left_inv huOld
    have hNonzero :
        pl.minus.originalChart u.val ≠ 0 := by
      have hVal : u.val =
          (pl.minusCutOfInner w hwInner.le).val :=
        congrArg Subtype.val hSame
      rw [hVal, pl.minusCutOfInner_chart]
      exact div_ne_zero pl.ht w.property.1
    exact ⟨⟨hOldTarget,hInv ▸ hMarked⟩,
      by change pl.minus.originalChart (old.symm z) ≠ 0
         rw [hInv]; exact hNonzero⟩
  have hEq : Set.EqOn T (fun z : ℂ => pl.t/F z) T.source := by
    intro z hz
    obtain ⟨u,w,huOld,hwInner,hzOld,hSame⟩ :=
      pl.minusCoreNeck_overlap_witness p z hz
    have hVal :=
      pl.minusChosen_to_neck_overlap_value
        p u huOld w hwInner.le hSame
    change T (old u.val) = pl.t/F (old u.val) at hVal
    rw [hzOld] at hVal
    exact hVal
  have hOriginal :
      AnalyticOnNhd ℂ (fun z : ℂ => pl.t/F z) S :=
    pl.minus.originalChosen_to_sewnMinusNeck_analytic pl.t p.val
  exact AnalyticOnNhd.congr T.open_source
    (hOriginal.mono hSource) hEq

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
