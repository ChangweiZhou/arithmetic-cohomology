module

public import RequestProject.Archimedean.WentworthPlumbingOriginalJointMixedAnalyticFormulas
public import RequestProject.Archimedean.WentworthPlumbingOriginalJointFixedCoreCharts
public import RequestProject.Archimedean.WentworthPlumbingOriginalJointMixedCoreNeckCoordinates

set_option autoImplicit false

/-!
# WHOLE-SOURCE analyticity of the TRUE positive-original-core / joint-neck transition

The sewn parameter-dependent total point carrier now has
two actual independent open charts:
  E : TotalPoints ⇀ ℂ², an old positive chosen compact curve
      chart lifted jointly with the REAL original t;
  N : TotalPoints ⇀ ℂ², the ACTUAL physical joint reciprocal
      neck chart.

A scalar formula does NOT establish analytic compatibility
unless one proves its domain and equality with E.symm.trans N
at EVERY point of that actual transition source.

This source fills that exact mathematical gap on the
POSITIVE original compact curve:

For every u in (E.symm.trans N).source:
  * the constructed E chart source is an image of the
    TRUE original positive fixed exterior product, so
    there exists a genuine old original point (t,p);
  * the true chosen chart value of that same p recovers u;
  * N's actual source is the old `jointNeckPoint` range,
    so there exists a genuine original reciprocal neck
    coordinate (s,z) of the SAME total sewn point;
  * singleton original exterior sewing classes force the
    correct OUTER side and the exact old marked-coordinate
    identity t=s, z=originalMarkedPlus(p).

Consequently E.symm.trans N is literally the complex
two-variable function
  (t,u) ↦ (t, originalMarkedPlus(oldChosen_p^{-1}(u)))
on its ENTIRE real original source, not just selected
physical annular witnesses. Its source is contained in
the original chosen-to-marked chart transition domain.
The latter function has already been proved JOINTLY
analytic on that domain from the existing original
complex-fibre analytic atlas and product calculus.

`AnalyticOnNhd.congr` therefore proves the actual
positive-core-to-neck TOTAL chart transition holomorphic.

This resolves ONE of four mixed relative chart directions.
The negative core requires the true t/w reciprocal and
both inverse orientations still need exact source proofs.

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

local instance plusTotalMixedPlusTopology :
    TopologicalSpace (ComplexRationalPoint P.plus.C σ) :=
  complexRationalPointTopology P.plus.C σ
local instance plusTotalMixedMinusTopology :
    TopologicalSpace (ComplexRationalPoint P.minus.C σ) :=
  complexRationalPointTopology P.minus.C σ
local instance plusTotalMixedSewnTopology :
    TopologicalSpace P.TotalPoints := P.totalSewnTopology

/-- Any genuine ACTUAL positive original chosen-core to
joint-neck transition source point has an ORIGINAL
projective complex-fibre point and an ORIGINAL joint-neck
coordinate representing the SAME sewn total point.

The old chosen coordinate is precisely w.2, the real
complex deformation parameter is w.1, and the neck
coordinate is the actual unchanged marked plus chart.
No abstract model collar source inclusion is used. -/
theorem OriginalFixedTwoCurvePlumbing.plusRelativeNeck_overlap_witness
    (anchor : P.FixedPlusCore)
    (base : P.JointNeckCoordinate)
    (w : ℂ × ℂ)
    (hw : w ∈
      ((P.fixedPlusRelativeChartAt anchor).symm.trans
        (P.jointNeckOpenChartAt base)).source) :
    ∃ (x : P.FixedPlusCore) (tz : P.JointNeckCoordinate),
      x.2.val ∈
        (complexFibreGlobalChartAt P.plus.C σ
          P.plus.hSmooth anchor.2.val).source ∧
      x.2.val ∈ P.plus.originalChart.source ∧
      w = (x.1.val,
        complexFibreGlobalChartAt P.plus.C σ
          P.plus.hSmooth anchor.2.val x.2.val) ∧
      (P.fixedPlusRelativeChartAt anchor).symm w =
        P.jointNeckPoint tz ∧
      tz.val = (x.1.val,P.plus.originalChart x.2.val) := by
  let E := P.fixedPlusRelativeChartAt anchor
  let N := P.jointNeckOpenChartAt base
  let old := complexFibreGlobalChartAt
    P.plus.C σ P.plus.hSmooth anchor.2.val
  have hTarget : w ∈ E.target := hw.1
  have hOnNeck : E.symm w ∈ N.source := hw.2
  let d : TopologicalSpace.Opens ℂ :=
    ⟨{t : ℂ | P.admissible t},P.admissible_isOpen⟩
  have hd : Nonempty d := ⟨anchor.1⟩
  let eT : OpenPartialHomeomorph P.Parameter ℂ :=
    d.openPartialHomeomorphSubtypeCoe hd
  let s : TopologicalSpace.Opens
      (ComplexRationalPoint P.plus.C σ) :=
    ⟨P.plus.originalExteriorOpen,
      P.plus.originalExteriorOpen_isOpen⟩
  have hs : Nonempty s := ⟨anchor.2⟩
  let eCore : OpenPartialHomeomorph
      {p : ComplexRationalPoint P.plus.C σ //
        p ∈ P.plus.originalExteriorOpen}
      (ComplexRationalPoint P.plus.C σ) :=
    s.openPartialHomeomorphSubtypeCoe hs
  have hESource : E.symm w ∈ E.source := E.map_target hTarget
  change E.symm w ∈
    ((eT.prod (eCore.trans old)).lift_openEmbedding
      P.fixedPlusCoreIntoTotal_isOpenEmbedding).source at hESource
  rw [OpenPartialHomeomorph.lift_openEmbedding_source] at hESource
  obtain ⟨x,hxSource,hxSewn⟩ := hESource
  have hCoreSource : x.2 ∈ (eCore.trans old).source :=
    hxSource.2
  have hOld : x.2.val ∈ old.source := by
    rw [OpenPartialHomeomorph.trans_source] at hCoreSource
    simpa [eCore,
      TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_coe]
      using hCoreSource.2
  have hOldValue : w = (x.1.val,old x.2.val) := by
    have hEval := P.fixedPlusRelativeChartAt_value anchor x hOld
    have hRight : E (P.fixedPlusCoreIntoTotal x) = w := by
      rw [hxSewn]
      exact E.right_inv hTarget
    exact hRight.symm.trans hEval
  rw [P.jointNeckOpenChartAt_source base] at hOnNeck
  obtain ⟨tz,hNeckSewn⟩ := hOnNeck
  have hSame : P.fixedPlusCoreIntoTotal x =
      P.jointNeckPoint tz :=
    hxSewn.trans hNeckSewn.symm
  obtain ⟨hSameT,hSameZ⟩ :=
    P.fixedPlus_overlap_coordinates x tz hSame
  have hOuter : balancedRadius tz.val.1 ≤ ‖tz.val.2‖ :=
    P.fixedPlus_overlap_outer x tz hSame
  have hRaw :
      P.fixedPlusCoreRaw x =
        P.jointPlusRawOfOuter tz hOuter :=
    P.fixedPlusCoreRaw_unique x _
      (hSame.trans (P.jointNeckPoint_outer tz hOuter))
  have hSide := congrArg
    (fun v : P.FixedAmbient => v.2)
    (congrArg P.totalRawFixedCoordinates hRaw)
  have hOldPoint :
      x.2.val = P.plus.originalChart.symm tz.val.2 :=
    Sum.inl.inj hSide
  have hMarked : x.2.val ∈ P.plus.originalChart.source := by
    rw [hOldPoint]
    exact P.plus.originalChart.map_target
      (P.jointNeck_mem_fibre tz).2.1
  refine ⟨x,tz,hOld,hMarked,hOldValue,?_,?_⟩
  · exact hNeckSewn.symm
  · exact Prod.ext hSameT.symm hSameZ.symm

/-- ACTUAL WHOLE-SOURCE POSITIVE RELATIVE MIXED ANALYTICITY.

The REAL partial-homeomorphism transition between the
unchanged original positive-core chosen chart and the
original parameter-dependent reciprocal neck is jointly
COMPLEX ANALYTIC on its ENTIRE true ℂ² source. Its value
is the ORIGINAL marked-from-chosen analytic transition
on the second coordinate, with unchanged complex t.

The source and function equality have been independently
proved by original geometric sewn-point witnesses; the
claim is not an assumption of relative holomorphicity. -/
/-- Exact source inclusion and function agreement of the TRUE original
relative plus chosen-core to sewn joint-neck chart transition
with the independently defined original marked-coordinate
complex analytic two-variable function. This proof relies
on SAME-POINT original quotient witnesses for EVERY point
of the full genuine transition source, and will be reused
to derive the REVERSE transition analyticity, not asserted
as an extra compatibility hypothesis. -/
theorem OriginalFixedTwoCurvePlumbing.plusRelative_to_neck_comparison
    (anchor : P.FixedPlusCore) (base : P.JointNeckCoordinate) :
    let old := complexFibreGlobalChartAt
      P.plus.C σ P.plus.hSmooth anchor.2.val
    let F := old.symm.trans P.plus.originalChart
    let T := (P.fixedPlusRelativeChartAt anchor).symm.trans
      (P.jointNeckOpenChartAt base)
    T.source ⊆ {w : ℂ × ℂ | w.2 ∈ F.source} ∧
      Set.EqOn T (fun w : ℂ × ℂ => (w.1,F w.2)) T.source := by
  let old := complexFibreGlobalChartAt
    P.plus.C σ P.plus.hSmooth anchor.2.val
  let F : OpenPartialHomeomorph ℂ ℂ :=
    old.symm.trans P.plus.originalChart
  let E := P.fixedPlusRelativeChartAt anchor
  let N := P.jointNeckOpenChartAt base
  let T : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ) :=
    E.symm.trans N
  let S : Set (ℂ × ℂ) := {w | w.2 ∈ F.source}
  have hSub : T.source ⊆ S := by
    intro w hw
    obtain ⟨x,tz,hOld,hMarked,hwVal,hNeck,hZ⟩ :=
      P.plusRelativeNeck_overlap_witness anchor base w hw
    have hwTarget : w.2 ∈ old.target := by
      rw [hwVal]
      exact old.map_source hOld
    have hInv : old.symm w.2 = x.2.val := by
      rw [hwVal]
      exact old.left_inv hOld
    exact ⟨hwTarget,by rw [hInv]; exact hMarked⟩
  have hEq : Set.EqOn T
      (fun w : ℂ × ℂ => (w.1,F w.2)) T.source := by
    intro w hw
    obtain ⟨x,tz,hOld,hMarked,hwVal,hNeck,hZ⟩ :=
      P.plusRelativeNeck_overlap_witness anchor base w hw
    have hVal : N (E.symm w) = tz.val := by
      rw [hNeck]
      exact P.jointNeckOpenChartAt_apply base tz
    have hInv : old.symm w.2 = x.2.val := by
      rw [hwVal]
      exact old.left_inv hOld
    have hFval : F w.2 = P.plus.originalChart x.2.val := by
      change P.plus.originalChart (old.symm w.2) = _
      rw [hInv]
    change N (E.symm w) = (w.1,F w.2)
    rw [hVal,hZ,hwVal,hFval]
  exact ⟨hSub,hEq⟩

theorem OriginalFixedTwoCurvePlumbing.plusRelative_to_neck_analytic
    (anchor : P.FixedPlusCore) (base : P.JointNeckCoordinate) :
    let T := (P.fixedPlusRelativeChartAt anchor).symm.trans
      (P.jointNeckOpenChartAt base)
    AnalyticOnNhd ℂ T T.source := by
  let old := complexFibreGlobalChartAt
    P.plus.C σ P.plus.hSmooth anchor.2.val
  let F : OpenPartialHomeomorph ℂ ℂ :=
    old.symm.trans P.plus.originalChart
  let E := P.fixedPlusRelativeChartAt anchor
  let N := P.jointNeckOpenChartAt base
  let T : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ) :=
    E.symm.trans N
  let S : Set (ℂ × ℂ) := {w | w.2 ∈ F.source}
  obtain ⟨hSub,hEq⟩ :=
    P.plusRelative_to_neck_comparison anchor base
  have hOriginal :
      AnalyticOnNhd ℂ (fun w : ℂ × ℂ => (w.1,F w.2)) S :=
    P.plusChosen_jointNeckFormula_analytic anchor.2.val
  exact AnalyticOnNhd.congr T.open_source
    (hOriginal.mono hSub) hEq

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
