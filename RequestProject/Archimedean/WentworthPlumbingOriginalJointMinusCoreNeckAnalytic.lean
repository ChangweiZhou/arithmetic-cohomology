module

public import RequestProject.Archimedean.WentworthPlumbingOriginalJointPlusCoreNeckAnalytic
public import RequestProject.Archimedean.WentworthPlumbingOriginalJointMixedAnalyticFormulas
public import RequestProject.Archimedean.WentworthPlumbingOriginalJointMixedCoreNeckCoordinates

set_option autoImplicit false

/-!
# WHOLE-SOURCE analyticity of the REAL negative original-core / JOINT neck

The positive chosen-core to genuine original joint-neck
chart has now been identified on its entire actual real
transition source with the already proved holomorphic
two-variable original-plus marked chart formula.

The NEGATIVE original compact projective curve is
mathematically distinct: the true plumbing transition
is NOT the identity or complex conjugation. Its
unchanged original marked complex coordinate w_minus
maps into the positive neck coordinate by the genuine
holomorphic reciprocal z=t/w_minus.

This source proves that for EVERY point of the ACTUAL
transition
  T := (sewnMinusRelativeChosenChart_p).symm.trans
          (sewnJointNeckChart_anchor)
on its entire true two-complex-dimensional source:

1. Its old chosen-core inverse image is one and the SAME
   fixed original negative exterior point (t,q).
2. The actual sewn neck source provides a genuine
   original joint coordinate (s,z) representing that
   SAME quotient point.
3. Singleton original fixed-core equivalence classes
   FORCE the STRICT inner physical radius condition
   ||z||<sqrt(||t||), so the point cannot be on a
   positive chart or an ambiguously shared seam.
4. The ACTUAL original negative marked coordinate
   obeys z=t/w_minus and t=s. In particular w_minus!=0
   because the true original noncentral t and z are nonzero.
5. The original mixed sewn transition T equals
   (t,u) ↦ (t,t/F(u)), where F is the unchanged
   original negative chosen-to-marked analytic
   partial-homeomorphism transition, on EVERY
   point of T.source, with T.source contained in
   its real nonzero-domain.

The old source already proves this exact TWO-variable
scalar function jointly analytic by `AnalyticAt.div`.
The final `AnalyticOnNhd.congr` derives analyticity
of the TRUE sewn negative-core-to-neck transition.

Neither the physical sewing quotient nor the original
complex curves are replaced by an abstract model.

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

local instance minusTotalMixedPlusTopology :
    TopologicalSpace (ComplexRationalPoint P.plus.C σ) :=
  complexRationalPointTopology P.plus.C σ
local instance minusTotalMixedMinusTopology :
    TopologicalSpace (ComplexRationalPoint P.minus.C σ) :=
  complexRationalPointTopology P.minus.C σ
local instance minusTotalMixedSewnTopology :
    TopologicalSpace P.TotalPoints := P.totalSewnTopology

/-- Every real negative chosen-core/joint-neck transition
point comes from an ACTUAL original negative compact curve
fixed exterior and the SAME genuinely sewn joint neck point.
Its chosen and marked coordinates are literally original,
and the negative-to-neck change is the exact complex t/w. -/
theorem OriginalFixedTwoCurvePlumbing.minusRelativeNeck_overlap_witness
    (anchor : P.FixedMinusCore)
    (base : P.JointNeckCoordinate)
    (w : ℂ × ℂ)
    (hw : w ∈
      ((P.fixedMinusRelativeChartAt anchor).symm.trans
        (P.jointNeckOpenChartAt base)).source) :
    ∃ (x : P.FixedMinusCore) (tz : P.JointNeckCoordinate),
      x.2.val ∈
        (complexFibreGlobalChartAt P.minus.C σ
          P.minus.hSmooth anchor.2.val).source ∧
      x.2.val ∈ P.minus.originalChart.source ∧
      w = (x.1.val,
        complexFibreGlobalChartAt P.minus.C σ
          P.minus.hSmooth anchor.2.val x.2.val) ∧
      (P.fixedMinusRelativeChartAt anchor).symm w =
        P.jointNeckPoint tz ∧
      tz.val =
        (x.1.val,x.1.val/P.minus.originalChart x.2.val) := by
  let E := P.fixedMinusRelativeChartAt anchor
  let N := P.jointNeckOpenChartAt base
  let old := complexFibreGlobalChartAt
    P.minus.C σ P.minus.hSmooth anchor.2.val
  have hTarget : w ∈ E.target := hw.1
  have hOnNeck : E.symm w ∈ N.source := hw.2
  let d : TopologicalSpace.Opens ℂ :=
    ⟨{t : ℂ | P.admissible t},P.admissible_isOpen⟩
  have hd : Nonempty d := ⟨anchor.1⟩
  let eT : OpenPartialHomeomorph P.Parameter ℂ :=
    d.openPartialHomeomorphSubtypeCoe hd
  let s : TopologicalSpace.Opens
      (ComplexRationalPoint P.minus.C σ) :=
    ⟨P.minus.originalExteriorOpen,
      P.minus.originalExteriorOpen_isOpen⟩
  have hs : Nonempty s := ⟨anchor.2⟩
  let eCore : OpenPartialHomeomorph
      {q : ComplexRationalPoint P.minus.C σ //
        q ∈ P.minus.originalExteriorOpen}
      (ComplexRationalPoint P.minus.C σ) :=
    s.openPartialHomeomorphSubtypeCoe hs
  have hESource : E.symm w ∈ E.source := E.map_target hTarget
  change E.symm w ∈
    ((eT.prod (eCore.trans old)).lift_openEmbedding
      P.fixedMinusCoreIntoTotal_isOpenEmbedding).source at hESource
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
    have hEval := P.fixedMinusRelativeChartAt_value anchor x hOld
    have hRight : E (P.fixedMinusCoreIntoTotal x) = w := by
      rw [hxSewn]
      exact E.right_inv hTarget
    exact hRight.symm.trans hEval
  rw [P.jointNeckOpenChartAt_source base] at hOnNeck
  obtain ⟨tz,hNeckSewn⟩ := hOnNeck
  have hSame : P.fixedMinusCoreIntoTotal x =
      P.jointNeckPoint tz :=
    hxSewn.trans hNeckSewn.symm
  obtain ⟨hSameT,hSameZ⟩ :=
    P.fixedMinus_overlap_coordinates x tz hSame
  have hInner : ‖tz.val.2‖ < balancedRadius tz.val.1 :=
    P.fixedMinus_overlap_inner x tz hSame
  have hRaw :
      P.fixedMinusCoreRaw x =
        P.jointMinusRawOfInner tz hInner.le :=
    P.fixedMinusCoreRaw_unique x _
      (hSame.trans (P.jointNeckPoint_inner tz hInner.le))
  have hSide := congrArg
    (fun v : P.FixedAmbient => v.2)
    (congrArg P.totalRawFixedCoordinates hRaw)
  have hOldPoint :
      x.2.val = P.minus.originalChart.symm
        (tz.val.1/tz.val.2) :=
    Sum.inr.inj hSide
  have hMarked : x.2.val ∈ P.minus.originalChart.source := by
    rw [hOldPoint]
    exact P.minus.originalChart.map_target
      (P.jointNeck_mem_fibre tz).2.2
  refine ⟨x,tz,hOld,hMarked,hOldValue,?_,?_⟩
  · exact hNeckSewn.symm
  · apply Prod.ext
    · exact hSameT.symm
    · calc
        tz.val.2 =
            tz.val.1/P.minus.originalChart x.2.val := hSameZ
        _ = x.1.val/P.minus.originalChart x.2.val := by
              rw [hSameT]

/-- The ACTUAL negative fixed original chosen relative
core-to-neck transition is jointly COMPLEX ANALYTIC on
its entire genuine source in ℂ². It is the literal
holomorphic function (t,u)↦(t,t/F(u)), proven by
source-wide real original chart witnesses, not assumed. -/
/-- Exact source inclusion and function agreement of the TRUE original
relative minus chosen-core to sewn joint-neck chart transition
with the independently defined original marked-coordinate
complex analytic two-variable function. This proof relies
on SAME-POINT original quotient witnesses for EVERY point
of the full genuine transition source, and will be reused
to derive the REVERSE transition analyticity, not asserted
as an extra compatibility hypothesis. -/
theorem OriginalFixedTwoCurvePlumbing.minusRelative_to_neck_comparison
    (anchor : P.FixedMinusCore) (base : P.JointNeckCoordinate) :
    let old := complexFibreGlobalChartAt
      P.minus.C σ P.minus.hSmooth anchor.2.val
    let F := old.symm.trans P.minus.originalChart
    let T := (P.fixedMinusRelativeChartAt anchor).symm.trans
      (P.jointNeckOpenChartAt base)
    T.source ⊆ {w : ℂ × ℂ | w.2 ∈ F.source ∧ F w.2 ≠ 0} ∧
      Set.EqOn T (fun w : ℂ × ℂ => (w.1,w.1/F w.2)) T.source := by
  let old := complexFibreGlobalChartAt
    P.minus.C σ P.minus.hSmooth anchor.2.val
  let F : OpenPartialHomeomorph ℂ ℂ :=
    old.symm.trans P.minus.originalChart
  let E := P.fixedMinusRelativeChartAt anchor
  let N := P.jointNeckOpenChartAt base
  let T : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ) :=
    E.symm.trans N
  let S : Set (ℂ × ℂ) :=
    {w | w.2 ∈ F.source ∧ F w.2 ≠ 0}
  have hSub : T.source ⊆ S := by
    intro w hw
    obtain ⟨x,tz,hOld,hMarked,hwVal,hNeck,hZ⟩ :=
      P.minusRelativeNeck_overlap_witness anchor base w hw
    have hwTarget : w.2 ∈ old.target := by
      rw [hwVal]
      exact old.map_source hOld
    have hInv : old.symm w.2 = x.2.val := by
      rw [hwVal]
      exact old.left_inv hOld
    have hMarkedNZ : P.minus.originalChart x.2.val ≠ 0 := by
      intro hZero
      have hSecond := congrArg Prod.snd hZ
      have hzZero : tz.val.2 = 0 := by
        simpa only [hZero, div_zero] using hSecond
      exact (P.jointNeck_z_ne_zero tz) hzZero
    refine ⟨⟨hwTarget,by rw [hInv]; exact hMarked⟩,?_⟩
    change P.minus.originalChart (old.symm w.2) ≠ 0
    rw [hInv]
    exact hMarkedNZ
  have hEq : Set.EqOn T
      (fun w : ℂ × ℂ => (w.1,w.1/F w.2)) T.source := by
    intro w hw
    obtain ⟨x,tz,hOld,hMarked,hwVal,hNeck,hZ⟩ :=
      P.minusRelativeNeck_overlap_witness anchor base w hw
    have hVal : N (E.symm w) = tz.val := by
      rw [hNeck]
      exact P.jointNeckOpenChartAt_apply base tz
    have hInv : old.symm w.2 = x.2.val := by
      rw [hwVal]
      exact old.left_inv hOld
    have hFval : F w.2 = P.minus.originalChart x.2.val := by
      change P.minus.originalChart (old.symm w.2) = _
      rw [hInv]
    change N (E.symm w) = (w.1,w.1/F w.2)
    rw [hVal,hZ,hwVal,hFval]
  exact ⟨hSub,hEq⟩

theorem OriginalFixedTwoCurvePlumbing.minusRelative_to_neck_analytic
    (anchor : P.FixedMinusCore) (base : P.JointNeckCoordinate) :
    let T := (P.fixedMinusRelativeChartAt anchor).symm.trans
      (P.jointNeckOpenChartAt base)
    AnalyticOnNhd ℂ T T.source := by
  let old := complexFibreGlobalChartAt
    P.minus.C σ P.minus.hSmooth anchor.2.val
  let F : OpenPartialHomeomorph ℂ ℂ :=
    old.symm.trans P.minus.originalChart
  let E := P.fixedMinusRelativeChartAt anchor
  let N := P.jointNeckOpenChartAt base
  let T : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ) :=
    E.symm.trans N
  let S : Set (ℂ × ℂ) :=
    {w | w.2 ∈ F.source ∧ F w.2 ≠ 0}
  obtain ⟨hSub,hEq⟩ :=
    P.minusRelative_to_neck_comparison anchor base
  have hOriginal :
      AnalyticOnNhd ℂ
        (fun w : ℂ × ℂ => (w.1,w.1/F w.2)) S :=
    P.minusChosen_jointNeckFormula_analytic anchor.2.val
  exact AnalyticOnNhd.congr T.open_source
    (hOriginal.mono hSub) hEq

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
