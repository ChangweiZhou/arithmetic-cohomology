module

public import RequestProject.Archimedean.WentworthPlumbingOriginalGlobalChartedSpace
public import RequestProject.Archimedean.WentworthPlumbingOriginalNeckCoreTransitions
public import RequestProject.Archimedean.ComplexFibreGlobalTransitions
public import RequestProject.Archimedean.ComplexFibreLineFrameCharts

set_option autoImplicit false

/-!
# Original compact-curve chosen-to-marked holomorphic transitions for sewn atlas

The sewn two-original-curve point quotient now has an ACTUAL
covering ChartedSpace assembled from three kinds of previously
constructed OpenPartialHomeomorphs: the plus original core,
the minus original core, and the physical reciprocal neck.

To prove an `IsManifold` complex curve rather than just
`ChartedSpace`, one must verify all overlap transitions.
The existing arithmetic-cohomology source ALREADY proves
that any two ORIGINAL chosen complex-fibre charts have
analytic transitions on their genuine complete overlap.

This file identifies the next two necessary analytic inputs:
(1) the transition from an arbitrary ORIGINAL chosen core
    chart at p to the actual marked original physical disk
    chart j is analytic, by restriction of the ALREADY proved
    full-original-chart transition from p to j.center;
(2) the physical minus marked chart coordinate w reaches
    the sewn neck coordinate by the TRUE holomorphic t/w
    transition, with derivative -t/w² and no zero w.

The plus marked chart-to-neck transition is exactly the
identity, already proved in OriginalNeckCoreTransitions.
The minus transition is the actual complex reciprocal, not
complex conjugation of boundary scalar values.

The module does not claim that analytic compatibility
automatically transports through all lifted open partial
homeomorphisms; the exact global sewn `IsManifold` proof
is the next separate producer. No abstract analytic
compatibility structure is supplied as a hypothesis.

SOURCE ONLY; no Lean/lake compilation, CI or axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)
variable {a : ℝ} (cap : OriginalCompactExteriorCap σ a)

local instance originalAnalyticTransitionTopology :
    TopologicalSpace (ComplexRationalPoint cap.C σ) :=
  complexRationalPointTopology cap.C σ

/-- The complete ORIGINAL chosen-to-original-marked-chart
transition is analytic on its TRUE open partial-homeomorphism
source. This is derived from the existing original fibre
global analytic transition theorem and the exact definition
of cap.originalChart as its restricted frame-subordinate chart.

No new analytic family or atlas compatibility input is assumed. -/
theorem OriginalCompactExteriorCap.originalChosen_to_marked_analyticOnNhd
    (p : ComplexRationalPoint cap.C σ) :
    let e := (complexFibreGlobalChartAt cap.C σ cap.hSmooth p).symm.trans
      cap.originalChart
    AnalyticOnNhd ℂ e e.source := by
  let fullP := complexFibreGlobalChartAt
    cap.C σ cap.hSmooth p
  let fullJ := complexFibreGlobalChartAt
    cap.C σ cap.hSmooth cap.j.center
  let e := fullP.symm.trans cap.originalChart
  have hSub :
      e.source ⊆ (fullP.symm.trans fullJ).source := by
    intro z hz
    exact ⟨hz.1.1,hz.2.1⟩
  have hOriginal :
      AnalyticOnNhd ℂ
        (fullP.symm.trans fullJ)
        e.source :=
    (complexFibreGlobalChartAt_transition_analyticOnNhd
      cap.C σ cap.hSmooth p cap.j.center).mono hSub
  have hFun :
      (e : ℂ → ℂ) =
        (fullP.symm.trans fullJ : ℂ → ℂ) := by
    funext z
    change cap.originalChart (fullP.symm z) =
      fullJ (fullP.symm z)
    exact complexFibreLineFrameChart_apply
      cap.C σ cap.hSmooth
      (SheafOfModules.unit cap.C.X.ringCatSheaf)
      cap.j (fullP.symm z)
  rw [hFun]
  exact hOriginal

variable (pl : OriginalBalancedCutPlumbing σ a)

/-- The other ORIGINAL compact curve uses exactly the same
general chosen-to-marked analytic transition proof, with its
own unchanged projective curve and marked chart geometry. -/
theorem OriginalBalancedCutPlumbing.both_original_core_to_marked_analytic
    (p : ComplexRationalPoint pl.plus.C σ)
    (q : ComplexRationalPoint pl.minus.C σ) :
    (let e := (complexFibreGlobalChartAt
      pl.plus.C σ pl.plus.hSmooth p).symm.trans
        pl.plus.originalChart
     AnalyticOnNhd ℂ e e.source) ∧
    (let e := (complexFibreGlobalChartAt
      pl.minus.C σ pl.minus.hSmooth q).symm.trans
        pl.minus.originalChart
     AnalyticOnNhd ℂ e e.source) :=
  ⟨pl.plus.originalChosen_to_marked_analyticOnNhd p,
   pl.minus.originalChosen_to_marked_analyticOnNhd q⟩

/-- The ORIGINAL negative compact-curve marked coordinate-to-
sewn-neck transition t/w is complex differentiable at
EVERY nonzero complex coordinate. Its derivative is the
actual Wentworth local plumbing Jacobian, which never
vanishes on the noncentral overlap. -/
theorem OriginalBalancedCutPlumbing.minusMarked_to_neck_differentiableOn :
    DifferentiableOn ℂ (fun w : ℂ => pl.t/w)
      {w : ℂ | w ≠ 0} := by
  intro w hw
  exact (pl.originalMinus_to_neck_hasDerivAt
    w hw).differentiableAt.differentiableWithinAt

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
