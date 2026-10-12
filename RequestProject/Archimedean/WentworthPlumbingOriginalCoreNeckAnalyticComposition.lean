module

public import RequestProject.Archimedean.WentworthPlumbingOriginalCoreCoreAnalyticTransitions
public import RequestProject.Archimedean.WentworthPlumbingOriginalCoreHolomorphicInputs
public import RequestProject.Archimedean.WentworthPlumbingOriginalNeckCoreTransitions
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Composition

set_option autoImplicit false

/-!
# BOTH holomorphic directions between original chosen core charts and physical neck

The previous Wentworth source proves that every original
chosen-to-marked transition is analytically equal to the
previously verified ORIGINAL complex-fibre global transition.
The present module fills the REVERSE original marked-to-chosen
direction, using the same original chart inverse and the
actual unchanged original frame-subordinate marked chart.

For EVERY original chosen chart p, we obtain TWO explicit
analytic functions on their genuine open source:

  chosen_p -> original marked coordinate w;
  original marked coordinate w -> chosen_p.

For the negative compact curve, the physical sewn neck
coordinate is z=t/w. Hence the mixed global atlas overlap
maps, in both directions, are the ORIGINAL analytic
functions composed with the actual noncentral reciprocal:

  chosen_p-coordinate u ↦ t / marked(chosen_p^{-1}(u)),
  neck coordinate z ↦ chosen_p(marked^{-1}(t/z)).

We prove their AnalyticOnNhd properties DIRECTLY by the
existing original compact-fibre analytic chart transitions,
the elementary complex analyticity of t/z off z=0,
and analytic function composition. Their domains exclude
the ACTUAL reciprocal pole explicitly.

This does NOT assume that the global sewn quotient is an
IsManifold; it constructs exactly the analytic mixed-chart
formulas that will be transported to the quotient's already
constructed OpenPartialHomeomorph atlas in the next step.

SOURCE ONLY; no Lean/lake compilation, CI or axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K]
    (σ : K →+* ℂ)
variable {a : ℝ} (cap : OriginalCompactExteriorCap σ a)

local instance originalMixedChartTopology :
    TopologicalSpace (ComplexRationalPoint cap.C σ) :=
  complexRationalPointTopology cap.C σ

/-- The true original marked-coordinate to original chosen-
coordinate transition on the SAME original compact fibre.
The marked chart is the ORIGINAL already constructed
frame-subordinate restriction of the chosen global chart
at the marked center, not a new coordinate chart. -/
theorem OriginalCompactExteriorCap.originalMarked_to_chosen_analyticOnNhd
    (p : ComplexRationalPoint cap.C σ) :
    let T := cap.originalChart.symm.trans
      (complexFibreGlobalChartAt cap.C σ cap.hSmooth p)
    AnalyticOnNhd ℂ T T.source := by
  let fullJ := complexFibreGlobalChartAt
    cap.C σ cap.hSmooth cap.j.center
  let fullP := complexFibreGlobalChartAt
    cap.C σ cap.hSmooth p
  let T := cap.originalChart.symm.trans fullP
  let R := fullJ.symm.trans fullP
  have hSub : T.source ⊆ R.source := by
    intro z hz
    have hj : z ∈ fullJ.target := by
      exact hz.1.1
    have hp : fullJ.symm z ∈ fullP.source := by
      have h := hz.2
      rw [complexFibreLineFrameChart_symm_apply
        cap.C σ cap.hSmooth
        (SheafOfModules.unit cap.C.X.ringCatSheaf) cap.j] at h
      exact h
    exact ⟨hj,hp⟩
  have hEq : Set.EqOn T R T.source := by
    intro z hz
    change fullP (cap.originalChart.symm z) =
      fullP (fullJ.symm z)
    rw [complexFibreLineFrameChart_symm_apply
      cap.C σ cap.hSmooth
      (SheafOfModules.unit cap.C.X.ringCatSheaf) cap.j]
  have hOld :
      AnalyticOnNhd ℂ R T.source :=
    (complexFibreGlobalChartAt_transition_analyticOnNhd
      cap.C σ cap.hSmooth cap.j.center p).mono hSub
  exact AnalyticOnNhd.congr T.open_source hOld hEq

/-- The two ACTUAL original compact-fibre chart directions
are both analytic on their respective open sources.
This theorem does NOT import any separate notion of
analytic compatibility of the sewn quotient. -/
theorem OriginalCompactExteriorCap.originalChosen_marked_both_analytic
    (p : ComplexRationalPoint cap.C σ) :
    (let T := (complexFibreGlobalChartAt
       cap.C σ cap.hSmooth p).symm.trans cap.originalChart
     AnalyticOnNhd ℂ T T.source) ∧
    (let T := cap.originalChart.symm.trans
       (complexFibreGlobalChartAt cap.C σ cap.hSmooth p)
     AnalyticOnNhd ℂ T T.source) :=
  ⟨cap.originalChosen_to_marked_analyticOnNhd p,
   cap.originalMarked_to_chosen_analyticOnNhd p⟩

/-- The TRUE complex reciprocal with a FIXED plumbing
parameter t is analytic at every nonzero complex point.
This is NOT the real-analytic angular reversal, which
would give the wrong complex structure. -/
theorem plumbingReciprocal_analyticAt
    (t w : ℂ) (hw : w ≠ 0) :
    AnalyticAt ℂ (fun x : ℂ => t / x) w :=
  analyticAt_const.div analyticAt_id hw

/-- The complex physical plumbing reciprocal is analytic
on the entire punctured complex plane, uniformly in the
original parameter t for each fixed fibre. -/
theorem plumbingReciprocal_analyticOnNhd (t : ℂ) :
    AnalyticOnNhd ℂ (fun w : ℂ => t/w)
      {w : ℂ | w ≠ 0} := by
  intro w hw
  exact plumbingReciprocal_analyticAt t w hw

/-- GENERIC exact analytic composition: any original chart
change that is analytic on its own genuine open source
remains analytic after applying the true reciprocal
z -> t/z, on the ACTUAL noncentral reciprocal preimage
of that original source. -/
theorem analyticOriginalChart_after_plumbingReciprocal
    (t : ℂ) (F : OpenPartialHomeomorph ℂ ℂ)
    (hF : AnalyticOnNhd ℂ F F.source) :
    AnalyticOnNhd ℂ
      (fun z : ℂ => F (t/z))
      {z | z ≠ 0 ∧ t/z ∈ F.source} := by
  intro z hz
  exact (hF (t/z) hz.2).comp
    (plumbingReciprocal_analyticAt t z hz.1)

/-- An original chosen compact-curve chart coordinate u
transports to the TRUE physical negative-side neck
coordinate by the analytic map
   u -> t / (marked ∘ chosen^{-1})(u).
The only excluded points are where the original chosen
chart transition is undefined or its marked coordinate
equals zero (the genuine puncture). -/
theorem OriginalCompactExteriorCap.originalChosen_to_sewnMinusNeck_analytic
    (t : ℂ) (p : ComplexRationalPoint cap.C σ) :
    let F := (complexFibreGlobalChartAt
      cap.C σ cap.hSmooth p).symm.trans cap.originalChart
    AnalyticOnNhd ℂ
      (fun u : ℂ => t / F u)
      {u | u ∈ F.source ∧ F u ≠ 0} := by
  let F := (complexFibreGlobalChartAt
    cap.C σ cap.hSmooth p).symm.trans cap.originalChart
  have hf : AnalyticOnNhd ℂ F F.source :=
    cap.originalChosen_to_marked_analyticOnNhd p
  intro u hu
  exact analyticAt_const.div (hf u hu.1) hu.2

/-- Conversely the physical neck z-coordinate reaches an
arbitrary ORIGINAL negative chosen chart by the analytic
map z -> chosen(marked^{-1}(t/z)). This is derived
directly from the ORIGINAL marked-to-chosen analytic
transition and the genuine holomorphic reciprocal. -/
theorem OriginalCompactExteriorCap.sewnMinusNeck_to_originalChosen_analytic
    (t : ℂ) (p : ComplexRationalPoint cap.C σ) :
    let F := cap.originalChart.symm.trans
      (complexFibreGlobalChartAt cap.C σ cap.hSmooth p)
    AnalyticOnNhd ℂ
      (fun z : ℂ => F (t/z))
      {z | z ≠ 0 ∧ t/z ∈ F.source} := by
  let F := cap.originalChart.symm.trans
    (complexFibreGlobalChartAt cap.C σ cap.hSmooth p)
  exact analyticOriginalChart_after_plumbingReciprocal
    t F (cap.originalMarked_to_chosen_analyticOnNhd p)

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
