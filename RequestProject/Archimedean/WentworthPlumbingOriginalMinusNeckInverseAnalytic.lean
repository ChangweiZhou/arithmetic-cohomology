module

public import RequestProject.Archimedean.WentworthPlumbingOriginalReciprocalOpenPartial
public import RequestProject.Archimedean.WentworthPlumbingOriginalMinusCoreNeckAnalytic
public import RequestProject.Archimedean.WentworthPlumbingOriginalPlusNeckInverseAnalytic
public import Mathlib.Analysis.Analytic.Composition

set_option autoImplicit false

/-!
# The REVERSE actual negative original-core / sewn-neck analytic transition

The original negative chosen core -> actual sewn neck has
already been proved source-level holomorphic on its entire
transition source, by the genuine original curve scalar
formula z -> t/marked(chosen^{-1}(z)). Yet a complex atlas
also requires the REVERSE transition on the actual target.

We now construct its entire comparison with an ACTUAL
holomorphic OPEN PARTIAL HOMEOMORPHISM (not an undefined
inverse of a scalar formula):

  F := originalChosenChart.symm.trans originalMarkedChart
  R := F.trans originalPlumbingReciprocalOpenChart(t).

The previous overlap witness source theorem proves:
  T.source ⊆ R.source,
  T = R pointwise on T.source,
where T is the ACTUAL sewn negative original-core -> neck
transition and not an independently constructed model map.

The reverse ORIGINAL chart F.symm is holomorphic by the
pre-existing original compact-curve analytic transition,
and the true reciprocal partial-chart inverse is t/z,
holomorphic off zero by the constructed original
plumbing involution. Consequently R.symm is analytic on
the ENTIRE R.target.

The previously established exact reverse EqOn transfer
then proves T.symm holomorphic on the ENTIRE T.target.
No global IsManifold compatibility hypothesis, inverse
function axiom, or accidental antiholomorphic reflection
enters the proof.

Together with positive original-core/neck and same-side
old-chart transitions, this supplies all the pairwise
non-disjoint overlap ANALYTIC INPUTS for the final
global sewn-complex-manifold compatibility assembly.
The positive-vs-negative open core overlap must still
be shown empty, and the final ChartedSpace/IsManifold
compatibility remains the next separate endpoint.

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

local instance negativeReversePlusTopology :
    TopologicalSpace (ComplexRationalPoint pl.plus.C σ) :=
  complexRationalPointTopology pl.plus.C σ
local instance negativeReverseMinusTopology :
    TopologicalSpace (ComplexRationalPoint pl.minus.C σ) :=
  complexRationalPointTopology pl.minus.C σ
local instance negativeReverseSewnTopology :
    TopologicalSpace pl.CutGlued := pl.gluedTopology

/-- The ACTUAL negative sewn-core to physical sewn-neck
transition has the SAME analytic partial-map value
and a SMALLER source than the explicit composition of
the ORIGINAL old chosen-to-marked chart with the real
original holomorphic reciprocal open partial chart t/w.

The source relation follows from actual original geometric
exterior + inner neck witnesses, not a freely supplied
new compatibility assertion. -/
theorem OriginalBalancedCutPlumbing.minusCore_to_neck_originalComparison
    (p : {x : ComplexRationalPoint pl.minus.C σ //
      x ∈ pl.minus.originalExteriorOpen}) :
    let old := complexFibreGlobalChartAt
      pl.minus.C σ pl.minus.hSmooth p.val
    let F := old.symm.trans pl.minus.originalChart
    let R := F.trans
      (originalPlumbingReciprocalOpenChart pl.t pl.ht)
    let T := (pl.minusOriginalCoreChartAt p).symm.trans
      pl.originalNeckOpenChart
    T.source ⊆ R.source ∧ Set.EqOn T R T.source := by
  let old := complexFibreGlobalChartAt
    pl.minus.C σ pl.minus.hSmooth p.val
  let F : OpenPartialHomeomorph ℂ ℂ :=
    old.symm.trans pl.minus.originalChart
  let U : OpenPartialHomeomorph ℂ ℂ :=
    originalPlumbingReciprocalOpenChart pl.t pl.ht
  let R : OpenPartialHomeomorph ℂ ℂ := F.trans U
  let T : OpenPartialHomeomorph ℂ ℂ :=
    (pl.minusOriginalCoreChartAt p).symm.trans
      pl.originalNeckOpenChart
  have hSource : T.source ⊆ R.source := by
    intro z hz
    obtain ⟨u,w,huOld,hwInner,hzOld,hSame⟩ :=
      pl.minusCoreNeck_overlap_witness p z hz
    have hOldTarget : z ∈ old.target := by
      rw [← hzOld]
      exact old.map_source huOld
    have hSamePoint :
        u.val = (pl.minusCutOfInner w hwInner.le).val :=
      congrArg Subtype.val hSame
    have hMarked : u.val ∈
        pl.minus.originalChart.source := by
      rw [hSamePoint]
      exact pl.minus.originalChart.map_target w.property.2.2
    have hInv : old.symm z = u.val := by
      rw [← hzOld]
      exact old.left_inv huOld
    have hNonzero :
        pl.minus.originalChart u.val ≠ 0 := by
      rw [hSamePoint, pl.minusCutOfInner_chart]
      exact div_ne_zero pl.ht w.property.1
    have hF : z ∈ F.source := by
      exact ⟨hOldTarget,hInv ▸ hMarked⟩
    have hU : F z ∈ U.source := by
      change F z ≠ 0
      change pl.minus.originalChart (old.symm z) ≠ 0
      rw [hInv]
      exact hNonzero
    change z ∈ F.source ∧ F z ∈ U.source
    exact ⟨hF,hU⟩
  have hEq : Set.EqOn T R T.source := by
    intro z hz
    obtain ⟨u,w,huOld,hwInner,hzOld,hSame⟩ :=
      pl.minusCoreNeck_overlap_witness p z hz
    have hVal :=
      pl.minusChosen_to_neck_overlap_value
        p u huOld w hwInner.le hSame
    change T (old u.val) = pl.t / F (old u.val) at hVal
    rw [hzOld] at hVal
    change T z = U (F z)
    rw [originalPlumbingReciprocalOpenChart_apply]
    exact hVal
  exact ⟨hSource,hEq⟩

/-- A genuine original chosen-to-marked analytic partial
homeomorphism, followed by the TRUE complex reciprocal
open partial chart, has an ANALYTIC INVERSE on its actual
full target. This uses the independently proved ORIGINAL
marked-to-chosen inverse analyticity and reciprocal
analyticity, with the genuine partial-map source. -/
theorem OriginalBalancedCutPlumbing.minusOriginalReciprocalModel_inverse_analytic
    (p : {x : ComplexRationalPoint pl.minus.C σ //
      x ∈ pl.minus.originalExteriorOpen}) :
    let old := complexFibreGlobalChartAt
      pl.minus.C σ pl.minus.hSmooth p.val
    let F := old.symm.trans pl.minus.originalChart
    let R := F.trans
      (originalPlumbingReciprocalOpenChart pl.t pl.ht)
    AnalyticOnNhd ℂ R.symm R.target := by
  let old := complexFibreGlobalChartAt
    pl.minus.C σ pl.minus.hSmooth p.val
  let F : OpenPartialHomeomorph ℂ ℂ :=
    old.symm.trans pl.minus.originalChart
  let U : OpenPartialHomeomorph ℂ ℂ :=
    originalPlumbingReciprocalOpenChart pl.t pl.ht
  let R : OpenPartialHomeomorph ℂ ℂ := F.trans U
  have hOriginal :
      AnalyticOnNhd ℂ F.symm F.target := by
    change AnalyticOnNhd ℂ
      (pl.minus.originalChart.symm.trans old)
      (pl.minus.originalChart.symm.trans old).source
    exact pl.minus.originalMarked_to_chosen_analyticOnNhd p.val
  have hReciprocal :
      AnalyticOnNhd ℂ U.symm U.target :=
    originalPlumbingReciprocalOpenChart_symm_analytic pl.t pl.ht
  intro z hz
  have hzU : z ∈ U.target := by
    have h := hz
    rw [OpenPartialHomeomorph.trans_target] at h
    exact h.1
  have hzF : U.symm z ∈ F.target := by
    have h := hz
    rw [OpenPartialHomeomorph.trans_target] at h
    exact h.2
  change AnalyticAt ℂ (fun w : ℂ => F.symm (U.symm w)) z
  exact (hOriginal (U.symm z) hzF).comp
    (hReciprocal z hzU)

/-- The ACTUAL negative sewn-neck to original negative chosen
core chart is holomorphic on its entire true open source.
Neither the global sewn IsManifold structure nor any
abstract inverse analyticity is assumed: the previous
partial-map comparison and real original t/z inverse
are the complete proof. -/
theorem OriginalBalancedCutPlumbing.neck_to_minusCore_analyticOnNhd
    (p : {x : ComplexRationalPoint pl.minus.C σ //
      x ∈ pl.minus.originalExteriorOpen}) :
    let T := pl.originalNeckOpenChart.symm.trans
      pl.minusOriginalCoreChartAt p
    AnalyticOnNhd ℂ T T.source := by
  let old := complexFibreGlobalChartAt
    pl.minus.C σ pl.minus.hSmooth p.val
  let F : OpenPartialHomeomorph ℂ ℂ :=
    old.symm.trans pl.minus.originalChart
  let R : OpenPartialHomeomorph ℂ ℂ :=
    F.trans (originalPlumbingReciprocalOpenChart pl.t pl.ht)
  let T : OpenPartialHomeomorph ℂ ℂ :=
    (pl.minusOriginalCoreChartAt p).symm.trans
      pl.originalNeckOpenChart
  obtain ⟨hSource,hSame⟩ :=
    pl.minusCore_to_neck_originalComparison p
  have hInverse :
      AnalyticOnNhd ℂ R.symm R.target :=
    pl.minusOriginalReciprocalModel_inverse_analytic p
  change AnalyticOnNhd ℂ T.symm T.target
  exact analyticTransition_reverse_of_source_eqOn
    T R hSource hSame hInverse

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
