module

public import RequestProject.Archimedean.WentworthPlumbingOriginalJointGlobalIsManifold
public import RequestProject.Archimedean.WentworthPlumbingOriginalJointNeckProjectionAnalytic
public import RequestProject.Archimedean.WentworthPlumbingOriginalJointFixedCoreCharts
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Analytic.Basic

set_option autoImplicit false

/-!
# ACTUAL relative parameter t is holomorphic in EVERY original total-space chart

The preceding source now constructs the real original
noncentral Wentworth sewn total family as a candidate complex
C^ω TWO-DIMENSIONAL analytic manifold. Its point space
and topology come from one fixed pair of original projective
smooth complex curves and the genuine separating seam
z_plus*z_minus=t.

That source proves ALL nine ordered chart-to-chart
transitions holomorphic, with no abstract analytic family
provided as a hypothesis.

This module supplies the crucial RELATIVE condition that
the ACTUAL original parameter projection
   π : TotalPoints -> ℂ
is holomorphic in ALL actual constructed charts, rather
than only being a continuous map from the raw quotient.

For each positive or negative relative core chosen chart,
the map was built as the literal product of:
  original complex parameter open-subtype inclusion
    t ↦ t,
  unchanged old original projective compact curve chart
    p ↦ chosenChart(p).
Its inverse therefore recovers the SAME original complex
parameter as its FIRST complex coordinate, exactly on its
true open target. Prove this directly with Mathlib's
`lift_openEmbedding_symm` and original open-subtype
partial-homeomorphism inverse law.

On the true joint neck, the SAME exact local equality
`π∘jointNeckChart.symm(t,z)=t` was previously proved.

Consequently every chart in the SOURCE-CONSTRUCTED real
original relative atlas has a holomorphic parameter
projection, expressed by the actual first projection
`ℂ×ℂ→ℂ` on its whole open target.

No fake constant-parameter family, background smoothing
space or analyticity premise is assumed.

The t=0 stable nodal central fibre, complex-flat
extension over it, physical metric, global Neumann jump,
BFK and bosonization remain mathematical gaps.

SOURCE ONLY; no Lean/lake compilation, CI or axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology Manifold

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K]
  (σ : K →+* ℂ) {a0 : ℝ}
  (P : OriginalFixedTwoCurvePlumbing σ a0)

local instance relativeProjectionPlusCurveTopology :
    TopologicalSpace (ComplexRationalPoint P.plus.C σ) :=
  complexRationalPointTopology P.plus.C σ
local instance relativeProjectionMinusCurveTopology :
    TopologicalSpace (ComplexRationalPoint P.minus.C σ) :=
  complexRationalPointTopology P.minus.C σ
local instance relativeProjectionTotalTopology :
    TopologicalSpace P.TotalPoints := P.totalSewnTopology

/-- Exact relative parameter coordinate on the WHOLE
TARGET of any ACTUAL positive original fixed-core chosen
chart of the real parameter-dependent sewn total family. -/
theorem OriginalFixedTwoCurvePlumbing.parameter_in_plusRelativeChart
    (anchor : P.FixedPlusCore)
    (w : ℂ × ℂ)
    (hw : w ∈ (P.fixedPlusRelativeChartAt anchor).target) :
    P.parameterProjection
      ((P.fixedPlusRelativeChartAt anchor).symm w) = w.1 := by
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
  let eOld : OpenPartialHomeomorph
      {p : ComplexRationalPoint P.plus.C σ //
        p ∈ P.plus.originalExteriorOpen}
      (ComplexRationalPoint P.plus.C σ) :=
    s.openPartialHomeomorphSubtypeCoe hs
  let old := complexFibreGlobalChartAt
    P.plus.C σ P.plus.hSmooth anchor.2.val
  let e : OpenPartialHomeomorph P.FixedPlusCore (ℂ × ℂ) :=
    eT.prod (eOld.trans old)
  have hBaseTarget : w.1 ∈ eT.target := by
    have hProd : w ∈ e.target := by
      simpa only [OpenPartialHomeomorph.lift_openEmbedding_target]
        using hw
    exact hProd.1
  change P.parameterProjection
    (((e.lift_openEmbedding
      P.fixedPlusCoreIntoTotal_isOpenEmbedding).symm) w) = w.1
  rw [OpenPartialHomeomorph.lift_openEmbedding_symm]
  change ((e.symm w).1.val : ℂ) = w.1
  change (eT.symm w.1).val = w.1
  exact eT.right_inv hBaseTarget

/-- Exact SAME original complex t coordinate in every
negative relative chosen core chart, with the unchanged
negative projective curve chosen coordinate as second
complex variable. -/
theorem OriginalFixedTwoCurvePlumbing.parameter_in_minusRelativeChart
    (anchor : P.FixedMinusCore)
    (w : ℂ × ℂ)
    (hw : w ∈ (P.fixedMinusRelativeChartAt anchor).target) :
    P.parameterProjection
      ((P.fixedMinusRelativeChartAt anchor).symm w) = w.1 := by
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
  let eOld : OpenPartialHomeomorph
      {q : ComplexRationalPoint P.minus.C σ //
        q ∈ P.minus.originalExteriorOpen}
      (ComplexRationalPoint P.minus.C σ) :=
    s.openPartialHomeomorphSubtypeCoe hs
  let old := complexFibreGlobalChartAt
    P.minus.C σ P.minus.hSmooth anchor.2.val
  let e : OpenPartialHomeomorph P.FixedMinusCore (ℂ × ℂ) :=
    eT.prod (eOld.trans old)
  have hBaseTarget : w.1 ∈ eT.target := by
    have hProd : w ∈ e.target := by
      simpa only [OpenPartialHomeomorph.lift_openEmbedding_target]
        using hw
    exact hProd.1
  change P.parameterProjection
    (((e.lift_openEmbedding
      P.fixedMinusCoreIntoTotal_isOpenEmbedding).symm) w) = w.1
  rw [OpenPartialHomeomorph.lift_openEmbedding_symm]
  change ((e.symm w).1.val : ℂ) = w.1
  change (eT.symm w.1).val = w.1
  exact eT.right_inv hBaseTarget

/-- The REAL original parameter projection is jointly
COMPLEX ANALYTIC on the entire genuine source of every
positive relative original compact-curve chosen chart. -/
theorem OriginalFixedTwoCurvePlumbing.parameter_plusRelative_analytic
    (anchor : P.FixedPlusCore) :
    AnalyticOnNhd ℂ
      (fun w : ℂ × ℂ =>
        P.parameterProjection
          ((P.fixedPlusRelativeChartAt anchor).symm w))
      (P.fixedPlusRelativeChartAt anchor).target := by
  let E := P.fixedPlusRelativeChartAt anchor
  have hEq : Set.EqOn
      (fun w : ℂ × ℂ => P.parameterProjection (E.symm w))
      (fun w : ℂ × ℂ => w.1) E.target := by
    intro w hw
    exact P.parameter_in_plusRelativeChart anchor w hw
  exact AnalyticOnNhd.congr E.open_target
    analyticOnNhd_fst hEq

/-- Same actual original relative projection analyticity
on the whole negative chosen core chart target. -/
theorem OriginalFixedTwoCurvePlumbing.parameter_minusRelative_analytic
    (anchor : P.FixedMinusCore) :
    AnalyticOnNhd ℂ
      (fun w : ℂ × ℂ =>
        P.parameterProjection
          ((P.fixedMinusRelativeChartAt anchor).symm w))
      (P.fixedMinusRelativeChartAt anchor).target := by
  let E := P.fixedMinusRelativeChartAt anchor
  have hEq : Set.EqOn
      (fun w : ℂ × ℂ => P.parameterProjection (E.symm w))
      (fun w : ℂ × ℂ => w.1) E.target := by
    intro w hw
    exact P.parameter_in_minusRelativeChart anchor w hw
  exact AnalyticOnNhd.congr E.open_target
    analyticOnNhd_fst hEq

/-- MAIN RELATIVE ANALYTIC PROJECTIVE-FAMILY CONCLUSION:
the SAME REAL ORIGINAL noncentral sewn-family parameter
map is holomorphic in every ACTUAL source-selected joint
relative chart (positive old core, negative old core, or
true reciprocal neck).

This is proved by classification of the REAL original
chart family, not postulated as a "holomorphic family"
hypothesis. It does NOT construct the central node t=0. -/
theorem OriginalFixedTwoCurvePlumbing.parameter_in_all_relativeCharts_analytic
    (e : OpenPartialHomeomorph P.TotalPoints (ℂ × ℂ))
    (he : e ∈ P.originalRelativeChartFamily) :
    AnalyticOnNhd ℂ
      (fun w : ℂ × ℂ => P.parameterProjection (e.symm w))
      e.target := by
  rcases he with ((hn|hp)|hm)
  · obtain ⟨base,rfl⟩ := hn
    exact P.parameter_in_jointNeckChart_analyticOnNhd base
  · obtain ⟨anchor,rfl⟩ := hp
    exact P.parameter_plusRelative_analytic anchor
  · obtain ⟨anchor,rfl⟩ := hm
    exact P.parameter_minusRelative_analytic anchor

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
