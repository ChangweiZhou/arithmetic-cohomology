module

public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralExtendedGlobalIsManifoldRepaired
public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralNodeOpenChartRepaired
public import RequestProject.Archimedean.WentworthPlumbingOriginalJointProjectionHolomorphic
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Analytic.Basic

set_option autoImplicit false

/-!
# THE TRUE ORIGINAL UNPUNCTURED WENTWORTH PARAMETER π IS HOLOMORPHIC IN EVERY CHART

The repaired five-source relative family now has a source-level
global TWO-complex-dimensional `IsManifold` using the actual
original smooth projective compact-curve chosen charts on both
old components and the genuine zw=t smoothing node chart,
including the central parameter t=0.

Holomorphic coordinate transition compatibility is not enough
to establish that the original map to the complex t disk is
a holomorphic family projection. We separately compute its
EXACT coordinate representation in ALL original source charts.

In every genuine full-disk old positive or negative fixed-core
relative chosen chart, the original parameter is LITERALLY the
first complex coordinate t, even at t=0. This is proved using
the corrected REAL old-core `IsOpenEmbedding` and the inverse
laws of the original open subtype parameter chart, not an
abstract holomorphic projection assumption.

On the ACTUAL corrected central node chart, the parameter
is LITERALLY the jointly analytic complex product (z,w)↦zw
on the whole genuine open node domain including its origin.
This was previously proved for the REPAIRED topology.

Therefore for every selected relative chart in the EXACT
source-constructed global corrected atlas, the original
projection `extendedParameter` is jointly complex analytic
on the entire chart target. This is a source-level
holomorphic relative map over the FULL unpunctured disk.

It does NOT yet establish properness, flatness, Hausdorffness
or the convergent analytic structure sheaf stalk at the node,
nor does it identify the old fixed-t analytic fibres.
No Lean/lake compilation, CI or axiom audit.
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
    TopologicalSpace P.ExtendedPoints := P.extendedTotalTopologyWithCores

/-- Exact relative parameter coordinate on the WHOLE
TARGET of any ACTUAL positive original fixed-core chosen
chart of the real parameter-dependent sewn total family. -/
theorem OriginalFixedTwoCurvePlumbing.extendedParameter_in_plusRelativeChart_repaired
    (anchor : P.ExtendedPlusCore)
    (w : ℂ × ℂ)
    (hw : w ∈ (P.extendedPlusRelativeChartAt_repaired anchor).target) :
    P.extendedParameter
      ((P.extendedPlusRelativeChartAt_repaired anchor).symm w) = w.1 := by
  let d : TopologicalSpace.Opens ℂ :=
    ⟨{t : ℂ | P.fullAdmissible t},P.fullAdmissible_isOpen⟩
  have hd : Nonempty d := ⟨anchor.1⟩
  let eT : OpenPartialHomeomorph P.FullParameter ℂ :=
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
  let e : OpenPartialHomeomorph P.ExtendedPlusCore (ℂ × ℂ) :=
    eT.prod (eOld.trans old)
  have hBaseTarget : w.1 ∈ eT.target := by
    have hProd : w ∈ e.target := by
      simpa only [OpenPartialHomeomorph.lift_openEmbedding_target]
        using hw
    exact hProd.1
  change P.extendedParameter
    (((e.lift_openEmbedding
      P.extendedPlusCore_isOpenEmbedding_repaired).symm) w) = w.1
  rw [OpenPartialHomeomorph.lift_openEmbedding_symm]
  change ((e.symm w).1.val : ℂ) = w.1
  change (eT.symm w.1).val = w.1
  exact eT.right_inv hBaseTarget

/-- Exact SAME original complex t coordinate in every
negative relative chosen core chart, with the unchanged
negative projective curve chosen coordinate as second
complex variable. -/
theorem OriginalFixedTwoCurvePlumbing.extendedParameter_in_minusRelativeChart_repaired
    (anchor : P.ExtendedMinusCore)
    (w : ℂ × ℂ)
    (hw : w ∈ (P.extendedMinusRelativeChartAt_repaired anchor).target) :
    P.extendedParameter
      ((P.extendedMinusRelativeChartAt_repaired anchor).symm w) = w.1 := by
  let d : TopologicalSpace.Opens ℂ :=
    ⟨{t : ℂ | P.fullAdmissible t},P.fullAdmissible_isOpen⟩
  have hd : Nonempty d := ⟨anchor.1⟩
  let eT : OpenPartialHomeomorph P.FullParameter ℂ :=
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
  let e : OpenPartialHomeomorph P.ExtendedMinusCore (ℂ × ℂ) :=
    eT.prod (eOld.trans old)
  have hBaseTarget : w.1 ∈ eT.target := by
    have hProd : w ∈ e.target := by
      simpa only [OpenPartialHomeomorph.lift_openEmbedding_target]
        using hw
    exact hProd.1
  change P.extendedParameter
    (((e.lift_openEmbedding
      P.extendedMinusCore_isOpenEmbedding_repaired).symm) w) = w.1
  rw [OpenPartialHomeomorph.lift_openEmbedding_symm]
  change ((e.symm w).1.val : ℂ) = w.1
  change (eT.symm w.1).val = w.1
  exact eT.right_inv hBaseTarget

/-- The REAL original parameter projection is jointly
COMPLEX ANALYTIC on the entire genuine source of every
positive relative original compact-curve chosen chart. -/
theorem OriginalFixedTwoCurvePlumbing.extendedParameter_plusRelative_analytic_repaired
    (anchor : P.ExtendedPlusCore) :
    AnalyticOnNhd ℂ
      (fun w : ℂ × ℂ =>
        P.extendedParameter
          ((P.extendedPlusRelativeChartAt_repaired anchor).symm w))
      (P.extendedPlusRelativeChartAt_repaired anchor).target := by
  let E := P.extendedPlusRelativeChartAt_repaired anchor
  have hEq : Set.EqOn
      (fun w : ℂ × ℂ => P.extendedParameter (E.symm w))
      (fun w : ℂ × ℂ => w.1) E.target := by
    intro w hw
    exact P.extendedParameter_in_plusRelativeChart_repaired anchor w hw
  exact AnalyticOnNhd.congr E.open_target
    analyticOnNhd_fst hEq

/-- Same actual original relative projection analyticity
on the whole negative chosen core chart target. -/
theorem OriginalFixedTwoCurvePlumbing.extendedParameter_minusRelative_analytic_repaired
    (anchor : P.ExtendedMinusCore) :
    AnalyticOnNhd ℂ
      (fun w : ℂ × ℂ =>
        P.extendedParameter
          ((P.extendedMinusRelativeChartAt_repaired anchor).symm w))
      (P.extendedMinusRelativeChartAt_repaired anchor).target := by
  let E := P.extendedMinusRelativeChartAt_repaired anchor
  have hEq : Set.EqOn
      (fun w : ℂ × ℂ => P.extendedParameter (E.symm w))
      (fun w : ℂ × ℂ => w.1) E.target := by
    intro w hw
    exact P.extendedParameter_in_minusRelativeChart_repaired anchor w hw
  exact AnalyticOnNhd.congr E.open_target
    analyticOnNhd_fst hEq


/-- MAIN REAL RELATIVE ORIGINAL GEOMETRIC CONCLUSION:
the SAME ACTUAL unpunctured family complex parameter map is
holomorphic on the entire target of EVERY genuinely selected
source-covering original ℂ² chart, including the old marked
central node where its formula is t=z*w.

No holomorphic-family hypothesis was supplied in the input;
the projection formulas are deduced from the independently
constructed genuine original projective-curve/node charts. -/
theorem OriginalFixedTwoCurvePlumbing.extendedParameter_in_all_relativeCharts_analytic_repaired
    (e : OpenPartialHomeomorph P.ExtendedPoints (ℂ × ℂ))
    (he : e ∈ P.originalExtendedRelativeChartFamily_repaired) :
    AnalyticOnNhd ℂ
      (fun w : ℂ × ℂ => P.extendedParameter (e.symm w))
      e.target := by
  rcases he with ((hn | hp) | hm)
  · have heq : e = P.centralExtendedNodeOpenChart_repaired := hn
    subst e
    exact P.extendedParameter_nodeChart_analytic_repaired
  · obtain ⟨anchor,rfl⟩ := hp
    exact P.extendedParameter_plusRelative_analytic_repaired anchor
  · obtain ⟨anchor,rfl⟩ := hm
    exact P.extendedParameter_minusRelative_analytic_repaired anchor

/-- The globally source-SELECTED actual original ℂ² relative
charts (not an arbitrary atlas) all render the genuine
extended smoothing map holomorphic on their open target. -/
theorem OriginalFixedTwoCurvePlumbing.extendedParameter_chartAt_analytic_repaired
    (y : P.ExtendedPoints) :
    AnalyticOnNhd ℂ
      (fun w : ℂ × ℂ =>
        P.extendedParameter
          ((P.originalExtendedChartAt_repaired y).symm w))
      (P.originalExtendedChartAt_repaired y).target :=
  P.extendedParameter_in_all_relativeCharts_analytic_repaired
    (P.originalExtendedChartAt_repaired y)
    (P.originalExtendedChartAt_mem_family_repaired y)

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
