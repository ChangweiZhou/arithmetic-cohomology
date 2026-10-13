module

public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralNodeOpenEmbeddingRepaired
public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralNodeAnalyticLocal
public import Mathlib.Topology.OpenPartialHomeomorph.Basic
public import Mathlib.Topology.OpenPartialHomeomorph.Constructions
public import Mathlib.Topology.OpenPartialHomeomorph.Composition
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear

set_option autoImplicit false

/-!
# REPAIRED original central-node OPEN CHART with holomorphic projection t=zw

The corrected FIVE-SOURCE G1C-3E1 source derives an actual
`IsOpenEmbedding centralLocalIntoExtended` for the
UNPUNCTURED original two-curve sewing total family,
by independently checking arbitrary-open images
against the genuine old noncentral family, the old
marked central Quot, and the local complex zw=t model.

An open embedding from an OPEN complex coordinate
subtype Ω⊂C² into the real original total space has
a genuine continuous inverse on an OPEN image.
There is no longer an abstract promised "node chart".

This file constructs that very inverse as a literal
Mathlib `OpenPartialHomeomorph ExtendedPoints (ℂ×ℂ)`,
with source exactly the actual local attachment image,
and target exactly the original marked coordinate
local smoothing region Ω.

The ACTUAL central node has coordinate (0,0).
For EVERY (z,w) in the entire local region, applying
the chart to the attached original global point gives
exactly (z,w), not a model coordinate up to choice.

Most importantly, on the FULL chart target the actual
original relative parameter is exactly
    (z,w) ↦ z*w,
and hence is jointly COMPLEX ANALYTIC all the way
through the original central marked node.

The singularity is that of the central FIBRE t=0,
not of the two-dimensional local total-space chart.
Full global relative atlas, analytic sheaf and
proper/flat extended morphism remain separate gates.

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

/-- An ACTUAL original global central node coordinate chart
on the SAME extended sewn two-original-curve total family.
It is constructed from the physical zw=t open embedding
and the old marked chart's genuine open complex domain,
not supplied as part of an abstract family structure. -/
noncomputable def OriginalFixedTwoCurvePlumbing.centralExtendedNodeOpenChart_repaired :
    letI : TopologicalSpace P.ExtendedPoints := P.extendedTotalTopologyWithCores
    OpenPartialHomeomorph P.ExtendedPoints (ℂ × ℂ) := by
  letI : TopologicalSpace P.ExtendedPoints := P.extendedTotalTopologyWithCores
  letI : Nonempty P.CentralNodeLocal :=
    ⟨⟨(0,0),P.centralNodeLocal_origin⟩⟩
  let s : TopologicalSpace.Opens (ℂ × ℂ) :=
    ⟨P.centralNodeLocalSet,P.centralNodeLocalSet_isOpen⟩
  have hs : Nonempty s :=
    ⟨⟨(0,0),P.centralNodeLocal_origin⟩⟩
  let E : OpenPartialHomeomorph
      P.CentralNodeLocal P.ExtendedPoints :=
    P.centralLocalIntoExtended_isOpenEmbedding_repaired.toOpenPartialHomeomorph
      P.centralLocalIntoExtended
  exact E.symm.trans (s.openPartialHomeomorphSubtypeCoe hs)

/-- Exact SOURCE of the REAL central node partial chart,
not merely a neighborhood contained in its source. -/
theorem OriginalFixedTwoCurvePlumbing.centralExtendedNodeOpenChart_repaired_source :
    letI : TopologicalSpace P.ExtendedPoints := P.extendedTotalTopologyWithCores
    P.centralExtendedNodeOpenChart_repaired.source =
      Set.range P.centralLocalIntoExtended := by
  letI : TopologicalSpace P.ExtendedPoints := P.extendedTotalTopologyWithCores
  letI : Nonempty P.CentralNodeLocal :=
    ⟨⟨(0,0),P.centralNodeLocal_origin⟩⟩
  let s : TopologicalSpace.Opens (ℂ × ℂ) :=
    ⟨P.centralNodeLocalSet,P.centralNodeLocalSet_isOpen⟩
  have hs : Nonempty s :=
    ⟨⟨(0,0),P.centralNodeLocal_origin⟩⟩
  let E : OpenPartialHomeomorph
      P.CentralNodeLocal P.ExtendedPoints :=
    P.centralLocalIntoExtended_isOpenEmbedding_repaired.toOpenPartialHomeomorph
      P.centralLocalIntoExtended
  change (E.symm.trans
    (s.openPartialHomeomorphSubtypeCoe hs)).source =
      Set.range P.centralLocalIntoExtended
  rw [OpenPartialHomeomorph.trans_source,
    OpenPartialHomeomorph.symm_source,
    TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_source,
    Set.preimage_univ, Set.inter_univ]
  exact Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target
    P.centralLocalIntoExtended P.centralLocalIntoExtended_isOpenEmbedding_repaired

/-- The TARGET is the SAME genuine open original marked
node coordinate region Ω⊂C², including its t=0 axes. -/
theorem OriginalFixedTwoCurvePlumbing.centralExtendedNodeOpenChart_repaired_target :
    letI : TopologicalSpace P.ExtendedPoints := P.extendedTotalTopologyWithCores
    P.centralExtendedNodeOpenChart_repaired.target =
      P.centralNodeLocalSet := by
  letI : TopologicalSpace P.ExtendedPoints := P.extendedTotalTopologyWithCores
  letI : Nonempty P.CentralNodeLocal :=
    ⟨⟨(0,0),P.centralNodeLocal_origin⟩⟩
  let s : TopologicalSpace.Opens (ℂ × ℂ) :=
    ⟨P.centralNodeLocalSet,P.centralNodeLocalSet_isOpen⟩
  have hs : Nonempty s :=
    ⟨⟨(0,0),P.centralNodeLocal_origin⟩⟩
  let E : OpenPartialHomeomorph
      P.CentralNodeLocal P.ExtendedPoints :=
    P.centralLocalIntoExtended_isOpenEmbedding_repaired.toOpenPartialHomeomorph
      P.centralLocalIntoExtended
  change (E.symm.trans
    (s.openPartialHomeomorphSubtypeCoe hs)).target =
      P.centralNodeLocalSet
  have hSourceAll : E.source = Set.univ := by
    exact Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source
      P.centralLocalIntoExtended
      P.centralLocalIntoExtended_isOpenEmbedding_repaired
  rw [OpenPartialHomeomorph.trans_target,
    TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target,
    OpenPartialHomeomorph.symm_target,hSourceAll]
  simp

/-- ACTUAL ORIGINAL global smoothing-node coordinates:
every local point (z,w) of the SAME old marked chart
maps back to precisely (z,w) after physical attachment
into the unpunctured total family and the new chart. -/
theorem OriginalFixedTwoCurvePlumbing.centralExtendedNodeOpenChart_repaired_apply
    (zw : P.CentralNodeLocal) :
    letI : TopologicalSpace P.ExtendedPoints := P.extendedTotalTopologyWithCores
    P.centralExtendedNodeOpenChart_repaired
      (P.centralLocalIntoExtended zw) = zw.val := by
  letI : TopologicalSpace P.ExtendedPoints := P.extendedTotalTopologyWithCores
  letI : Nonempty P.CentralNodeLocal :=
    ⟨⟨(0,0),P.centralNodeLocal_origin⟩⟩
  let s : TopologicalSpace.Opens (ℂ × ℂ) :=
    ⟨P.centralNodeLocalSet,P.centralNodeLocalSet_isOpen⟩
  have hs : Nonempty s :=
    ⟨⟨(0,0),P.centralNodeLocal_origin⟩⟩
  let E : OpenPartialHomeomorph
      P.CentralNodeLocal P.ExtendedPoints :=
    P.centralLocalIntoExtended_isOpenEmbedding_repaired.toOpenPartialHomeomorph
      P.centralLocalIntoExtended
  change (E.symm.trans (s.openPartialHomeomorphSubtypeCoe hs))
    (P.centralLocalIntoExtended zw) = zw.val
  rw [OpenPartialHomeomorph.trans_apply,
    Topology.IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
  rfl

/-- The ORIGINAL marked central node (old plus/minus
identified point) actually LIES in the source of this
new open complex two-dimensional chart. -/
theorem OriginalFixedTwoCurvePlumbing.centralNode_mem_newChart :
    letI : TopologicalSpace P.ExtendedPoints := P.extendedTotalTopologyWithCores
    Sum.inr P.centralNode ∈
      P.centralExtendedNodeOpenChart_repaired.source := by
  letI : TopologicalSpace P.ExtendedPoints := P.extendedTotalTopologyWithCores
  rw [P.centralExtendedNodeOpenChart_repaired_source]
  refine ⟨⟨(0,0),P.centralNodeLocal_origin⟩,?_⟩
  exact P.centralLocal_origin_is_old_node

/-- The TRUE original extended complex parameter,
expressed in the newly constructed real global node
chart, equals multiplication (z,w)↦zw at EVERY
coordinate point of its whole genuine OPEN target. -/
theorem OriginalFixedTwoCurvePlumbing.extendedParameter_nodeChart_eq_mul
    (z : ℂ × ℂ)
    (hz : z ∈ P.centralExtendedNodeOpenChart_repaired.target) :
    letI : TopologicalSpace P.ExtendedPoints := P.extendedTotalTopologyWithCores
    P.extendedParameter (P.centralExtendedNodeOpenChart_repaired.symm z) =
      z.1 * z.2 := by
  letI : TopologicalSpace P.ExtendedPoints := P.extendedTotalTopologyWithCores
  let E := P.centralExtendedNodeOpenChart_repaired
  have hS : E.symm z ∈ E.source := E.map_target hz
  rw [P.centralExtendedNodeOpenChart_repaired_source] at hS
  obtain ⟨zw,hZw⟩ := hS
  have hChartValue : zw.val = z := by
    have hRight : E (E.symm z) = z := E.right_inv hz
    rw [← hZw,P.centralExtendedNodeOpenChart_repaired_apply] at hRight
    exact hRight
  calc
    P.extendedParameter (E.symm z) =
        P.extendedParameter (P.centralLocalIntoExtended zw) := by
          rw [hZw]
    _ = zw.val.1 * zw.val.2 :=
      P.centralLocalIntoExtended_parameter zw
    _ = z.1 * z.2 := by rw [hChartValue]

/-- In the ACTUAL global node chart the REAL extended
family parameter map is jointly COMPLEX ANALYTIC across
the singular t=0 FIBRE, not just on t!=0.
No separate analytic-family structure is assumed. -/
theorem OriginalFixedTwoCurvePlumbing.extendedParameter_nodeChart_analytic :
    letI : TopologicalSpace P.ExtendedPoints := P.extendedTotalTopologyWithCores
    AnalyticOnNhd ℂ
      (fun z : ℂ × ℂ =>
        P.extendedParameter
          (P.centralExtendedNodeOpenChart_repaired.symm z))
      P.centralExtendedNodeOpenChart_repaired.target := by
  letI : TopologicalSpace P.ExtendedPoints := P.extendedTotalTopologyWithCores
  let E := P.centralExtendedNodeOpenChart_repaired
  have hEq : Set.EqOn
      (fun z : ℂ × ℂ => P.extendedParameter (E.symm z))
      (fun z : ℂ × ℂ => z.1*z.2)
      E.target := by
    intro z hz
    exact P.extendedParameter_nodeChart_eq_mul z hz
  have hAnalytic :
      AnalyticOnNhd ℂ (fun z : ℂ × ℂ => z.1*z.2) E.target :=
    fun _ _ => analyticAt_fst.mul analyticAt_snd
  exact AnalyticOnNhd.congr E.open_target hAnalytic hEq

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
