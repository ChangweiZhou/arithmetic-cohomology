module

public import RequestProject.Archimedean.WentworthPlumbingOriginalJointNeckOpenEmbedding
public import RequestProject.Archimedean.WentworthPlumbingOriginalJointHolomorphicNeck
public import Mathlib.Topology.OpenPartialHomeomorph.Basic
public import Mathlib.Topology.OpenPartialHomeomorph.Composition
public import Mathlib.Topology.OpenPartialHomeomorph.Constructions

set_option autoImplicit false

/-!
# An ACTUAL relative complex TWO-DIMENSIONAL OPEN NECK CHART of the sewn family

The original parameter-dependent sewn total family was given
one genuine joint topology from the two fixed original
projective complex curves, not a disjoint union topology.

The preceding original-geometry bisection source now gives
a complete source-candidate proof that the ALREADY CONSTRUCTED
joint original map

  jointNeckPoint : JointNeckCoordinate -> TotalPoints

is an OPEN TOPOLOGICAL EMBEDDING, with true source an OPEN
subset of the original complex coordinate product ℂ×ℂ.

We now install it as a genuine Mathlib `OpenPartialHomeomorph`
   TotalPoints ⇀ ℂ×ℂ,
not as a hypothetical analytic chart passed as a premise.

At any specified true joint neck point tz, the source domain
is nonempty (it contains tz). The open embedding gives a
partial homeomorphism from the full neck subtype to the
original total sewn family. Its INVERSE is composed with
the standard open subtype inclusion into ℂ×ℂ. The result
is an actual open complex-coordinate chart on the ORIGINAL
joint family total topology.

Its source is EXACTLY the image of the already constructed
physical jointNeckPoint; on every source point it returns
the SAME true pair of original coordinates (t,z). Thus
the family parameter projection is literally the first
complex coordinate in this local chart, and the relative
reciprocal transition is jointly complex holomorphic.

The theorem does NOT assert a global complex surface
structure yet. Other points of the total family still
need the unchanged original-plus and original-minus core
charts varying jointly with t and the resulting entire
analytic atlas. The central nodal t=0 fibre is also open.

SOURCE ONLY. No Lean/lake compilation, CI or axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K]
  (σ : K →+* ℂ) {a0 : ℝ}
  (P : OriginalFixedTwoCurvePlumbing σ a0)

/-- The actual relative ORIGINAL plumbing open neck
chart on the parameter-dependent total sewn family,
constructed from the true jointNeckPoint open embedding.

The explicit `tz` is only a witness that the real open
neck-coordinate source is nonempty; all physical
coordinates and the genuine total family are unchanged. -/
noncomputable def OriginalFixedTwoCurvePlumbing.jointNeckOpenChartAt
    (tz : P.JointNeckCoordinate) :
    letI : TopologicalSpace P.TotalPoints := P.totalSewnTopology
    OpenPartialHomeomorph P.TotalPoints (ℂ × ℂ) := by
  letI : TopologicalSpace P.TotalPoints := P.totalSewnTopology
  letI : Nonempty P.JointNeckCoordinate := ⟨tz⟩
  let s : TopologicalSpace.Opens (ℂ × ℂ) :=
    ⟨P.jointNeckSet,P.jointNeckSet_isOpen⟩
  have hs : Nonempty s := ⟨⟨tz.val,tz.property⟩⟩
  let E : OpenPartialHomeomorph P.JointNeckCoordinate
      P.TotalPoints :=
    P.jointNeckPoint_isOpenEmbedding.toOpenPartialHomeomorph
      P.jointNeckPoint
  exact E.symm.trans (s.openPartialHomeomorphSubtypeCoe hs)

/-- The actual relative neck chart's source is EXACTLY
the globally open image of the genuine originally
constructed jointNeckPoint. No other total-family
point is slipped into this local chart. -/
theorem OriginalFixedTwoCurvePlumbing.jointNeckOpenChartAt_source
    (tz : P.JointNeckCoordinate) :
    letI : TopologicalSpace P.TotalPoints := P.totalSewnTopology
    (P.jointNeckOpenChartAt tz).source =
      Set.range P.jointNeckPoint := by
  letI : TopologicalSpace P.TotalPoints := P.totalSewnTopology
  letI : Nonempty P.JointNeckCoordinate := ⟨tz⟩
  let s : TopologicalSpace.Opens (ℂ × ℂ) :=
    ⟨P.jointNeckSet,P.jointNeckSet_isOpen⟩
  have hs : Nonempty s := ⟨⟨tz.val,tz.property⟩⟩
  let E : OpenPartialHomeomorph P.JointNeckCoordinate
      P.TotalPoints :=
    P.jointNeckPoint_isOpenEmbedding.toOpenPartialHomeomorph
      P.jointNeckPoint
  change (E.symm.trans
    (s.openPartialHomeomorphSubtypeCoe hs)).source =
      Set.range P.jointNeckPoint
  rw [OpenPartialHomeomorph.trans_source,
    OpenPartialHomeomorph.symm_source,
    TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_source,
    Set.preimage_univ, Set.inter_univ]
  exact Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target
    P.jointNeckPoint P.jointNeckPoint_isOpenEmbedding

/-- The actual relative joint complex neck chart returns
EXACTLY the ORIGINAL complex smoothing parameter t and
original plus-side complex neck coordinate z of every
genuine previously constructed sewn joint-neck point.
This is the direct physical-coordinate bridge to analytic
relative projection, not a free local coordinate assumption. -/
theorem OriginalFixedTwoCurvePlumbing.jointNeckOpenChartAt_apply
    (anchor w : P.JointNeckCoordinate) :
    letI : TopologicalSpace P.TotalPoints := P.totalSewnTopology
    P.jointNeckOpenChartAt anchor (P.jointNeckPoint w) = w.val := by
  letI : TopologicalSpace P.TotalPoints := P.totalSewnTopology
  letI : Nonempty P.JointNeckCoordinate := ⟨anchor⟩
  let s : TopologicalSpace.Opens (ℂ × ℂ) :=
    ⟨P.jointNeckSet,P.jointNeckSet_isOpen⟩
  have hs : Nonempty s := ⟨⟨anchor.val,anchor.property⟩⟩
  let E : OpenPartialHomeomorph P.JointNeckCoordinate
      P.TotalPoints :=
    P.jointNeckPoint_isOpenEmbedding.toOpenPartialHomeomorph
      P.jointNeckPoint
  change (E.symm.trans (s.openPartialHomeomorphSubtypeCoe hs))
      (P.jointNeckPoint w) = w.val
  rw [OpenPartialHomeomorph.trans_apply,
    Topology.IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
  rfl

/-- Every genuine physical relative neck image point is in
the ACTUAL source of the relative OPEN COMPLEX chart
on the original sewn family, regardless of the anchor
used only to witness nonempty chart domain. -/
theorem OriginalFixedTwoCurvePlumbing.jointNeckOpenChartAt_mem_source
    (anchor w : P.JointNeckCoordinate) :
    letI : TopologicalSpace P.TotalPoints := P.totalSewnTopology
    P.jointNeckPoint w ∈
      (P.jointNeckOpenChartAt anchor).source := by
  letI : TopologicalSpace P.TotalPoints := P.totalSewnTopology
  rw [P.jointNeckOpenChartAt_source]
  exact Set.mem_range_self w

/-- The already proved true relative neck chart is OPEN
both on the original sewn total family and in the
original two-complex-dimensional coordinate target. -/
theorem OriginalFixedTwoCurvePlumbing.jointNeckOpenChartAt_source_target_open
    (tz : P.JointNeckCoordinate) :
    letI : TopologicalSpace P.TotalPoints := P.totalSewnTopology
    IsOpen (P.jointNeckOpenChartAt tz).source ∧
    IsOpen (P.jointNeckOpenChartAt tz).target := by
  letI : TopologicalSpace P.TotalPoints := P.totalSewnTopology
  exact ⟨(P.jointNeckOpenChartAt tz).open_source,
    (P.jointNeckOpenChartAt tz).open_target⟩

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
