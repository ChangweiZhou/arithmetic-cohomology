module

public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralNodeToFullCoreAnalyticRepaired
public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralFullCoreSameSideAnalyticRepaired
public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralFullCoreOppositeAnalyticRepaired
public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralExtendedGlobalChartedSpaceRepaired
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs

set_option autoImplicit false

/-!
# FULL ORIGINAL UNPUNCTURED SEPARATING SMOOTHING: ℂ² COMPLEX C^ω ATLAS

The original t=0 Wentworth separating family was previously
mis-topologized using a final gluing of only old D*, central Quot
and local zw=t node Ω; that topology ignored t-variation of
the two ordinary original full compact curves outside Ω.

The current `extendedTotalTopologyWithCores` corrects that by
gluing FIVE independently constructed ORIGINAL sources:
  the real old noncentral sewn total; the original central
  two-full-curve marked Quot; the true analytic node Ω with
  t=zw; and BOTH fixed original compact projective complex
  curve exteriors over the whole complex disk INCLUDING t=0.

The preceding real original sources proved independently:
 - the original node Ω, and positive/negative whole-disk
   compact-curve exterior products, are genuinely OPEN
   EMBEDDED in this SAME corrected topology;
 - their three open images cover EVERY actual extended point,
   including every original central marked projective curve;
 - source-containing true ℂ² partial charts were constructed
   from unchanged chosen original plus/minus holomorphic curve
   coordinates (t,u) and the actual local node (z,w);
 - both old original curve chosen-chart transition families
   are holomorphic in BOTH complex variables on their TRUE
   source, with the original complex t unchanged;
 - opposite original full-curve fixed-core charts have EMPTY
   source overlap, because only original marked centers
   are identified and those are removed from both exteriors;
 - the core→node original relative transitions are exactly
   (t,u)↦(F_plus(u),t/F_plus(u)) and
   (t,u)↦(t/F_minus(u),F_minus(u)), proved jointly analytic
   on the COMPLETE sewn chart sources, including t=0;
 - reverse node→old original chosen-core transitions are
   exactly (z,w)↦(zw,G_plus(z)) or (zw,G_minus(w)),
   where G is the ALREADY proved analytic inverse old marked
   chart, again on the COMPLETE REAL source;
 - the true node-to-node chart transition is the identity.

Thus all NINE ordered real original chart-pair cases are
genuinely two-variable COMPLEX ANALYTIC in the same corrected
relative family, with no freely supplied holomorphic smoothing,
family atlas or abstract model curve in the hypothesis.

This file constructs the first source-level `IsManifold`
COMPLEX DIMENSION TWO for the FULL ORIGINAL extended t=0
Wentworth family using its actual previously constructed
`ChartedSpace (ℂ×ℂ)` and `isManifold_of_contDiffOn`.

***Certification limit***: This is UNCOMPILED Lean SOURCE ONLY.
A complex analytic total manifold does NOT by itself prove its
projection is a flat/proper holomorphic morphism, the t=0 fibre's
analytic local-ring identification, or any metric/Quillen/
bosonization assertion. Those remain subsequent independent gaps.
No Lean/lake compilation, GitHub Actions, or axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology Manifold

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K]
  (σ : K →+* ℂ) {a0 : ℝ}
  (P : OriginalFixedTwoCurvePlumbing σ a0)

local instance repairedGlobalPlusTopology :
    TopologicalSpace (ComplexRationalPoint P.plus.C σ) :=
  complexRationalPointTopology P.plus.C σ
local instance repairedGlobalMinusTopology :
    TopologicalSpace (ComplexRationalPoint P.minus.C σ) :=
  complexRationalPointTopology P.minus.C σ
local instance repairedGlobalTotalTopology :
    TopologicalSpace P.ExtendedPoints :=
  P.extendedTotalTopologyWithCores

/-- The genuine local zw=t node is ONE real original ℂ²
partial chart, so its self-transition is exactly the
complex identity on the true open overlap and thus analytic. -/
theorem OriginalFixedTwoCurvePlumbing.repairedNode_self_analytic :
    let N := P.centralExtendedNodeOpenChart_repaired
    let T := N.symm.trans N
    AnalyticOnNhd ℂ T T.source := by
  let N := P.centralExtendedNodeOpenChart_repaired
  let T := N.symm.trans N
  have hEq : Set.EqOn T (fun u : ℂ × ℂ => u) T.source := by
    intro u hu
    change N (N.symm u) = u
    exact N.right_inv hu.1
  have hModel :
      AnalyticOnNhd ℂ (fun u : ℂ × ℂ => u) T.source :=
    fun _ _ => analyticAt_id
  exact AnalyticOnNhd.congr T.open_source hModel hEq

/-- The ENTIRE true original relative chart family
(node, positive old projective curve chosen core, negative
old projective curve chosen core) has analytic coordinate
transitions in BOTH complex variables on each of the
NINE ordered ACTUAL chart-pair overlaps.

This is the complete real geometric compatibility theorem
on the FULL corrected unpunctured central family,
not the earlier legacy or only noncentral atlas. -/
theorem OriginalFixedTwoCurvePlumbing.originalExtendedRelativeChartFamily_analytic_repaired
    (e e' : OpenPartialHomeomorph P.ExtendedPoints (ℂ × ℂ))
    (he : e ∈ P.originalExtendedRelativeChartFamily_repaired)
    (he' : e' ∈ P.originalExtendedRelativeChartFamily_repaired) :
    AnalyticOnNhd ℂ (e.symm.trans e')
      (e.symm.trans e').source := by
  rcases he with ((hNode | hPlus) | hMinus)
  · have heq : e = P.centralExtendedNodeOpenChart_repaired := hNode
    subst e
    rcases he' with ((hNode' | hPlus') | hMinus')
    · have heq' : e' = P.centralExtendedNodeOpenChart_repaired := hNode'
      subst e'
      exact P.repairedNode_self_analytic
    · obtain ⟨p,rfl⟩ := hPlus'
      exact P.node_to_extendedPlusRelative_analytic_repaired p
    · obtain ⟨q,rfl⟩ := hMinus'
      exact P.node_to_extendedMinusRelative_analytic_repaired q
  · obtain ⟨p,rfl⟩ := hPlus
    rcases he' with ((hNode' | hPlus') | hMinus')
    · have heq' : e' = P.centralExtendedNodeOpenChart_repaired := hNode'
      subst e'
      exact P.extendedPlusRelative_to_node_analytic_repaired p
    · obtain ⟨q,rfl⟩ := hPlus'
      exact P.extendedPlusRelativeCharts_analytic_repaired p q
    · obtain ⟨q,rfl⟩ := hMinus'
      exact P.plusMinusRelative_analytic_repaired p q
  · obtain ⟨p,rfl⟩ := hMinus
    rcases he' with ((hNode' | hPlus') | hMinus')
    · have heq' : e' = P.centralExtendedNodeOpenChart_repaired := hNode'
      subst e'
      exact P.extendedMinusRelative_to_node_analytic_repaired p
    · obtain ⟨q,rfl⟩ := hPlus'
      exact P.minusPlusRelative_analytic_repaired p q
    · obtain ⟨q,rfl⟩ := hMinus'
      exact P.extendedMinusRelativeCharts_analytic_repaired p q

/-- THE ACTUAL CORRECTED FULL ORIGINAL t=0 WENTWORTH
SEPARATING SMOOTHING TOTAL FAMILY is a SOURCE-CANDIDATE
two-COMPLEX-dimensional C^ω manifold.

The underlying point carrier is the original t-dependent
projective-curve sewn quotient at nonzero t and the original
two-full-curve marked Quot at zero. The topology is the
CORRECTED five-original-source final gluing, and the ℂ²
charts are exactly the actual unchanged original compact
curves plus the real zw=t node. No arbitrary smoothing
or external analytic-manifold compatibility is supplied.

The global family analytic local ring, flatness, properness,
old individual fibre comparison and all original spectral
determinant/Arakelov inputs remain separately open. -/
theorem OriginalFixedTwoCurvePlumbing.originalExtendedTotal_isManifold_repaired :
    letI : ChartedSpace (ℂ × ℂ) P.ExtendedPoints :=
      P.originalExtendedChartedSpace_repaired
    IsManifold (modelWithCornersSelf ℂ (ℂ × ℂ)) ω
      P.ExtendedPoints := by
  letI : ChartedSpace (ℂ × ℂ) P.ExtendedPoints :=
    P.originalExtendedChartedSpace_repaired
  apply isManifold_of_contDiffOn
    (modelWithCornersSelf ℂ (ℂ × ℂ)) ω P.ExtendedPoints
  intro e e' he he'
  change e ∈ Set.range P.originalExtendedChartAt_repaired at he
  change e' ∈ Set.range P.originalExtendedChartAt_repaired at he'
  obtain ⟨x,hx⟩ := he
  obtain ⟨y,hy⟩ := he'
  have hAnalytic :=
    P.originalExtendedRelativeChartFamily_analytic_repaired e e'
      (hx ▸ P.originalExtendedChartAt_mem_family_repaired x)
      (hy ▸ P.originalExtendedChartAt_mem_family_repaired y)
  simpa only [modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm,
    Function.id_comp, Function.comp_id,
    Set.preimage_id, Set.range_id, Set.inter_univ]
    using hAnalytic.contDiffOn_of_completeSpace (n := ω)

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
