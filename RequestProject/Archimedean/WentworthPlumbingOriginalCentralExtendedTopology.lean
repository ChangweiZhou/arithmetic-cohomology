module

public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralExtendedCarrier
public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralNodeAnalyticLocal
public import Mathlib.Topology.Constructions.SumProd
public import Mathlib.Topology.Constructions

set_option autoImplicit false

/-!
# A SINGLE TOTAL TOPOLOGY ON THE ORIGINAL SEWN FAMILY INCLUDING ITS t=0 NODE

The preceding source supplied the FIRST actual set-level central
extension of Wentworth's original separating smoothing:
  ExtendedPoints =
      (old ORIGINAL noncentral sewn total family)
        ⊕ (old TWO FULL original marked curves' central node Quot).

Its node-local attachment is the explicit physical
(z,w) ↦ global-original-point map, with:
- t=zw≠0: the SAME old original joint-neck point (t,z);
- w=0, t=0: the unchanged original marked-plus branch at z;
- z=0, t=0: the unchanged original marked-minus branch at w.

The next issue is topological and NONTRIVIAL: the old family
was only topologized over t≠0, and the central Quot by itself
has only its own separate topology. Their DISJOINT SUM topology
is WRONG for a degeneration: in it, noncentral neck points
cannot converge to the central node.

We now construct the correct candidate TOTAL topology by
FINAL GLUING the genuine old noncentral sewn family topology,
the genuine central original marked-point Quot topology, AND
the local analytic node `zw=t` coordinate topology on ONE
shared extended point carrier.

Take the sum of all three REAL previously constructed
topological carriers:
  oldTotal ⊔ centralQuot ⊔ localNode(zw=t).
Map that sum onto the extended total point carrier by
the literal natural inclusions on the first two components
and the previously constructed SAME-GEOMETRY node attachment
on the third. This map is SURJECTIVE, since the first two
components exhaust the extended point set.

Give the extended total carrier the FINAL quotient topology
along this EXACT physical gluing map. It is not the disjoint
topology of unrelated fibres.

This produces an ACTUAL single topology over t=0. The
three real inclusion/attachment maps are CONTINUOUS by
the universal coinduced topology construction, and the
extended complex parameter map remains CONTINUOUS because
on the old family it is the original continuous parameter,
on the central Quot it is 0, and on the local analytic
node it is the continuous holomorphic function zw.

**THIS IS NOT YET A HOLomorphic analytic space**:
prove local-node attachment is an OPEN EMBEDDING and
the old core/central branch overlaps are open and analytic
in the new total topology. Then derive Hausdorffness and
properness ACROSS zero, relative flatness and the analytic
structure sheaf from the true local equation. This file
does not silently infer those conclusions from coinduction.

SOURCE ONLY, no Lean/lake compilation, CI or axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K]
  (σ : K →+* ℂ) {a0 : ℝ}
  (P : OriginalFixedTwoCurvePlumbing σ a0)

local instance centralExtendedOldTopology :
    TopologicalSpace P.TotalPoints := P.totalSewnTopology
local instance centralExtendedCentralTopology :
    TopologicalSpace P.CentralPoints := P.centralTopology

/-- The ACTUAL three ingredients of the original total
degeneration before taking the final gluing topology:
real old t!=0 family, real central two-curve point Quot,
and TRUE local analytic node zw=t including both. -/
abbrev OriginalFixedTwoCurvePlumbing.ExtendedRaw :=
  P.TotalPoints ⊕ (P.CentralPoints ⊕ P.CentralNodeLocal)

/-- The three REAL original geometric carriers map to
ONE extended space by the OLD inclusions and the ACTUAL
coordinate-local node attachment constructed earlier. -/
noncomputable def OriginalFixedTwoCurvePlumbing.extendedRawProjection :
    P.ExtendedRaw → P.ExtendedPoints
  | .inl x => P.oldIntoExtended x
  | .inr (.inl x) => P.centralIntoExtended x
  | .inr (.inr zw) => P.centralLocalIntoExtended zw

/-- This is the NON-DISJOINT topology on the REAL original
three-piece raw family, retaining their EXISTING point
topologies without reselecting smooth curves or coordinates. -/
noncomputable def OriginalFixedTwoCurvePlumbing.extendedRawTopology :
    TopologicalSpace P.ExtendedRaw := inferInstance

/-- The genuine ORIGINAL total candidate topology INCLUDING
t=0 is FINAL for the map from old noncentral family,
central old compact-curve node Quot, and its new literal
analytic local smoothing chart zw=t.

This prevents treating the degenerate central curve as
an isolated disconnected component of the total family. -/
noncomputable def OriginalFixedTwoCurvePlumbing.extendedTotalTopology :
    TopologicalSpace P.ExtendedPoints :=
  TopologicalSpace.coinduced P.extendedRawProjection
    P.extendedRawTopology

/-- Every point in the original extended total family
is ACTUALLY represented in the raw gluing map by either
its old noncentral original sewn point or its old
central full-curve marked-node point. The local chart
contributes the REQUIRED topology but no fake points. -/
theorem OriginalFixedTwoCurvePlumbing.extendedRawProjection_surjective :
    Function.Surjective P.extendedRawProjection := by
  intro y
  cases y with
  | inl x => exact ⟨Sum.inl x,rfl⟩
  | inr x => exact ⟨Sum.inr (Sum.inl x),rfl⟩

/-- The literal REAL original three-piece gluing
projection is CONTINUOUS in the genuine final topology,
by construction rather than an assumed seam homeomorphism. -/
theorem OriginalFixedTwoCurvePlumbing.extendedRawProjection_continuous :
    letI : TopologicalSpace P.ExtendedRaw := P.extendedRawTopology
    letI : TopologicalSpace P.ExtendedPoints := P.extendedTotalTopology
    Continuous P.extendedRawProjection := by
  letI : TopologicalSpace P.ExtendedRaw := P.extendedRawTopology
  letI : TopologicalSpace P.ExtendedPoints := P.extendedTotalTopology
  exact continuous_coinduced_rng

/-- The OLD exact original t!=0 total family inclusion
into the extended family is CONTINUOUS: the actual raw
map restricts to this inclusion on its first summand. -/
theorem OriginalFixedTwoCurvePlumbing.oldIntoExtended_continuous :
    letI : TopologicalSpace P.ExtendedPoints := P.extendedTotalTopology
    Continuous P.oldIntoExtended := by
  letI : TopologicalSpace P.ExtendedRaw := P.extendedRawTopology
  letI : TopologicalSpace P.ExtendedPoints := P.extendedTotalTopology
  exact P.extendedRawProjection_continuous.comp continuous_inl

/-- The original central marked two-curve Quot embeds
CONTINUOUSLY as the REAL t=0 point carrier, using its
previously constructed compact Hausdorff topology. -/
theorem OriginalFixedTwoCurvePlumbing.centralIntoExtended_continuous :
    letI : TopologicalSpace P.ExtendedPoints := P.extendedTotalTopology
    Continuous P.centralIntoExtended := by
  letI : TopologicalSpace P.ExtendedRaw := P.extendedRawTopology
  letI : TopologicalSpace P.ExtendedPoints := P.extendedTotalTopology
  exact P.extendedRawProjection_continuous.comp
    (continuous_inr.comp continuous_inl)

/-- The FULL actual local analytic node coordinate
surface attaches CONTINUOUSLY to the SAME unpunctured
extended original sewn total-family topology. This
does not yet prove openness of its image or inverse
continuity, which are independent topological gates. -/
theorem OriginalFixedTwoCurvePlumbing.centralLocalIntoExtended_continuous :
    letI : TopologicalSpace P.ExtendedPoints := P.extendedTotalTopology
    Continuous P.centralLocalIntoExtended := by
  letI : TopologicalSpace P.ExtendedRaw := P.extendedRawTopology
  letI : TopologicalSpace P.ExtendedPoints := P.extendedTotalTopology
  exact P.extendedRawProjection_continuous.comp
    (continuous_inr.comp continuous_inr)

/-- The ORIGINAL holomorphic node-local parameter
(z,w)↦zw is continuous even AT the central singular
fibre, since the total local chart is open in ℂ². -/
theorem OriginalFixedTwoCurvePlumbing.centralNodeParameter_continuous :
    Continuous P.centralNodeParameter := by
  have hZ : Continuous (fun zw : P.CentralNodeLocal => zw.val.1) :=
    continuous_fst.comp continuous_subtype_val
  have hW : Continuous (fun zw : P.CentralNodeLocal => zw.val.2) :=
    continuous_snd.comp continuous_subtype_val
  exact hZ.mul hW

/-- MAIN first unpunctured-family continuity theorem:
the exact ORIGINAL extended family parameter, with t on
the old family and t=0 on the old two-marked-curve
central quotient, is CONTINUOUS for the true FINAL
gluing topology generated by the genuine analytic zw=t
model. No discontinuous disjoint-fibre topology is used. -/
theorem OriginalFixedTwoCurvePlumbing.extendedParameter_continuous :
    letI : TopologicalSpace P.ExtendedPoints := P.extendedTotalTopology
    Continuous P.extendedParameter := by
  letI : TopologicalSpace P.ExtendedRaw := P.extendedRawTopology
  letI : TopologicalSpace P.ExtendedPoints := P.extendedTotalTopology
  have hOld : Continuous P.parameterProjection :=
    P.parameterProjection_continuous
  have hCentral : Continuous
      (fun _ : P.CentralPoints => (0 : ℂ)) :=
    continuous_const
  have hLocal : Continuous P.centralNodeParameter :=
    P.centralNodeParameter_continuous
  have hRaw :
      Continuous
        (P.extendedParameter ∘ P.extendedRawProjection) := by
    change Continuous
      (Sum.elim P.parameterProjection
        (Sum.elim (fun _ : P.CentralPoints => (0 : ℂ))
          P.centralNodeParameter))
    exact hOld.sum_elim (hCentral.sum_elim hLocal)
  exact (continuous_coinduced_dom).mpr hRaw

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
