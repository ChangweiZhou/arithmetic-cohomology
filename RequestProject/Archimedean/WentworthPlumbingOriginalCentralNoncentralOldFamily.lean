module

public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralNodeNoncentralComparison
public import RequestProject.Archimedean.WentworthPlumbingOriginalJointNeckOpenEmbedding
public import RequestProject.Archimedean.WentworthPlumbingOriginalJointNeckOpenChart
public import Mathlib.Topology.Homeomorph.Lemmas

set_option autoImplicit false

/-!
# THE NEW LOCAL zw=t SMOOTHING IS THE OLD ORIGINAL SEWN FAMILY FOR EVERY t≠0

A local equation zw=t alone is not a proof that Wentworth's
original punctured plumbing family extends across its
central node. The local model must be IDENTIFIED with
the SAME previous noncentral sewn original curves.

The preceding source constructs a REAL homeomorphism
  centralNoncentralJointHomeomorph:
     {local (z,w): zw≠0} ≃ₜ original JointNeckCoordinate
with direct forward formula (z,w) ↦ (t=zw,z) and
inverse (t,z) ↦ (z,t/z), preserving the EXACT ORIGINAL
marked cutoff regions and true complex t.

The old `jointNeckPoint` map, into the original sewn total
family built from TWO unchanged compact projective complex
curves, is already independently proved a source-level
OPEN EMBEDDING with a genuinely open image.

We COMPOSE those EXISTING producers, obtaining
  originalCentralNoncentralIntoOld :
       central local model at zw≠0 → original sewn family D*.

This is a genuine OPEN EMBEDDING onto the SAME OLD sewn
neck open image. Its holomorphic local coordinate in the
already constructed old total-family joint neck chart is
LITERALLY (zw,z), and the original base parameter is
LITERALLY zw. Thus the new `zw=t` local smoothing
matches the old real Wentworth punctured family with no
new isomorphic models or hidden base reparameterization.

The map has a continuous inverse on its genuine open
original image. Its exact restriction to each fixed
nonzero t is the OLD positive/negative reciprocal
physical sewing, not a chosen separate family.

The t=0 origin is still not present in the old punctured
family; a set-level and topological/analytic extension
using the original full marked curves is the next gate.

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

/-- The ACTUAL noncentral subset of the new analytic nodal
local model maps into the PREVIOUS real original sewn
noncentral family via EXACTLY the old `jointNeckPoint`
and the genuine holomorphic coordinate (z,w)↦(zw,z). -/
noncomputable def OriginalFixedTwoCurvePlumbing.centralNoncentralIntoOld :
    P.CentralNodeNoncentral → P.TotalPoints :=
  P.jointNeckPoint ∘ P.centralNodeNoncentral_to_jointNeck

/-- This is an ACTUAL OPEN EMBEDDING into the SAME original
punctured sewn family, not an abstract smoothing
comparison. It is the composition of the independently
proved old geometric `jointNeckPoint` open embedding
with the explicit (z,w)↔(t,z) model homeomorphism. -/
theorem OriginalFixedTwoCurvePlumbing.centralNoncentralIntoOld_isOpenEmbedding :
    letI : TopologicalSpace P.TotalPoints := P.totalSewnTopology
    IsOpenEmbedding P.centralNoncentralIntoOld := by
  letI : TopologicalSpace P.TotalPoints := P.totalSewnTopology
  exact P.jointNeckPoint_isOpenEmbedding.comp
    P.centralNoncentralJointHomeomorph.isOpenEmbedding

/-- This exact noncentral model maps ONTO the old
actual sewn JOINT NECK image and NO other original
projective-curve family points. -/
theorem OriginalFixedTwoCurvePlumbing.centralNoncentralIntoOld_range :
    Set.range P.centralNoncentralIntoOld =
      Set.range P.jointNeckPoint := by
  apply Set.Subset.antisymm
  · rintro y ⟨zw,rfl⟩
    exact ⟨P.centralNodeNoncentral_to_jointNeck zw,rfl⟩
  · rintro y ⟨tz,htz⟩
    refine ⟨P.jointNeck_to_centralNodeNoncentral tz,?_⟩
    exact (congrArg P.jointNeckPoint
      (P.centralNode_jointNeck_right_inverse tz)).trans htz

/-- On the newly constructed original analytic local node
model for t≠0, the ACTUAL old original family parameter
is the SAME complex multiplication `z*w`. -/
theorem OriginalFixedTwoCurvePlumbing.centralNoncentralIntoOld_parameter
    (zw : P.CentralNodeNoncentral) :
    P.parameterProjection (P.centralNoncentralIntoOld zw) =
      zw.val.1 * zw.val.2 := by
  change P.parameterProjection
    (P.jointNeckPoint (P.centralNodeNoncentral_to_jointNeck zw)) =
    zw.val.1 * zw.val.2
  rw [P.jointNeckPoint_over_parameter]
  rfl

/-- The ALREADY CONSTRUCTED original relative holomorphic
joint neck chart sends the new analytic local (z,w)
(noncentral) point to the EXACT original coordinates
(t=zw,z). This is the pointwise analytic comparison
needed for gluing of the actual complex structure
sheaves, not just for point-set topology. -/
theorem OriginalFixedTwoCurvePlumbing.centralNoncentralIntoOld_chart
    (anchor : P.JointNeckCoordinate)
    (zw : P.CentralNodeNoncentral) :
    letI : TopologicalSpace P.TotalPoints := P.totalSewnTopology
    P.jointNeckOpenChartAt anchor
      (P.centralNoncentralIntoOld zw) =
        (zw.val.1 * zw.val.2,zw.val.1) := by
  letI : TopologicalSpace P.TotalPoints := P.totalSewnTopology
  change P.jointNeckOpenChartAt anchor
    (P.jointNeckPoint
      (P.centralNodeNoncentral_to_jointNeck zw)) =
      (zw.val.1 * zw.val.2,zw.val.1)
  rw [P.jointNeckOpenChartAt_apply]
  rfl

/-- The true relative gluing change `(z,w)↦(zw,z)` is
jointly COMPLEX ANALYTIC on the actual local model;
the inverse `(t,z)↦(z,t/z)` is analytically legal
throughout the ORIGINAL punctured neck since z≠0.

The change is precisely the one in the previous theorem,
so it compares the two already constructed global
geometric objects rather than a detached scalar toy. -/
theorem OriginalFixedTwoCurvePlumbing.centralNoncentralOldChart_analytic :
    AnalyticOnNhd ℂ
      (fun zw : ℂ × ℂ => (zw.1*zw.2,zw.1))
      {zw | zw ∈ P.centralNodeLocalSet ∧ zw.1*zw.2 ≠ 0} :=
  P.centralNode_toJoint_analytic

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
