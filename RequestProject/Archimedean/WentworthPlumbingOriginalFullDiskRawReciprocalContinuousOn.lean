module

public import RequestProject.Archimedean.WentworthPlumbingOriginalFullDiskRawReciprocalNodeLimit
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.Constructions

set_option autoImplicit false

/-!
# THE PHYSICAL ORIGINAL EXTENDED RECIPROCAL IS JOINTLY CONTINUOUS ON ITS WHOLE WEDGE

The previous original geometric source proved the genuine shrinking
physical seam estimate |t/z|≤|z| on the actual retained wedge
  W={(t,z): |t|≤|z|²}.
It constructed the forced extended reciprocal
  R(t,z)=t/z if z!=0, R(t,0)=0
and proved its JOINT `ContinuousWithinAt` at the nontrivial
central singular input (t,z)=(0,0), by a filter-limit squeeze.

This source completes the remaining continuity cases on ALL W.
At every allowed point z=0, the wedge inequality forces t=0,
so the previous true central-node limit covers that point.
At each point z!=0, the original denominator remains
NONZERO on an OPEN neighborhood in complex two-space.
There the extended reciprocal agrees literally with ordinary
complex division, which is jointly continuous. Eventual
equality in the true neighborhood transports that continuity
to the extended expression.

Thus `ContinuousOn originalRawExtendedReciprocal W` holds
on the ENTIRE physical original wedge, without imposing an
analytic family as a condition. Combined with the real
original source-level cut wedge inequalities on BOTH
compact curves, this supplies the explicit two-variable
continuity of the actual physical reciprocal coordinate
as moving seam circles collapse at t=0.

The next mathematical leaf is to compose this proven wedge
continuity with the ACTUAL old marked charts on both
original full raw projective-curve components, check that
the resulting (z,R(t,z)) or (R(t,w),w) lies in the original
central Ω neighborhood, and prove it equals the CORRECTED
extended sewing map there. This is still distinct from
global raw sewing continuity and properness.

SOURCE ONLY. No Lean/lake compilation, CI, axiom audit or new branch.
-/

@[expose] public noncomputable section

open Set Filter TopologicalSpace
open scoped Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

/-- Outside the physical central node, the original
extended reciprocal agrees with genuine complex division
in an OPEN neighborhood of every nonzero denominator. -/
theorem originalRawExtendedReciprocal_continuousAt_of_ne
    (u : ℂ × ℂ) (hz : u.2 ≠ 0) :
    ContinuousAt originalRawExtendedReciprocal u := by
  have hOpen : IsOpen {v : ℂ × ℂ | v.2 ≠ 0} := by
    have hNZ : IsOpen ({z : ℂ | z ≠ 0}) :=
      (isClosed_singleton : IsClosed ({0} : Set ℂ)).isOpen_compl
    exact hNZ.preimage continuous_snd
  have hEvent : ∀ᶠ v : ℂ × ℂ in 𝓝 u, v.2 ≠ 0 :=
    hOpen.mem_nhds hz
  have hEq : originalRawExtendedReciprocal =ᶠ[𝓝 u]
      (fun v : ℂ × ℂ => v.1 / v.2) := by
    filter_upwards [hEvent] with v hv
    simp only [originalRawExtendedReciprocal,if_neg hv]
  have hDivision : ContinuousAt
      (fun v : ℂ × ℂ => v.1 / v.2) u :=
    continuousAt_fst.div continuousAt_snd hz
  exact hDivision.congr_of_eventuallyEq hEq

/-- MAIN uniform ORIGINAL PHYSICAL RECIPROCAL CONTINUITY:
the complex reciprocal is jointly continuous on the
ENTIRE true shrinking moving-cut wedge, not merely at
fixed nonzero t or along one chosen parameter sequence.

For denominator zero, the physical wedge forces
the original central node; continuity there was
proved by the norm domination/squeeze theorem.
For denominator nonzero, analytic complex division
gives continuity on a genuine ambient neighborhood. -/
theorem originalRawExtendedReciprocal_continuousOn_wedge :
    ContinuousOn originalRawExtendedReciprocal
      originalRawReciprocalWedge := by
  intro u hu
  by_cases hz : u.2 = 0
  · have ht : u.1 = 0 :=
      originalRawWedge_zero_denominator_forces_zero u hu hz
    have hu0 : u = ((0 : ℂ),(0 : ℂ)) :=
      Prod.ext ht hz
    rw [hu0]
    exact originalRawExtendedReciprocal_continuousWithinAt_origin
  · exact
      (originalRawExtendedReciprocal_continuousAt_of_ne u hz).continuousWithinAt

/-- The complete physically extended reciprocal graph lies
in the actual analytic equation t=z*w, including at
the original marked node, because the wedge forces t=0
where the denominator vanishes. -/
theorem originalRawExtendedReciprocal_graph
    (u : ℂ × ℂ) (hu : u ∈ originalRawReciprocalWedge) :
    u.2 * originalRawExtendedReciprocal u = u.1 :=
  originalRawWedge_product u hu

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
