module

public import RequestProject.Archimedean.WentworthPlumbingOriginalFullDiskRawReciprocalBound
public import Mathlib.Analysis.Normed.Group.ZeroAtInfty
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.ContinuousOn

set_option autoImplicit false

/-!
# THE UNIFORMLY CONTROLLED PLUMBING RECIPROCAL IS CONTINUOUS AT THE CENTRAL NODE

The full original raw moving-cut family has a quantitative
shrinking physical seam inequality: on a retained original
positive marked coordinate z,
  ||t|| ≤ ||z||²,
and on a retained original negative marked coordinate w,
  ||t|| ≤ ||w||².
This is a consequence of the TRUE original balanced cut
r(t)=sqrt(||t||), not an abstract assumption on an annulus.

The mathematical obstruction to continuity of the physical
raw sewing map at the original marked node is the apparent
singularity of t/z or t/w as their denominator approaches zero.

On the REAL PHYSICAL wedge
  W = {(t,z)∈ℂ² : ||t||≤||z||²}
define the reciprocal coordinate by
  R(t,z) = t/z  if z!=0,
         = 0    if z=0.
The wedge inequality forces t=0 whenever z=0. Thus this
extension is geometrically canonical and agrees with the
original plumbing law wherever t≠0.

More importantly on W one has a UNIFORM estimate
  ||R(t,z)|| ≤ ||z||.
The original coordinate z tends to zero as (t,z) tends
to (0,0) WITHIN W. By the squeeze theorem for real
filters and the norm criterion for convergence in ℂ,
R tends to zero at the central node. This proves
`ContinuousWithinAt R W (0,0)`, not merely pointwise
convergence along one radial path.

The same theorem applies to the original negative curve
with w in place of z, since its wedge inequality is
identical. Away from denominator zero ordinary complex
division is analytic.

This precisely isolates and repairs the potential
blow-up in the shrinking original physical reciprocal
coordinate. A later file must transport this within-wedge
continuity through the actual ORIGINAL marked chart maps
of the full raw projective-curve sources to the corrected
extended total family; it is not assumed here.

SOURCE ONLY. No Lean compilation/lake, CI, new branch, or axiom audit.
-/

@[expose] public noncomputable section

open Set Filter TopologicalSpace
open scoped Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

/-- The exact physical retained-wedge inequality in
complex two-coordinate space, valid for BOTH original
compact curves' marked neighborhoods at every t including zero. -/
def originalRawReciprocalWedge : Set (ℂ × ℂ) :=
  {u | ‖u.1‖ ≤ ‖u.2‖ ^ 2}

/-- Physically forced continuation of the complex reciprocal
plumbing coordinate to the genuine original marked central node.
The value at denominator zero is necessarily zero on the wedge. -/
noncomputable def originalRawExtendedReciprocal (u : ℂ × ℂ) : ℂ :=
  if u.2 = 0 then 0 else u.1 / u.2

/-- At the center of the actual two-variable physical wedge
the extended plumbing reciprocal vanishes. -/
theorem originalRawExtendedReciprocal_origin :
    originalRawExtendedReciprocal (0,0) = 0 := by
  simp [originalRawExtendedReciprocal]

/-- Every pair on the physical wedge with denominator zero
also has numerator zero, so the new extension is compatible
with the true equation t=z*w even at the central node. -/
theorem originalRawWedge_zero_denominator_forces_zero
    (u : ℂ × ℂ) (hu : u ∈ originalRawReciprocalWedge)
    (hz : u.2 = 0) :
    u.1 = 0 := by
  have h := hu
  change ‖u.1‖ ≤ ‖u.2‖ ^ 2 at h
  rw [hz,norm_zero,zero_pow (by norm_num : 2 ≠ 0)] at h
  exact norm_eq_zero.mp (le_antisymm h (norm_nonneg _))

/-- The extended reciprocal satisfies the ACTUAL plumbing
equation `z * R(t,z) = t` on the ENTIRE physical retained
wedge, INCLUDING the two-variable origin. -/
theorem originalRawWedge_product
    (u : ℂ × ℂ) (hu : u ∈ originalRawReciprocalWedge) :
    u.2 * originalRawExtendedReciprocal u = u.1 := by
  by_cases hz : u.2 = 0
  · have ht := originalRawWedge_zero_denominator_forces_zero u hu hz
    simp [originalRawExtendedReciprocal,hz,ht]
  · rw [originalRawExtendedReciprocal,if_neg hz,mul_comm]
    exact div_mul_cancel₀ u.1 hz

/-- THE essential physical uniform shrinking-seam estimate:
||R(t,z)||≤||z|| on all retained original raw points.
This rules out the otherwise uncontrolled pole t/z at
(t,z)=(0,0) in exactly the true original geometric domain. -/
theorem originalRawExtendedReciprocal_norm_le
    (u : ℂ × ℂ) (hu : u ∈ originalRawReciprocalWedge) :
    ‖originalRawExtendedReciprocal u‖ ≤ ‖u.2‖ := by
  by_cases hz : u.2 = 0
  · simp [originalRawExtendedReciprocal,hz]
  · have hPos : 0 < ‖u.2‖ := norm_pos_iff.mpr hz
    have hSq : ‖u.1‖ ≤ ‖u.2‖ ^ 2 := hu
    rw [originalRawExtendedReciprocal,if_neg hz,norm_div]
    exact (div_le_iff₀ hPos).mpr (by
      simpa only [pow_two] using hSq)

/-- MAIN LOCAL NODE-LIMIT ENDPOINT:
the original geometrically extended complex reciprocal is
CONTINUOUS WITHIN the full physical cut wedge at (t,z)=(0,0).

This is a genuine filter-level joint continuity statement,
not a fixed-t calculation or a radial/sequential heuristic.
It follows from the physical norm domination by ||z|| and
the continuity of the original second complex coordinate. -/
theorem originalRawExtendedReciprocal_continuousWithinAt_origin :
    ContinuousWithinAt originalRawExtendedReciprocal
      originalRawReciprocalWedge (0,0) := by
  have hZ : Tendsto
      (fun u : ℂ × ℂ => ‖u.2‖)
      (𝓝[originalRawReciprocalWedge] (0,0))
      (𝓝 (0 : ℝ)) := by
    have hc : Continuous (fun u : ℂ × ℂ => ‖u.2‖) :=
      continuous_norm.comp continuous_snd
    have ht := hc.continuousAt.tendsto
    exact ht.mono_left nhdsWithin_le_nhds
  have hLe : ∀ᶠ u : ℂ × ℂ in
      𝓝[originalRawReciprocalWedge] (0,0),
      ‖originalRawExtendedReciprocal u‖ ≤ ‖u.2‖ := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact originalRawExtendedReciprocal_norm_le u hu
  have hNorm : Tendsto
      (fun u : ℂ × ℂ => ‖originalRawExtendedReciprocal u‖)
      (𝓝[originalRawReciprocalWedge] (0,0))
      (𝓝 (0 : ℝ)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds hZ
      (fun u => norm_nonneg _) hLe
  change Tendsto originalRawExtendedReciprocal
    (𝓝[originalRawReciprocalWedge] (0,0))
    (𝓝 (0 : ℂ))
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact hNorm

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
