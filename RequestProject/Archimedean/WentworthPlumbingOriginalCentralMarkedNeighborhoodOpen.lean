module

public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralExtendedLocalInjective
public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralAxesMarkedAttachment
public import Mathlib.Topology.OpenPartialHomeomorph.Basic

set_option autoImplicit false

/-!
# THE ORIGINAL MARKED DISK NEIGHBORHOOD OF THE CENTRAL NODE IS OPEN

The local node model zw=t has now been attached, injectively
at the source level, to ONE extended point carrier containing
the same old noncentral original sewn family and the old
central full-curve marked-point Quot. The topology is
the genuine final gluing topology of those source spaces.

The next geometric question is whether this local model
really gives a NEIGHBORHOOD of the central node; continuity
and injectivity of a map do NOT imply open image.

This module establishes the genuine CENTRAL part of that
openness using the SAME original compact-curve marked charts.

Let U_plus be the image under the ORIGINAL marked plus
inverse chart of its open coordinate disk |z|<exp(b_plus).
Define U_minus analogously on the unchanged original
negative compact curve with |w|<exp(b_minus).
These are genuinely OPEN in the ORIGINAL projective
complex-curve point topologies, because the two disks
are contained in the ORIGINAL actual chart targets.

Their images in the central original marked-point Quot
have union U0. We prove the PREIMAGE of U0 under the
central quotient map is EXACTLY the original disjoint
sum of U_plus and U_minus. This uses the independently
proved exact original central cross-equivalence:
the ONLY two opposite-curve points identified are their
original marked centers, and those centers belong
to BOTH of the chosen disks.

Therefore U0 is OPEN in the true previous original
central compact Hausdorff quotient topology. It is
precisely the original marked-node neighborhood needed
for the local zw=t smoothing chart, rather than an
assumed open chart on an abstract nodal curve.

The same source explicitly identifies each central
node branch disk with its ORIGINAL old projective
complex-curve image, and confirms that their only
common point is the true central node.

This is a rigorous ORIGINAL-GEOMETRY central-open-
neighborhood producer. The full extended
`centralLocalIntoExtended` open-map and analytic
structure sheaf conditions remain next.

SOURCE ONLY. No Lean compilation, CI, or axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K]
  (σ : K →+* ℂ) {a0 : ℝ}
  (P : OriginalFixedTwoCurvePlumbing σ a0)

local instance centralDiskPlusTopology :
    TopologicalSpace (ComplexRationalPoint P.plus.C σ) :=
  complexRationalPointTopology P.plus.C σ
local instance centralDiskMinusTopology :
    TopologicalSpace (ComplexRationalPoint P.minus.C σ) :=
  complexRationalPointTopology P.minus.C σ

/-- The ACTUAL open marked coordinate disk in the full
unchanged original POSITIVE projective complex curve. -/
def OriginalFixedTwoCurvePlumbing.centralPlusMarkedDisk :
    Set (ComplexRationalPoint P.plus.C σ) :=
  P.plus.originalChart.symm ''
    Metric.ball (0 : ℂ) (Real.exp P.plus.b)

/-- The second actual old marked-coordinate disk,
from the FULL original NEGATIVE compact curve. -/
def OriginalFixedTwoCurvePlumbing.centralMinusMarkedDisk :
    Set (ComplexRationalPoint P.minus.C σ) :=
  P.minus.originalChart.symm ''
    Metric.ball (0 : ℂ) (Real.exp P.minus.b)

/-- The ORIGINAL positive marked disk is OPEN in the
existing projective complex-curve topology. -/
theorem OriginalFixedTwoCurvePlumbing.centralPlusMarkedDisk_isOpen :
    IsOpen P.centralPlusMarkedDisk := by
  have hTarget :
      Metric.ball (0 : ℂ) (Real.exp P.plus.b) ⊆
        P.plus.originalChart.target :=
    Metric.ball_subset_closedBall.trans P.plus.hB
  exact P.plus.originalChart.isOpen_image_symm_of_subset_target
    Metric.isOpen_ball hTarget

/-- The original negative marked disk is independently
OPEN in its OWN genuine complex-curve topology. -/
theorem OriginalFixedTwoCurvePlumbing.centralMinusMarkedDisk_isOpen :
    IsOpen P.centralMinusMarkedDisk := by
  have hTarget :
      Metric.ball (0 : ℂ) (Real.exp P.minus.b) ⊆
        P.minus.originalChart.target :=
    Metric.ball_subset_closedBall.trans P.minus.hB
  exact P.minus.originalChart.isOpen_image_symm_of_subset_target
    Metric.isOpen_ball hTarget

/-- The OLD actual positive marked point is in the
original positive open marked disk via its true inverse
coordinate zero. -/
theorem OriginalFixedTwoCurvePlumbing.centralPlus_center_in_disk :
    P.plus.j.center ∈ P.centralPlusMarkedDisk := by
  refine ⟨0,?_,?_⟩
  · change ‖(0 : ℂ)‖ < Real.exp P.plus.b
    simpa using Real.exp_pos P.plus.b
  · exact P.originalPlusMarked_symm_zero.symm

/-- The old negative marked point is likewise in its
actual original complex-coordinate disk. -/
theorem OriginalFixedTwoCurvePlumbing.centralMinus_center_in_disk :
    P.minus.j.center ∈ P.centralMinusMarkedDisk := by
  refine ⟨0,?_,?_⟩
  · change ‖(0 : ℂ)‖ < Real.exp P.minus.b
    simpa using Real.exp_pos P.minus.b
  · exact P.originalMinusMarked_symm_zero.symm

/-- Actual CENTRAL marked-node neighborhood: take the
union of the two original marked complex-coordinate
disk images inside the existing true central Quot. -/
def OriginalFixedTwoCurvePlumbing.centralMarkedNodeNeighborhood :
    Set P.CentralPoints :=
  (P.centralPlus '' P.centralPlusMarkedDisk) ∪
    (P.centralMinus '' P.centralMinusMarkedDisk)

/-- EXACT true original-curve central-node quotient
preimage: a positive original point belongs to the
central marked-node neighborhood IFF it lies in its
own unchanged original positive marked disk. Cross-
component possible membership forces the original
positive marked center, which is already in that disk. -/
theorem OriginalFixedTwoCurvePlumbing.centralMarkedNodeNeighborhood_plus_iff
    (p : ComplexRationalPoint P.plus.C σ) :
    P.centralPlus p ∈ P.centralMarkedNodeNeighborhood ↔
      p ∈ P.centralPlusMarkedDisk := by
  constructor
  · rintro (⟨q,hq,hEq⟩ | ⟨q,hq,hEq⟩)
    · have hqp : q = p := P.centralPlus_injective hEq
      simpa only [hqp] using hq
    · have hCross :=
        (P.central_cross_iff p q).mp hEq.symm
      rw [hCross.1]
      exact P.centralPlus_center_in_disk
  · intro hp
    exact Or.inl ⟨p,hp,rfl⟩

/-- EXACT inverse-image description for the second ORIGINAL
marked curve. The same uniquely identified two marked
centers ensure no missing cross-branch neighborhood point. -/
theorem OriginalFixedTwoCurvePlumbing.centralMarkedNodeNeighborhood_minus_iff
    (q : ComplexRationalPoint P.minus.C σ) :
    P.centralMinus q ∈ P.centralMarkedNodeNeighborhood ↔
      q ∈ P.centralMinusMarkedDisk := by
  constructor
  · rintro (⟨p,hp,hEq⟩ | ⟨p,hp,hEq⟩)
    · have hCross :=
        (P.central_cross_iff p q).mp hEq
      rw [hCross.2]
      exact P.centralMinus_center_in_disk
    · have hpq : p = q := P.centralMinus_injective hEq
      simpa only [hpq] using hp
  · intro hq
    exact Or.inr ⟨q,hq,rfl⟩

/-- MAIN CENTRAL ORIGINAL TOPOLOGICAL NEIGHBORHOOD:
the union of the two genuine ORIGINAL marked open disks
is OPEN in the EXISTING central primitive marked-point
quotient topology. Not all quotient images of open
sets are open; the exact preimage/saturation is proved
above, including the unique common node center. -/
theorem OriginalFixedTwoCurvePlumbing.centralMarkedNodeNeighborhood_isOpen :
    letI : TopologicalSpace P.CentralPoints := P.centralTopology
    IsOpen P.centralMarkedNodeNeighborhood := by
  letI : TopologicalSpace P.CentralPoints := P.centralTopology
  apply (isOpen_coinduced).mpr
  rw [isOpen_sum_iff]
  constructor
  · have hEq :
        (fun p : ComplexRationalPoint P.plus.C σ =>
          P.centralPlus p) ⁻¹' P.centralMarkedNodeNeighborhood =
        P.centralPlusMarkedDisk := by
      ext p
      exact P.centralMarkedNodeNeighborhood_plus_iff p
    change IsOpen
      ((fun p : ComplexRationalPoint P.plus.C σ =>
        P.centralPlus p) ⁻¹' P.centralMarkedNodeNeighborhood)
    rw [hEq]
    exact P.centralPlusMarkedDisk_isOpen
  · have hEq :
        (fun q : ComplexRationalPoint P.minus.C σ =>
          P.centralMinus q) ⁻¹' P.centralMarkedNodeNeighborhood =
        P.centralMinusMarkedDisk := by
      ext q
      exact P.centralMarkedNodeNeighborhood_minus_iff q
    change IsOpen
      ((fun q : ComplexRationalPoint P.minus.C σ =>
        P.centralMinus q) ⁻¹' P.centralMarkedNodeNeighborhood)
    rw [hEq]
    exact P.centralMinusMarkedDisk_isOpen

/-- The ACTUAL central marked-node point itself lies
in the proved open marked-node neighborhood, from
the original positive coordinate zero. -/
theorem OriginalFixedTwoCurvePlumbing.centralNode_mem_neighborhood :
    P.centralNode ∈ P.centralMarkedNodeNeighborhood :=
  Or.inl ⟨P.plus.j.center,
    P.centralPlus_center_in_disk,rfl⟩

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
