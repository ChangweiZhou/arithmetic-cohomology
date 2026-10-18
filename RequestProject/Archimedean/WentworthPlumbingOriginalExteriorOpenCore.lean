module

public import RequestProject.Archimedean.WentworthPlumbingOriginalOpenCoreNeckCover
public import RequestProject.Archimedean.ComplexFibreCompact
public import RequestProject.Archimedean.ComplexFibreHausdorff
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.OpenPartialHomeomorph.Basic

set_option autoImplicit false

/-!
# ACTUAL ORIGINAL holomorphic curve exterior cores are open in their own surfaces

The source-level sewn quotient now has an actual OPEN neck chart
and a three-way OPEN cover by the plus core, minus core and neck.

The remaining atlas inputs must be the UNCHANGED ORIGINAL
complex-fibre charts on the two curves away from the seam.
They cannot be constructed by asserting the closed cut
surfaces themselves are open in the original compact curves:
the physical seam is their BOUNDARY.

For each original compact exterior cap, define its genuine
OPEN EXTERIOR as the complement, in the actual complex-fibre
point topology, of the inverse-chart image of the CLOSED
Euclidean disk of physical radius exp(a).

That closed-disk image is COMPACT because:
  - the Euclidean closed ball is compact;
  - the original disk lies in the target of the ORIGINAL
    marked holomorphic open partial homeomorphism;
  - that original inverse chart is continuous on its target.
It is CLOSED by the repo's independent original projective
complex-fibre Hausdorff theorem.

The complement is therefore OPEN on the ORIGINAL compact
complex curve, is contained in the previously constructed
cut surface, and contains NONE of the actual physical
seam points. These open exterior cores support unchanged
original complex-analytic charts, rather than arbitrary
new atlas data on a detached glued space.

The transport of ALL original core charts into the sewn
quotient's plusCore and minusCore is the next geometric
construction, distinct from this proved original-core input.

SOURCE ONLY, no Lean/lake compilation, CI or axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)
variable {a : ℝ} (cap : OriginalCompactExteriorCap σ a)

local instance originalExteriorCorePointTopology :
    TopologicalSpace (ComplexRationalPoint cap.C σ) :=
  complexRationalPointTopology cap.C σ

/-- ACTUAL original marked-curve inverse-chart image of the
CLOSED physical coordinate disk. This set includes the real
seam and must be REMOVED to obtain the surviving OPEN core. -/
def OriginalCompactExteriorCap.originalClosedDisk :
    Set (ComplexRationalPoint cap.C σ) :=
  cap.originalChart.symm ''
    Metric.closedBall (0 : ℂ) (Real.exp a)

/-- The original coordinate closed disk is a COMPACT subset
of the genuine original projective complex-fibre point space,
with no abstract compactness hypothesis on a model disk map. -/
theorem OriginalCompactExteriorCap.originalClosedDisk_isCompact :
    IsCompact cap.originalClosedDisk := by
  have hBall : IsCompact (Metric.closedBall (0 : ℂ) (Real.exp a)) :=
    isCompact_closedBall _ _
  exact hBall.image_of_continuousOn
    (cap.originalChart.symm.continuousOn.mono
      cap.closedDisk_subset_chart)

/-- By already proved original algebraic-projective complex
fibre Hausdorffness, the original marked closed-disk image
is a CLOSED subset of the original compact Riemann surface. -/
theorem OriginalCompactExteriorCap.originalClosedDisk_isClosed :
    IsClosed cap.originalClosedDisk := by
  letI : T2Space (ComplexRationalPoint cap.C σ) :=
    complexRationalPoint_t2Space cap.C σ
  exact cap.originalClosedDisk_isCompact.isClosed

/-- The ORIGINAL surviving exterior core is the complement
of the original entire closed coordinate disk, not the
closed cut surface. It is the correct OPEN source for
the original complex curve's holomorphic core charts. -/
def OriginalCompactExteriorCap.originalExteriorOpen :
    Set (ComplexRationalPoint cap.C σ) :=
  cap.originalClosedDiskᶜ

/-- The unchanged actual original compact-curve topology makes
the surviving exterior core OPEN, ready to receive its
pre-existing global/marked holomorphic coordinate charts. -/
theorem OriginalCompactExteriorCap.originalExteriorOpen_isOpen :
    IsOpen cap.originalExteriorOpen :=
  cap.originalClosedDisk_isClosed.isOpen_compl

/-- Every original exterior-open point belongs to the
previous cut surface. The original removed OPEN disk is a
subset of the original CLOSED disk. -/
theorem OriginalCompactExteriorCap.originalExteriorOpen_subset_cut :
    cap.originalExteriorOpen ⊆ cap.cutSet := by
  intro p hp
  apply (cap.mem_cutSet_iff_not_openDisk p).mpr
  intro hRemoved
  have hInClosed : p ∈ cap.originalClosedDisk :=
    (Set.image_mono Metric.ball_subset_closedBall) hRemoved
  exact hp hInClosed

/-- No ORIGINAL physical seam point is in the surviving
open exterior core: every seam point is the inverse-chart
image of a point whose norm is exactly the cut radius. -/
theorem OriginalCompactExteriorCap.seamPoint_not_exterior
    (theta : ℝ) :
    (cap.seamPoint theta).val ∉ cap.originalExteriorOpen := by
  intro hp
  apply hp
  refine ⟨circlePoint (Real.exp a) theta, ?_, rfl⟩
  change ‖circlePoint (Real.exp a) theta‖ ≤ Real.exp a
  exact (circlePoint_norm (Real.exp a) theta
    (Real.exp_pos a).le).le

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
