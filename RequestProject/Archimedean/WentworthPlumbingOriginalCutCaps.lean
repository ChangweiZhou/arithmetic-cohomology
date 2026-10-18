module

public import RequestProject.Archimedean.WentworthPlumbingTwoCapClosedDtN
public import RequestProject.Archimedean.WentworthPlumbingParameterPolarSeam
public import RequestProject.Archimedean.ComplexFibreLineFrameCharts
public import Mathlib.Topology.OpenPartialHomeomorph.Defs

set_option autoImplicit false

/-!
# Cut the TWO ORIGINAL compact complex curve fibres at genuine coordinate circles

The preceding Wentworth plumbing modules correctly obtained the angular
reversal on a standalone Euclidean coordinate circle.  The first missing
GLOBAL geometric link is to the ACTUAL complex points of both ORIGINAL
smooth arithmetic-curve fibres, with their existing holomorphic charts.

For a genuine OriginalCompactExteriorCap at logarithmic radius a,
we define its cut surface as the actual set of compact-fibre points
outside the chart-coordinate open disk of radius exp(a), INCLUDING its
physical circular boundary.  No new abstract surface carrier is supplied.

The equivalence between "outside the disk image" and the intrinsic
chart-source condition is established from the previously CONSTRUCTED
OpenPartialHomeomorph inverse laws.  Each real angular boundary
parameter is sent back to a point of the ORIGINAL compact complex fibre,
and proved to lie on that cut surface.  Its actual chart coordinate is
the true r exp(i theta), not a formal Fourier test symbol.

This is a concrete original-geometry producer for the subsequent
topological gluing quotient; it does NOT yet construct a complex manifold,
a flat holomorphic family, or BFK jump on X_t.

SOURCE ONLY: no Lean/lake compilation, Actions or axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)
variable {a : ℝ} (cap : OriginalCompactExteriorCap σ a)

local notation "O" => SheafOfModules.unit cap.C.X.ringCatSheaf

local instance originalCutFibreTopology :
    TopologicalSpace (ComplexRationalPoint cap.C σ) :=
  complexRationalPointTopology cap.C σ

/-- The EXISTING original holomorphic coordinate chart at the actual
marked complex rational point, subordinate to the original scalar frame.
This is the exact chart already used to define the original exterior DtN. -/
noncomputable def OriginalCompactExteriorCap.originalChart :
    OpenPartialHomeomorph (ComplexRationalPoint cap.C σ) ℂ :=
  complexFibreLineFrameChart cap.C σ cap.hSmooth O cap.j

/-- The cut surface's ACTUAL carrier: original compact complex-fibre
points outside the coordinate disk of radius exp(a).
Points outside the chosen chart source are retained automatically. -/
def OriginalCompactExteriorCap.cutSet :
    Set (ComplexRationalPoint cap.C σ) :=
  {p | p ∈ cap.originalChart.source →
    Real.exp a ≤ ‖cap.originalChart p‖}

/-- The original chart's full CLOSED disk lies in its genuine target
by the EXISTING geometric cap hypothesis. -/
theorem OriginalCompactExteriorCap.closedDisk_subset_chart :
    Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      cap.originalChart.target :=
  cap.hA

/-- The original chart's OPEN disk is also contained in that
same genuine target, with no newly postulated chart extension. -/
theorem OriginalCompactExteriorCap.openDisk_subset_chart :
    Metric.ball (0 : ℂ) (Real.exp a) ⊆
      cap.originalChart.target :=
  Metric.ball_subset_closedBall.trans cap.closedDisk_subset_chart

/-- An ORIGINAL compact-fibre point is retained in the cut surface
if and only if it does NOT lie in the image under the actual
inverse chart of the REMOVED open coordinate disk.

This is an actual surface complement identity, rather than a
name assigned to a pre-existing subset. -/
theorem OriginalCompactExteriorCap.mem_cutSet_iff_not_openDisk
    (p : ComplexRationalPoint cap.C σ) :
    p ∈ cap.cutSet ↔
      p ∉ cap.originalChart.symm ''
        Metric.ball (0 : ℂ) (Real.exp a) := by
  constructor
  · intro hp hmem
    obtain ⟨z, hz, rfl⟩ := hmem
    have hTarget : z ∈ cap.originalChart.target :=
      cap.openDisk_subset_chart hz
    have hSource : cap.originalChart.symm z ∈
        cap.originalChart.source :=
      cap.originalChart.map_target hTarget
    have hRadius := hp hSource
    rw [cap.originalChart.right_inv hTarget] at hRadius
    have hzSmall : ‖z‖ < Real.exp a := by
      simpa only [Metric.mem_ball, dist_zero_right] using hz
    exact (not_lt_of_ge hRadius) hzSmall
  · intro hp hSource
    by_contra hOutside
    have hSmall : ‖cap.originalChart p‖ < Real.exp a :=
      lt_of_not_ge hOutside
    have hBall : cap.originalChart p ∈
        Metric.ball (0 : ℂ) (Real.exp a) := by
      simpa only [Metric.mem_ball, dist_zero_right] using hSmall
    have hInverse := cap.originalChart.left_inv hSource
    apply hp
    exact ⟨cap.originalChart p, hBall, hInverse.symm⟩

/-- These are ORIGINAL compact-fibre points, not copies
of a standard annulus or a separately chosen boundary model. -/
abbrev OriginalCompactExteriorCap.CutPoint :=
  {p : ComplexRationalPoint cap.C σ // p ∈ cap.cutSet}

/-- True Euclidean norm of the original angular chart point,
with the actual r and its probability-Haar angular parameter. -/
theorem circlePoint_norm (r theta : ℝ) (hr : 0 ≤ r) :
    ‖circlePoint r theta‖ = r := by
  unfold circlePoint
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
  have hUnit :
      ‖Complex.exp (Complex.I * (theta : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    simp
  rw [hUnit, mul_one]

/-- Every point on the actual physical angular circle
is in the TARGET of the ORIGINAL geometric cap chart. -/
theorem OriginalCompactExteriorCap.seamCoordinate_mem_target
    (theta : ℝ) :
    circlePoint (Real.exp a) theta ∈ cap.originalChart.target := by
  apply cap.closedDisk_subset_chart
  change dist (circlePoint (Real.exp a) theta) 0 ≤ Real.exp a
  rw [dist_zero_right, circlePoint_norm _ _ (Real.exp_pos _).le]

/-- The ORIGINAL curve point on the physical angular boundary
is the inverse image of the ACTUAL chart coordinate.  The
boundary is retained by the cut, not excised with the open disk. -/
noncomputable def OriginalCompactExteriorCap.seamPoint
    (theta : ℝ) : cap.CutPoint := by
  refine ⟨cap.originalChart.symm
    (circlePoint (Real.exp a) theta), ?_⟩
  intro hSource
  rw [cap.originalChart.right_inv
    (cap.seamCoordinate_mem_target theta)]
  exact le_of_eq
    (circlePoint_norm (Real.exp a) theta (Real.exp_pos _).le).symm

/-- The original marked curve chart really maps the
seam point BACK to the exact physical coordinate value. -/
theorem OriginalCompactExteriorCap.seamPoint_chart
    (theta : ℝ) :
    cap.originalChart (cap.seamPoint theta).val =
      circlePoint (Real.exp a) theta :=
  cap.originalChart.right_inv (cap.seamCoordinate_mem_target theta)

/-- The original marked curve point is in the ACTUAL chart
source and its true coordinate norm equals exp(a). -/
theorem OriginalCompactExteriorCap.seamPoint_source_and_radius
    (theta : ℝ) :
    (cap.seamPoint theta).val ∈ cap.originalChart.source ∧
      ‖cap.originalChart (cap.seamPoint theta).val‖ =
        Real.exp a := by
  constructor
  · exact cap.originalChart.map_target
      (cap.seamCoordinate_mem_target theta)
  · rw [cap.seamPoint_chart]
    exact circlePoint_norm _ _ (Real.exp_pos _).le

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
