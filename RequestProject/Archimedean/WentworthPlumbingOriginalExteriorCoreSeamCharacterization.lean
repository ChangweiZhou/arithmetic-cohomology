module

public import RequestProject.Archimedean.WentworthPlumbingOriginalExteriorOpenCore
public import RequestProject.Archimedean.WentworthPlumbingOriginalOpenCoreNeckCover
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

set_option autoImplicit false

/-!
# The ORIGINAL smooth compact-curve OPEN exterior = cut points away from seam

The previous source constructs the genuine ORIGINAL complex-curve
open exterior by removing the inverse marked-chart image
of the CLOSED Euclidean cut disk. It lies inside the already
constructed original closed cut, but excludes the physical seam.

This file proves the exact converse: ANY cut original point
outside the original open exterior MUST be on the genuine
coordinate CIRCLE |z|=exp(a), hence equals one of the actual
original compact-curve seamPoint(theta) points.

Proof: membership in the inverse-chart CLOSED disk gives
a genuine complex coordinate z with |z|<=exp(a).
Membership in the ORIGINAL cut exterior forces
|z|>=exp(a). Equality follows; the previously used true
complex polar representation z=|z| exp(i arg(z)) then
identifies the actual original inverse-chart point with
the physical seamPoint at theta=arg(z). No assumption that
the real angle parametrization is injective is made.

This proves the exact geometric equivalence
  p belongs to original OPEN exterior
      iff p is an original cut point NOT on its physical seam.

It is the necessary source for placing the unchanged
ORIGINAL holomorphic charts onto the open cores of the
global sewn compact Riemann-surface carrier, rather than
wrongly treating a closed cut surface as an open chart source.

SOURCE ONLY; no Lean/lake compilation, CI or axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)
variable {a : ℝ} (cap : OriginalCompactExteriorCap σ a)

local instance coreSeamOriginalPointTopology :
    TopologicalSpace (ComplexRationalPoint cap.C σ) :=
  complexRationalPointTopology cap.C σ

/-- Any original closed-cut compact-curve point not in the
genuine open exterior must lie on the physical marked-chart
seam circle. The proof uses the ACTUAL closed-disk inverse
chart image and the ORIGINAL cut lower radial bound. -/
theorem OriginalCompactExteriorCap.cut_not_openExterior_is_seam
    (p : cap.CutPoint)
    (h : p.val ∉ cap.originalExteriorOpen) :
    ∃ theta : ℝ, p = cap.seamPoint theta := by
  have hDisk : p.val ∈ cap.originalClosedDisk := by
    simpa only [OriginalCompactExteriorCap.originalExteriorOpen,
      Set.mem_compl_iff, not_not] using h
  obtain ⟨z,hz,hEq⟩ := hDisk
  have hTarget : z ∈ cap.originalChart.target :=
    cap.closedDisk_subset_chart hz
  have hSource :
      p.val ∈ cap.originalChart.source := by
    rw [← hEq]
    exact cap.originalChart.map_target hTarget
  have hCoord :
      cap.originalChart p.val = z := by
    rw [← hEq]
    exact cap.originalChart.right_inv hTarget
  have hLower : Real.exp a ≤ ‖z‖ := by
    rw [← hCoord]
    exact p.property hSource
  have hUpper : ‖z‖ ≤ Real.exp a := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hz
  have hRadius : ‖z‖ = Real.exp a :=
    le_antisymm hUpper hLower
  have hPolar : z = circlePoint (Real.exp a) z.arg := by
    have hp := Complex.norm_mul_exp_arg_mul_I z
    change (‖z‖ : ℂ) * Complex.exp
      (Complex.I * (z.arg : ℂ)) = z at hp
    rw [hRadius] at hp
    exact hp.symm
  refine ⟨z.arg,?_⟩
  apply Subtype.ext
  change p.val = cap.originalChart.symm
    (circlePoint (Real.exp a) z.arg)
  calc
    p.val = cap.originalChart.symm z := hEq.symm
    _ = cap.originalChart.symm
        (circlePoint (Real.exp a) z.arg) := by
      rw [hPolar]

/-- The exact ORIGINAL open-core characterization
on the already constructed real compact-curve cut:
membership in the original open exterior is equivalent
to not being a real physical seam point. -/
theorem OriginalCompactExteriorCap.cut_openExterior_iff_not_seam
    (p : cap.CutPoint) :
    p.val ∈ cap.originalExteriorOpen ↔
    ¬ ∃ theta : ℝ, p = cap.seamPoint theta := by
  constructor
  · intro hp ⟨theta,hTheta⟩
    subst p
    exact cap.seamPoint_not_exterior theta hp
  · intro hp
    by_contra hNot
    obtain ⟨theta,hTheta⟩ :=
      cap.cut_not_openExterior_is_seam p hNot
    exact hp ⟨theta,hTheta⟩

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
