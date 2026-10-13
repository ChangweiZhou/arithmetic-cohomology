module

public import RequestProject.Archimedean.WentworthPlumbingOriginalFullDiskRawCentralHomeomorph
public import RequestProject.Archimedean.WentworthPlumbingBalancedRadiusNormal
public import Mathlib.Tactic.Linarith

set_option autoImplicit false

/-!
# UNIFORM RECIPROCAL BOUNDS AT THE SHRINKING ORIGINAL PHYSICAL SEAM

The true original full-disk moving-cut raw carrier retains exactly
those points on the two unchanged projective compact curves whose
original marked chart coordinate lies outside the balanced radius
  r(t)=sqrt(||t||).
This constraint is meaningful EVEN AT t=0: the entire original
curves survive, while r(0)=0.

The main obstruction to joint continuity of the full RAW→SEWN map
at the original marked central node is that the usual reciprocal
plumbing coordinate t/z is not globally continuous at (t,z)=(0,0)
without restricting to the actual PHYSICAL moving-cut wedge.

The retained original marked point condition supplies precisely
the missing quantitative geometric inequality:
  ||t|| = r(t)^2 ≤ ||z||^2
on the positive curve, and analogously on the negative curve with w.

For z≠0 this yields the UNIFORM bound
  ||t/z|| ≤ ||z||.
Consequently, along ANY shrinking sequence or net of real ORIGINAL
retained positive cut points approaching the actual marked node
(t,z)→(0,0), BOTH complex node coordinates
  (z,t/z)
converge to zero: no uncontrolled reciprocal pole can occur.
For the negative curve the corresponding inequality
  ||t/w|| ≤ ||w||
gives the same conclusion for (t/w,w).

At the exact original marked center z=0 or w=0, the raw cut
inequality forces t=0, so defining the missing reciprocal
coordinate to be zero at that center is mathematically
forced, not an arbitrary change of the complex sewing law.

These are actual original physical cut inequalities,
not bounds on an independently selected Fourier/model annulus.

The analytic/topological upgrade from these uniform estimates
to a `ContinuousOn` theorem of the piecewise raw-to-node
coordinate map at (0,0) is the NEXT proof leaf; no unjustified
global continuity or properness is asserted here.

SOURCE ONLY: no Lean/lake compilation, CI, axiom audit or new branch.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K]
  (σ : K →+* ℂ) {a0 : ℝ}
  (P : OriginalFixedTwoCurvePlumbing σ a0)

local instance wedgePlusOriginalTopology :
    TopologicalSpace (ComplexRationalPoint P.plus.C σ) :=
  complexRationalPointTopology P.plus.C σ
local instance wedgeMinusOriginalTopology :
    TopologicalSpace (ComplexRationalPoint P.minus.C σ) :=
  complexRationalPointTopology P.minus.C σ

/-- Every retained original positive raw marked point has
actual balanced radius at most its original marked coordinate norm,
INCLUDING the central t=0 original projective curve points. -/
theorem OriginalFixedTwoCurvePlumbing.fullAllowed_plus_radius_le
    (t : P.FullParameter)
    (p : ComplexRationalPoint P.plus.C σ)
    (hKeep : (t,Sum.inl p) ∈ P.fullAllowedFixed)
    (hChart : p ∈ P.plus.originalChart.source) :
    balancedRadius t.val ≤ ‖P.plus.originalChart p‖ := by
  have hNot := (P.fullAllowed_plus_iff t p).mp hKeep
  exact le_of_not_gt (fun hlt => hNot ⟨hChart,hlt⟩)

/-- Same physical shrinking cut inequality on the unchanged
original negative smooth projective compact complex curve. -/
theorem OriginalFixedTwoCurvePlumbing.fullAllowed_minus_radius_le
    (t : P.FullParameter)
    (q : ComplexRationalPoint P.minus.C σ)
    (hKeep : (t,Sum.inr q) ∈ P.fullAllowedFixed)
    (hChart : q ∈ P.minus.originalChart.source) :
    balancedRadius t.val ≤ ‖P.minus.originalChart q‖ := by
  have hNot := (P.fullAllowed_minus_iff t q).mp hKeep
  exact le_of_not_gt (fun hlt => hNot ⟨hChart,hlt⟩)

/-- The exact ORIGINAL positive physical wedge:
the same complex smoothing parameter satisfies
||t||≤||oldMarkedPlus(p)||² everywhere on the allowed
moving original plus cut, including t=0. -/
theorem OriginalFixedTwoCurvePlumbing.fullAllowed_plus_sq_bound
    (t : P.FullParameter)
    (p : ComplexRationalPoint P.plus.C σ)
    (hKeep : (t,Sum.inl p) ∈ P.fullAllowedFixed)
    (hChart : p ∈ P.plus.originalChart.source) :
    ‖t.val‖ ≤ ‖P.plus.originalChart p‖ ^ 2 := by
  have hRadius := P.fullAllowed_plus_radius_le t p hKeep hChart
  have hSqrt : 0 ≤ balancedRadius t.val := Real.sqrt_nonneg _
  have hNorm : 0 ≤ ‖P.plus.originalChart p‖ := norm_nonneg _
  have hSq : (balancedRadius t.val)^2 = ‖t.val‖ :=
    balancedRadius_sq t.val
  have hProd :
      0 ≤ (‖P.plus.originalChart p‖ - balancedRadius t.val) *
        (‖P.plus.originalChart p‖ + balancedRadius t.val) :=
    mul_nonneg (sub_nonneg.mpr hRadius)
      (add_nonneg hNorm hSqrt)
  nlinarith

/-- Independent true negative original physical wedge,
using the SAME t but the other old compact curve's
unchanged marked coordinate w: ||t||≤||w||². -/
theorem OriginalFixedTwoCurvePlumbing.fullAllowed_minus_sq_bound
    (t : P.FullParameter)
    (q : ComplexRationalPoint P.minus.C σ)
    (hKeep : (t,Sum.inr q) ∈ P.fullAllowedFixed)
    (hChart : q ∈ P.minus.originalChart.source) :
    ‖t.val‖ ≤ ‖P.minus.originalChart q‖ ^ 2 := by
  have hRadius := P.fullAllowed_minus_radius_le t q hKeep hChart
  have hSqrt : 0 ≤ balancedRadius t.val := Real.sqrt_nonneg _
  have hNorm : 0 ≤ ‖P.minus.originalChart q‖ := norm_nonneg _
  have hSq : (balancedRadius t.val)^2 = ‖t.val‖ :=
    balancedRadius_sq t.val
  have hProd :
      0 ≤ (‖P.minus.originalChart q‖ - balancedRadius t.val) *
        (‖P.minus.originalChart q‖ + balancedRadius t.val) :=
    mul_nonneg (sub_nonneg.mpr hRadius)
      (add_nonneg hNorm hSqrt)
  nlinarith

/-- The actual positive physical reciprocal node coordinate
w=t/z stays BOUNDED BY its old marked coordinate norm ||z||
on every retained original plus cut point. No blow-up is possible
at the true shrinking physical seam. -/
theorem OriginalFixedTwoCurvePlumbing.fullAllowed_plus_reciprocal_bound
    (t : P.FullParameter)
    (p : ComplexRationalPoint P.plus.C σ)
    (hKeep : (t,Sum.inl p) ∈ P.fullAllowedFixed)
    (hChart : p ∈ P.plus.originalChart.source)
    (hz : P.plus.originalChart p ≠ 0) :
    ‖t.val / P.plus.originalChart p‖ ≤
      ‖P.plus.originalChart p‖ := by
  have hSq := P.fullAllowed_plus_sq_bound t p hKeep hChart
  have hPos : 0 < ‖P.plus.originalChart p‖ :=
    norm_pos_iff.mpr hz
  rw [norm_div]
  apply (div_le_iff₀ hPos).mpr
  simpa only [pow_two] using hSq

/-- The same reciprocal estimate for ORIGINAL negative
cut points, with node z=t/w and original negative marked w. -/
theorem OriginalFixedTwoCurvePlumbing.fullAllowed_minus_reciprocal_bound
    (t : P.FullParameter)
    (q : ComplexRationalPoint P.minus.C σ)
    (hKeep : (t,Sum.inr q) ∈ P.fullAllowedFixed)
    (hChart : q ∈ P.minus.originalChart.source)
    (hw : P.minus.originalChart q ≠ 0) :
    ‖t.val / P.minus.originalChart q‖ ≤
      ‖P.minus.originalChart q‖ := by
  have hSq := P.fullAllowed_minus_sq_bound t q hKeep hChart
  have hPos : 0 < ‖P.minus.originalChart q‖ :=
    norm_pos_iff.mpr hw
  rw [norm_div]
  apply (div_le_iff₀ hPos).mpr
  simpa only [pow_two] using hSq

/-- The physical old positive marked center can be retained
in the original moving raw family ONLY at t=0. This follows
from the actual true balanced wedge; no separate marked-node
limit theorem is assumed. -/
theorem OriginalFixedTwoCurvePlumbing.fullAllowed_plus_marked_zero_implies_t_zero
    (t : P.FullParameter)
    (p : ComplexRationalPoint P.plus.C σ)
    (hKeep : (t,Sum.inl p) ∈ P.fullAllowedFixed)
    (hChart : p ∈ P.plus.originalChart.source)
    (hZero : P.plus.originalChart p = 0) :
    t.val = 0 := by
  have hSq := P.fullAllowed_plus_sq_bound t p hKeep hChart
  rw [hZero,norm_zero,zero_pow (by norm_num : 2 ≠ 0)] at hSq
  exact norm_eq_zero.mp (le_antisymm hSq (norm_nonneg _))

theorem OriginalFixedTwoCurvePlumbing.fullAllowed_minus_marked_zero_implies_t_zero
    (t : P.FullParameter)
    (q : ComplexRationalPoint P.minus.C σ)
    (hKeep : (t,Sum.inr q) ∈ P.fullAllowedFixed)
    (hChart : q ∈ P.minus.originalChart.source)
    (hZero : P.minus.originalChart q = 0) :
    t.val = 0 := by
  have hSq := P.fullAllowed_minus_sq_bound t q hKeep hChart
  rw [hZero,norm_zero,zero_pow (by norm_num : 2 ≠ 0)] at hSq
  exact norm_eq_zero.mp (le_antisymm hSq (norm_nonneg _))

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
