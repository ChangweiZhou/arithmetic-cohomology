module

public import RequestProject.Archimedean.ThetaFamily.LocalAbelDiskCover
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The separated logarithm of a moving-point coordinate transition

The parameter disk and annulus lie in an actual chart of the original curve.
The ratio `(z-q)/(z-c)` has its literal principal logarithm on the annulus,
with zero value at the central parameter and parameter derivative `-1/(z-q)`.
This is the analytic coordinate input for the moving-divisor attachment.
Identification of these coordinate frames with the original Cartier line is
separate: this file does not assume or assert that sheaf comparison.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField Set Metric
open ArithCoh.Curves

namespace ArithCoh.Archimedean.ThetaFamily

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance movingPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "φ" => complexFibreLineFrameChart C σ hSmooth O

/-- The point of the original curve with the moving coordinate. -/
def AbelChartDisk.movingPoint (D : AbelChartDisk C σ hSmooth) (q : ℂ) :
    ComplexRationalPoint C σ := (φ D.chart).symm q

theorem AbelChartDisk.movingPoint_coordinate (D : AbelChartDisk C σ hSmooth)
    {q : ℂ} (hq : q ∈ ball D.center (D.radius / 4)) :
    (φ D.chart) (D.movingPoint C σ hSmooth q) = q := by
  apply (φ D.chart).right_inv
  apply D.subordinate
  exact (ball_subset_ball (by linarith [D.positive])) hq

/-- The candidate divisor coordinate transition, before its Cartier comparison. -/
def AbelChartDisk.movingPointTransition (D : AbelChartDisk C σ hSmooth)
    (q z : ℂ) : ℂ := (z - q) / (z - D.center)

/-- The annulus separates every allowed moving point from its outer patch. -/
def AbelChartDisk.movingPointAnnulus (D : AbelChartDisk C σ hSmooth) : Set ℂ :=
    {z | D.radius / 2 < ‖z - D.center‖} ∩ ball D.center D.radius

theorem AbelChartDisk.movingPointAnnulus_isOpen (D : AbelChartDisk C σ hSmooth) :
    IsOpen (D.movingPointAnnulus C σ hSmooth) :=
  (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).inter isOpen_ball

/-- The actual ratio lies in the open unit disk about one. -/
theorem AbelChartDisk.movingPointTransition_near_one (D : AbelChartDisk C σ hSmooth)
    {q z : ℂ} (hq : q ∈ ball D.center (D.radius / 4))
    (hz : D.radius / 2 ≤ ‖z - D.center‖) :
    ‖D.movingPointTransition C σ hSmooth q z - 1‖ < 1 := by
  have hzpos : 0 < ‖z - D.center‖ := lt_of_lt_of_le (by linarith [D.positive]) hz
  have hz0 : z - D.center ≠ 0 := norm_pos_iff.mp hzpos
  have he : D.movingPointTransition C σ hSmooth q z - 1 =
      (D.center - q) / (z - D.center) := by
    unfold movingPointTransition
    field_simp
    ring
  rw [he, norm_div, norm_sub_rev D.center q, div_lt_one hzpos]
  have hq' : ‖q - D.center‖ < D.radius / 4 := by
    simpa only [mem_ball, dist_eq_norm] using hq
  linarith [D.positive]

/-- A single principal-log branch works uniformly on the separated annulus. -/
theorem AbelChartDisk.movingPointTransition_mem_slitPlane
    (D : AbelChartDisk C σ hSmooth) {q z : ℂ}
    (hq : q ∈ ball D.center (D.radius / 4))
    (hz : D.radius / 2 ≤ ‖z - D.center‖) :
    D.movingPointTransition C σ hSmooth q z ∈ Complex.slitPlane := by
  have hn := D.movingPointTransition_near_one C σ hSmooth hq hz
  have hr := Complex.abs_re_le_norm (D.movingPointTransition C σ hSmooth q z - 1)
  rw [Complex.sub_re, Complex.one_re] at hr
  apply Complex.mem_slitPlane_iff.mpr
  left
  have := (abs_lt.mp (lt_of_le_of_lt hr hn)).1
  linarith

/-- The actual principal logarithm, with no logarithm witness supplied. -/
def AbelChartDisk.movingPointLogTransition (D : AbelChartDisk C σ hSmooth)
    (q z : ℂ) : ℂ := Complex.log (D.movingPointTransition C σ hSmooth q z)

theorem AbelChartDisk.movingPointLogTransition_exp (D : AbelChartDisk C σ hSmooth)
    {q z : ℂ} (hq : q ∈ ball D.center (D.radius / 4))
    (hz : D.radius / 2 ≤ ‖z - D.center‖) :
    Complex.exp (D.movingPointLogTransition C σ hSmooth q z) =
      D.movingPointTransition C σ hSmooth q z :=
  Complex.exp_log (Complex.slitPlane_ne_zero
    (D.movingPointTransition_mem_slitPlane C σ hSmooth hq hz))

theorem AbelChartDisk.movingPointLogTransition_center
    (D : AbelChartDisk C σ hSmooth) {z : ℂ} (hz : z ≠ D.center) :
    D.movingPointLogTransition C σ hSmooth D.center z = 0 := by
  simp [movingPointLogTransition, movingPointTransition, sub_ne_zero.mpr hz]

/-- The logarithmic parameter derivative has the divisor/Abel sign. -/
theorem AbelChartDisk.movingPointLogTransition_hasDerivAt_parameter
    (D : AbelChartDisk C σ hSmooth) {q z : ℂ}
    (hq : q ∈ ball D.center (D.radius / 4))
    (hz : D.radius / 2 ≤ ‖z - D.center‖) :
    HasDerivAt (fun w => D.movingPointLogTransition C σ hSmooth w z)
      (-(z - q)⁻¹) q := by
  have hs := D.movingPointTransition_mem_slitPlane C σ hSmooth hq hz
  have hz0 : z - D.center ≠ 0 := norm_pos_iff.mp
    (lt_of_lt_of_le (by linarith [D.positive]) hz)
  have hzq : z - q ≠ 0 := by
    have hn := Complex.slitPlane_ne_zero hs
    intro he
    apply hn
    simp [movingPointTransition, he]
  have hd := (((hasDerivAt_id q).const_sub z).div_const (z - D.center)).clog hs
  convert hd using 1
  dsimp only [movingPointTransition, id]
  field_simp [hz0, hzq]

/-- Holomorphy in the annulus variable follows from the constructed branch. -/
theorem AbelChartDisk.movingPointLogTransition_analyticOnNhd
    (D : AbelChartDisk C σ hSmooth) {q : ℂ}
    (hq : q ∈ ball D.center (D.radius / 4)) :
    AnalyticOnNhd ℂ (D.movingPointLogTransition C σ hSmooth q)
      (D.movingPointAnnulus C σ hSmooth) := by
  apply DifferentiableOn.analyticOnNhd _ (D.movingPointAnnulus_isOpen C σ hSmooth)
  intro z hz
  have hz0 : z - D.center ≠ 0 := norm_pos_iff.mp ((half_pos D.positive).trans hz.1)
  exact ((((differentiableAt_id.sub_const q).div
    (differentiableAt_id.sub_const D.center) hz0).clog
      (D.movingPointTransition_mem_slitPlane C σ hSmooth hq hz.1.le))).differentiableWithinAt

end ArithCoh.Archimedean.ThetaFamily
