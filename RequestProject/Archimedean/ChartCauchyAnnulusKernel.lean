module

public import RequestProject.Archimedean.ChartCauchyKernel
public import RequestProject.Archimedean.ChartSmoothCompactLocalization
public import RequestProject.Archimedean.ChartL2

/-!
# A smooth compact Cauchy kernel on a prescribed annulus

Two genuine smooth radial bumps remove the pole and cut off the tail of the
normalized Cauchy kernel. The resulting kernel agrees with the original on
the prescribed closed annulus. Its convolution with every locally integrable
function, and in particular every actual chart L2 class, is globally smooth.

This also proves smoothness of the original Cauchy transform on a region
whose differences from the essential support of the input lie in that annulus.
No smoothness of the input, or weak elliptic regularity, is assumed.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric Filter
open scoped Topology ContDiff Convolution ENNReal

namespace ArithCoh.Archimedean

/-- The bump that removes the singularity of the Cauchy kernel. -/
def chartCauchyInnerBump (r : ℝ) (hr : 0 < r) : ContDiffBump (0 : ℂ) where
  rIn := r / 2
  rOut := r
  rIn_pos := half_pos hr
  rIn_lt_rOut := half_lt_self hr

/-- The bump that cuts off the tail of the Cauchy kernel. -/
def chartCauchyOuterBump (R : ℝ) (hR : 0 < R) : ContDiffBump (0 : ℂ) where
  rIn := R
  rOut := R + 1
  rIn_pos := hR
  rIn_lt_rOut := lt_add_one R

/-- A globally smooth compact kernel equal to the Cauchy kernel for
`r ≤ ‖z‖ ≤ R`. Both cutoff factors are actual smooth bump functions. -/
def chartCauchyAnnulusKernel (r R : ℝ) (hr : 0 < r) (hR : 0 < R) : ℂ → ℂ :=
  fun z => chartCauchyOuterBump R hR z •
    ((1 - chartCauchyInnerBump r hr z) • cauchyKernel z)

/-- The original singular kernel is smooth at each point other than its pole. -/
theorem cauchyKernel_contDiffAt {z : ℂ} (hz : z ≠ 0) {n : ℕ∞} :
    ContDiffAt ℝ n cauchyKernel z := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  change ContDiffAt ℝ n (fun w : ℂ => 1 / ((Real.pi : ℂ) * w)) z
  simpa only [one_div, id_eq] using
    ((contDiffAt_const (c := (Real.pi : ℂ))).mul
      (contDiffAt_id : ContDiffAt ℝ n (fun w : ℂ => w) z)).inv (mul_ne_zero hpi hz)

theorem chartCauchyAnnulusKernel_hasCompactSupport
    (r R : ℝ) (hr : 0 < r) (hR : 0 < R) :
    HasCompactSupport (chartCauchyAnnulusKernel r R hr hR) :=
  (chartCauchyOuterBump R hR).hasCompactSupport.smul_right

/-- The inner cutoff makes the kernel identically zero on a neighborhood of
the pole, so global smoothness requires no extension theorem. -/
theorem chartCauchyAnnulusKernel_contDiff
    (r R : ℝ) (hr : 0 < r) (hR : 0 < R) {n : ℕ∞} :
    ContDiff ℝ n (chartCauchyAnnulusKernel r R hr hR) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z = 0
  · subst z
    apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [(chartCauchyInnerBump r hr).eventuallyEq_one] with w hw
    change chartCauchyOuterBump R hR w •
      ((1 - chartCauchyInnerBump r hr w) • cauchyKernel w) = 0
    change chartCauchyInnerBump r hr w = 1 at hw
    rw [hw, sub_self, zero_smul, smul_zero]
  · exact (chartCauchyOuterBump R hR).contDiffAt.smul
      ((contDiffAt_const.sub (chartCauchyInnerBump r hr).contDiffAt).smul
        (cauchyKernel_contDiffAt hz))

/-- The regularized kernel agrees pointwise with the singular kernel on the
entire closed annulus, including both boundary circles. -/
theorem chartCauchyAnnulusKernel_eqOn_annulus
    (r R : ℝ) (hr : 0 < r) (hR : 0 < R) :
    EqOn (chartCauchyAnnulusKernel r R hr hR) cauchyKernel
      {z : ℂ | r ≤ ‖z‖ ∧ ‖z‖ ≤ R} := by
  intro z hz
  have hi : chartCauchyInnerBump r hr z = 0 :=
    (chartCauchyInnerBump r hr).zero_of_le_dist (by
      simpa only [chartCauchyInnerBump, dist_zero_right] using hz.1)
  have ho : chartCauchyOuterBump R hR z = 1 :=
    (chartCauchyOuterBump R hR).one_of_mem_closedBall (by
      simpa only [mem_closedBall, dist_zero_right, chartCauchyOuterBump] using hz.2)
  simp only [chartCauchyAnnulusKernel, hi, ho, sub_zero, one_smul]

/-- Existence of a genuine smooth compactly supported Cauchy kernel on any
fixed annulus bounded away from zero. -/
theorem exists_smoothCompactSupport_cauchyKernel_eqOn_annulus
    (r R : ℝ) (hr : 0 < r) (hR : r ≤ R) :
    ∃ K : ℂ → ℂ, ContDiff ℝ ∞ K ∧ HasCompactSupport K ∧
      EqOn K cauchyKernel {z : ℂ | r ≤ ‖z‖ ∧ ‖z‖ ≤ R} :=
  ⟨chartCauchyAnnulusKernel r R hr (hr.trans_le hR),
    chartCauchyAnnulusKernel_contDiff r R hr (hr.trans_le hR),
    chartCauchyAnnulusKernel_hasCompactSupport r R hr (hr.trans_le hR),
    chartCauchyAnnulusKernel_eqOn_annulus r R hr (hr.trans_le hR)⟩

/-- Smooth convolution with arbitrary locally integrable input. All
derivatives are placed on the actual smooth compact kernel. -/
theorem chartCauchyAnnulusKernel_convolution_contDiff_of_locallyIntegrable
    (r R : ℝ) (hr : 0 < r) (hR : 0 < R) {f : ℂ → ℂ}
    (hf : LocallyIntegrable f volume) {n : ℕ∞} :
    ContDiff ℝ n
      (chartCauchyAnnulusKernel r R hr hR ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] f) :=
  (chartCauchyAnnulusKernel_hasCompactSupport r R hr hR).contDiff_convolution_left
    (ContinuousLinearMap.mul ℝ ℂ) (chartCauchyAnnulusKernel_contDiff r R hr hR) hf

/-- Every chart L2 class has a globally smooth convolution with this kernel;
no smoothness of the chosen L2 representative is required. -/
theorem chartCauchyAnnulusKernel_convolution_contDiff
    (r R : ℝ) (hr : 0 < r) (hR : 0 < R) (u : ChartL2) {n : ℕ∞} :
    ContDiff ℝ n (chartCauchyAnnulusKernel r R hr hR
      ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] (u : ℂ → ℂ)) :=
  chartCauchyAnnulusKernel_convolution_contDiff_of_locallyIntegrable r R hr hR
    ((Lp.memLp u).locallyIntegrable (by norm_num : (1 : ENNReal) ≤ 2))

/-- Pointwise comparison with the original Cauchy transform whenever all
relevant differences lie in the prescribed annulus. Null exceptional sets in
the input are harmless. -/
theorem chartCauchyAnnulusKernel_convolution_eq_cauchyTransform
    (r R : ℝ) (hr : 0 < r) (hR : 0 < R) (f : ℂ → ℂ) (z : ℂ)
    (hsep : ∀ᵐ w ∂volume, f w ≠ 0 → r ≤ ‖z - w‖ ∧ ‖z - w‖ ≤ R) :
    (chartCauchyAnnulusKernel r R hr hR
      ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] f) z = cauchyTransform f z := by
  rw [cauchyTransform, convolution_eq_swap, convolution_eq_swap]
  apply integral_congr_ae
  filter_upwards [hsep] with w hw
  change chartCauchyAnnulusKernel r R hr hR (z - w) * f w =
    cauchyKernel (z - w) * f w
  by_cases hfw : f w = 0
  · simp only [hfw, mul_zero]
  · rw [chartCauchyAnnulusKernel_eqOn_annulus r R hr hR (hw hfw)]

/-- Off-support regularity of the actual Cauchy transform, proved using a
compact smooth kernel rather than an assumed weak regularity principle. -/
theorem cauchyTransform_contDiffOn_of_annulus_separation
    (r R : ℝ) (hr : 0 < r) (hR : 0 < R) {f : ℂ → ℂ}
    (hf : LocallyIntegrable f volume) {U : Set ℂ}
    (hsep : ∀ z ∈ U, ∀ᵐ w ∂volume,
      f w ≠ 0 → r ≤ ‖z - w‖ ∧ ‖z - w‖ ≤ R) {n : ℕ∞} :
    ContDiffOn ℝ n (cauchyTransform f) U := by
  apply (chartCauchyAnnulusKernel_convolution_contDiff_of_locallyIntegrable
    r R hr hR hf).contDiffOn.congr
  intro z hz
  exact (chartCauchyAnnulusKernel_convolution_eq_cauchyTransform
    r R hr hR f z (hsep z hz)).symm

end ArithCoh.Archimedean
