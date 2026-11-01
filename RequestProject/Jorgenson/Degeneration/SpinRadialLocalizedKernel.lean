module
public import RequestProject.Jorgenson.Degeneration.SpinRadialKernelBounds

/-! # Square integrability on actual finite radial strips

The full infinite cylinder is not declared to have finite volume or a globally
Hilbert–Schmidt heat operator. The receiving radial variable is restricted to a
specified measurable finite-volume set, and the actual integral bound is proved.
-/
@[expose] public noncomputable section
open MeasureTheory Set
namespace ArithCoh.Jorgenson.Degeneration.Spin
open Cylinder ArithCoh.Archimedean

def spinRadialLocalizedKernel (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℤ)
    (t : ℝ) (D : Set ℝ) (x y : ℝ) : ℂ :=
  D.indicator (fun z => spinRadialGlobalKernel ℓ hℓ n t z y) x

theorem spinRadialLocalizedKernel_measurable (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℤ)
    {t : ℝ} (ht : 0 < t) {D : Set ℝ} (hD : MeasurableSet D) :
    Measurable (Function.uncurry (spinRadialLocalizedKernel ℓ hℓ n t D)) := by
  have hm := (spinRadialGlobalKernel_measurable ℓ hℓ n ht).indicator
    (hD.preimage measurable_fst)
  exact hm

/-- A produced square-integral estimate for the genuine original spin heat
kernel on every finite receiving strip and all of the source line. -/
theorem spinRadialLocalizedKernel_memLp_two (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℤ)
    {t : ℝ} (ht : 0 < t) {D : Set ℝ} (hD : MeasurableSet D)
    (hDf : volume D ≠ ⊤) :
    MemLp (Function.uncurry (spinRadialLocalizedKernel ℓ hℓ n t D)) 2
      ((volume : Measure ℝ).prod volume) ∧
    (∫ z : ℝ × ℝ, ‖spinRadialLocalizedKernel ℓ hℓ n t D z.1 z.2‖ ^ 2) ≤
      (spinRadialGlobalKernelBound ℓ hℓ n t ht *
        (spinRadialGlobalHeatSchur ℓ hℓ n t ht).rowConstant) * volume.real D := by
  let S := spinRadialGlobalHeatSchur ℓ hℓ n t ht
  apply kernel_memLp_two_of_finite_target_support volume volume _
    (spinRadialLocalizedKernel_measurable ℓ hℓ n ht hD) hD hDf
    (spinRadialGlobalKernelBound_nonneg ℓ hℓ n ht) S.rowConstant_nonneg
  · intro x
    by_cases hx : x ∈ D
    · simpa only [spinRadialLocalizedKernel, indicator_of_mem hx,
        spinRadialGlobalKernel, dif_pos ht] using S.row_integrable x
    · simp only [spinRadialLocalizedKernel, indicator_of_notMem hx, norm_zero]
      exact integrable_zero _ _ _
  · intro x
    by_cases hx : x ∈ D
    · simpa only [spinRadialLocalizedKernel, indicator_of_mem hx,
        spinRadialGlobalKernel, dif_pos ht] using S.row_bound x
    · simpa only [spinRadialLocalizedKernel, indicator_of_notMem hx, norm_zero,
        integral_zero] using S.rowConstant_nonneg
  · intro x y
    by_cases hx : x ∈ D
    · simpa only [spinRadialLocalizedKernel, indicator_of_mem hx] using
        spinRadialGlobalKernel_sup ℓ hℓ n ht x y
    · simpa only [spinRadialLocalizedKernel, indicator_of_notMem hx, norm_zero] using
        spinRadialGlobalKernelBound_nonneg ℓ hℓ n ht
  · intro x hx y
    exact indicator_of_notMem hx _

end ArithCoh.Jorgenson.Degeneration.Spin
