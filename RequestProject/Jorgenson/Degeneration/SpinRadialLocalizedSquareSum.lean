module
public import RequestProject.Jorgenson.Degeneration.SpinRadialLocalizedOperator
public import RequestProject.Archimedean.HeatKernelSchurBasisSquareSum

/-! # Actual localized original heat: Parseval square sum and integral bound -/
@[expose] public noncomputable section
open MeasureTheory Set Filter
namespace ArithCoh.Jorgenson.Degeneration.Spin
open Cylinder ArithCoh.Archimedean

/-- The actual receiving-strip heat operator has its basis-square sum computed
by the literal kernel integral. This is not a supplied trace identity. -/
theorem spinRadialLocalizedHeat_hasSum (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℤ)
    {t : ℝ} (ht : 0 < t) {D : Set ℝ} (hD : MeasurableSet D) (hDf : volume D ≠ ⊤)
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ RadialL2) :
    HasSum (fun i => ‖(spinRadialLocalizedSchur ℓ hℓ n t ht D hD).operator (b i)‖ ^ 2)
      (∫ z : ℝ × ℝ, ‖spinRadialLocalizedKernel ℓ hℓ n t D z.1 z.2‖ ^ 2) := by
  have hi := (spinRadialLocalizedKernel_memLp_two ℓ hℓ n ht hD hDf).1
  have he := spinRadialLocalizedSchur_kernel ℓ hℓ n ht D hD
  have hh := (spinRadialLocalizedSchur ℓ hℓ n t ht D hD).hasSum_operator_norm_sq b
    (by simpa only [he] using hi)
  simpa only [he] using hh

theorem spinRadialLocalizedHeat_squareSum_le (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℤ)
    {t : ℝ} (ht : 0 < t) {D : Set ℝ} (hD : MeasurableSet D) (hDf : volume D ≠ ⊤)
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ RadialL2) :
    (∑' i, ‖(spinRadialLocalizedSchur ℓ hℓ n t ht D hD).operator (b i)‖ ^ 2) ≤
      (spinRadialGlobalKernelBound ℓ hℓ n t ht *
        (spinRadialGlobalHeatSchur ℓ hℓ n t ht).rowConstant) * volume.real D := by
  rw [(spinRadialLocalizedHeat_hasSum ℓ hℓ n ht hD hDf b).tsum_eq]
  exact (spinRadialLocalizedKernel_memLp_two ℓ hℓ n ht hD hDf).2

/-- Literal original heat output energy on D, for the SAME native heat operator. -/
theorem spinRadialLocalizedHeat_norm_sq (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℤ)
    {t : ℝ} (ht : 0 < t) (D : Set ℝ) (hD : MeasurableSet D) (u : RadialL2) :
    ‖(spinRadialLocalizedSchur ℓ hℓ n t ht D hD).operator u‖ ^ 2 =
      ∫ x in D, ‖radialModeHeat ℓ hℓ n t u x‖ ^ 2 := by
  rw [complexL2_norm_sq_integral]
  calc
    _ = ∫ x, D.indicator (fun z => ‖radialModeHeat ℓ hℓ n t u z‖ ^ 2) x := by
      apply integral_congr_ae
      filter_upwards [spinRadialLocalizedSchur_original_heat ℓ hℓ n ht D hD u] with x hx
      rw [hx]
      by_cases h : x ∈ D
      · simp only [indicator_of_mem h]
      · simp only [indicator_of_notMem h,norm_zero,zero_pow (by decide : 2 ≠ 0)]
    _ = _ := integral_indicator hD

/-- Sum of actual original heat energies over any orthonormal Hilbert basis,
localized in the receiving variable only; no finite-volume cylinder premise. -/
theorem spinRadialOriginalHeat_local_energy_hasSum (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℤ)
    {t : ℝ} (ht : 0 < t) {D : Set ℝ} (hD : MeasurableSet D) (hDf : volume D ≠ ⊤)
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ RadialL2) :
    HasSum (fun i => ∫ x in D, ‖radialModeHeat ℓ hℓ n t (b i) x‖ ^ 2)
      (∫ z : ℝ × ℝ, ‖spinRadialLocalizedKernel ℓ hℓ n t D z.1 z.2‖ ^ 2) := by
  simpa only [spinRadialLocalizedHeat_norm_sq ℓ hℓ n ht D hD] using
    spinRadialLocalizedHeat_hasSum ℓ hℓ n ht hD hDf b

end ArithCoh.Jorgenson.Degeneration.Spin
