module
public import RequestProject.Jorgenson.Degeneration.SpinRadialCountableBasis
public import RequestProject.Jorgenson.Degeneration.SpinRadialUniformLocalizedHeatSquare

/-! # Literal native radial heat diagonal and localized basis-square sum

The equality is produced from actual kernels and Fubini. It does not assert a
relative trace on a degenerating compact surface or sum all angular modes.
-/
@[expose] public noncomputable section
open MeasureTheory Set Filter
namespace ArithCoh.Jorgenson.Degeneration.Spin

variable (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℤ) {t : ℝ} (ht : 0 < t)
  {D : Set ℝ} (hD : MeasurableSet D) (hDf : volume D ≠ ⊤)

include hD hDf in
theorem spinRadialCanonicalKernel_diagonal_integral :
    (∫ z : ℝ × ℝ, ‖spinRadialLocalizedKernel ℓ hℓ n (t / 2) D z.1 z.2‖ ^ 2) =
      ∫ x in D, (spinRadialCanonicalKernel ℓ hℓ n ht x x).re := by
  let C := fun z : ℝ × ℝ => D.indicator
    (fun x => ‖spinRadialCanonicalKernel ℓ hℓ n (half_pos ht) x z.2‖ ^ 2) z.1
  have hae : (fun z : ℝ × ℝ => ‖spinRadialLocalizedKernel ℓ hℓ n (t / 2) D z.1 z.2‖ ^ 2)
      =ᵐ[(volume : Measure ℝ).prod volume] C := by
    filter_upwards [spinRadialGlobalKernel_eq_canonical ℓ hℓ n (half_pos ht)] with z hz
    change spinRadialGlobalKernel ℓ hℓ n (t / 2) z.1 z.2 =
      spinRadialCanonicalKernel ℓ hℓ n (half_pos ht) z.1 z.2 at hz
    by_cases hx : z.1 ∈ D
    · simp only [spinRadialLocalizedKernel,indicator_of_mem hx,C,hz]
    · simp only [spinRadialLocalizedKernel,indicator_of_notMem hx,C,norm_zero,
        zero_pow (by decide : 2 ≠ 0)]
  have hi := (spinRadialLocalizedKernel_memLp_two ℓ hℓ n (half_pos ht) hD hDf).1
  have hi' : Integrable (fun z : ℝ × ℝ =>
      ‖spinRadialLocalizedKernel ℓ hℓ n (t / 2) D z.1 z.2‖ ^ 2) ((volume : Measure ℝ).prod volume) :=
    (memLp_two_iff_integrable_sq_norm
      (spinRadialLocalizedKernel_measurable ℓ hℓ n (half_pos ht) hD).aestronglyMeasurable).mp hi
  change (∫ z : ℝ × ℝ, ‖spinRadialLocalizedKernel ℓ hℓ n (t / 2) D z.1 z.2‖ ^ 2
    ∂(volume : Measure ℝ).prod volume) = _
  rw [integral_congr_ae hae,integral_prod _ (hi'.congr hae),← integral_indicator hD]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    by_cases hx : x ∈ D
    · simp only [C,indicator_of_mem hx]
      rw [spinRadialCanonicalKernel_row_square,spinRadialCanonicalKernel_diagonal,Complex.ofReal_re]
    · simp only [C,indicator_of_notMem hx,integral_zero]

include hDf in
theorem spinRadialOriginalHeat_diagonal_hasSum :
    HasSum (fun i => ‖(spinRadialLocalizedSchur ℓ hℓ n (t / 2) (half_pos ht) D hD).operator
      (radialHilbertBasis i)‖ ^ 2)
      (∫ x in D, (spinRadialCanonicalKernel ℓ hℓ n ht x x).re) := by
  rw [← spinRadialCanonicalKernel_diagonal_integral ℓ hℓ n ht hD hDf]
  exact spinRadialLocalizedHeat_hasSum ℓ hℓ n (half_pos ht) hD hDf radialHilbertBasis

include ht hD hDf in
theorem spinRadialCanonicalKernel_diagonal_integral_uniform :
    (∫ x in D, (spinRadialCanonicalKernel ℓ hℓ n ht x x).re) ≤
      (6 + 8 * (Real.exp (-1) / t)) * volume.real D := by
  rw [← (spinRadialOriginalHeat_diagonal_hasSum ℓ hℓ n ht hD hDf).tsum_eq]
  have hb := spinRadialLocalizedHeat_uniform_squareSum_le ℓ hℓ n (half_pos ht) hD hDf radialHilbertBasis
  have he : 6 + 4 * (Real.exp (-1) / (t / 2)) = 6 + 8 * (Real.exp (-1) / t) := by ring
  simpa only [he] using hb

end ArithCoh.Jorgenson.Degeneration.Spin
