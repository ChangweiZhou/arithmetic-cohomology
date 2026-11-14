module
public import RequestProject.Jorgenson.Degeneration.SpinCylinderHeatPointAction

/-! # Genuine full original spin cylinder heat kernel

The absolutely convergent ALL-mode series is identified with the SAME original
unbounded cylinder heat evolution, with no supplied kernel-identification input.
-/
@[expose] public noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace ArithCoh.Jorgenson.Degeneration.Spin

variable (ℓ : ℝ) (hℓ : ℓ ≠ 0) {t : ℝ} (ht : 0 < t)

theorem cylinderHeatKernelSeries_gram (p q : CylinderCoordinates) :
    cylinderHeatKernelSeries ℓ hℓ ht p q =
      inner ℂ (cylinderHeatPointRiesz ℓ hℓ (half_pos ht) p)
        (cylinderHeatPointRiesz ℓ hℓ (half_pos ht) q) := by
  have he := cylinderSeparationUnitary.inner_map_map
    (cylinderHeatPointCoefficientVector ℓ hℓ (half_pos ht) p)
    (cylinderHeatPointCoefficientVector ℓ hℓ (half_pos ht) q)
  rw [lp.inner_eq_tsum] at he
  change cylinderHeatKernelSeries ℓ hℓ ht p q = _
  rw [cylinderHeatKernelSeries]
  apply Eq.trans _ he.symm
  apply tsum_congr
  intro n
  change cylinderModeWeight n p * spinRadialCanonicalKernel ℓ hℓ n ht p.1 q.1 * star (cylinderModeWeight n q) =
    inner ℂ (star (cylinderModeWeight n p) • radialModeHeatPointRiesz ℓ hℓ n (half_pos ht) p.1)
      (star (cylinderModeWeight n q) • radialModeHeatPointRiesz ℓ hℓ n (half_pos ht) q.1)
  simp only [inner_smul_left,inner_smul_right,starRingEnd_apply,star_star]
  unfold spinRadialCanonicalKernel
  ring

theorem cylinderHeatPointRiesz_half (p : CylinderCoordinates) :
    cylinderHeatPointRiesz ℓ hℓ ht p =
      cylinderHeatPositiveTime ℓ hℓ (t / 2) (cylinderHeatPointRiesz ℓ hℓ (half_pos ht) p) := by
  simpa only [add_halves] using cylinderHeatPointRiesz_add ℓ hℓ (half_pos ht) (half_pos ht) p

theorem cylinderHeatKernelSeries_row_ae (p : CylinderCoordinates) :
    cylinderHeatKernelSeries ℓ hℓ ht p =ᵐ[cylinderMeasure]
      fun q => star (cylinderHeatPointRiesz ℓ hℓ ht p q) := by
  filter_upwards [cylinderHeatPointRiesz_original_heat ℓ hℓ (half_pos ht)
    (cylinderHeatPointRiesz ℓ hℓ (half_pos ht) p)] with q hq
  rw [cylinderHeatKernelSeries_gram]
  calc
    _ = star (inner ℂ (cylinderHeatPointRiesz ℓ hℓ (half_pos ht) q)
        (cylinderHeatPointRiesz ℓ hℓ (half_pos ht) p)) := (inner_conj_symm _ _).symm
    _ = star (cylinderHeatPositiveTime ℓ hℓ (t / 2)
        (cylinderHeatPointRiesz ℓ hℓ (half_pos ht) p) q) := congrArg star hq.symm
    _ = _ := by rw [← cylinderHeatPointRiesz_half ℓ hℓ ht p]

theorem cylinderHeatKernelSeries_mul_integrable (p : CylinderCoordinates) (u : CylinderL2) :
    Integrable (fun q => cylinderHeatKernelSeries ℓ hℓ ht p q * u q) cylinderMeasure := by
  apply (L2.integrable_inner (𝕜 := ℂ) (cylinderHeatPointRiesz ℓ hℓ ht p) u).congr
  filter_upwards [cylinderHeatKernelSeries_row_ae ℓ hℓ ht p] with q hq
  rw [hq]
  simp only [RCLike.inner_apply,starRingEnd_apply]
  ring

/-- Literal absolutely integrable ALL-mode kernel action at EVERY receiving
point and EVERY original L2 input, representing the actual native heat. -/
theorem cylinderHeatPointRiesz_kernel (p : CylinderCoordinates) (u : CylinderL2) :
    inner ℂ (cylinderHeatPointRiesz ℓ hℓ ht p) u =
      ∫ q, cylinderHeatKernelSeries ℓ hℓ ht p q * u q ∂cylinderMeasure := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [cylinderHeatKernelSeries_row_ae ℓ hℓ ht p] with q hq
  rw [hq]
  simp only [RCLike.inner_apply,starRingEnd_apply]
  ring

/-- The SAME original full cylinder heat operator, with its constructed literal
spin kernel summed over ALL angular half-modes. No identification premise. -/
theorem cylinderHeat_original_kernel (u : CylinderL2) :
    (cylinderHeatPositiveTime ℓ hℓ t u : CylinderCoordinates → ℂ) =ᵐ[cylinderMeasure]
      fun p => ∫ q, cylinderHeatKernelSeries ℓ hℓ ht p q * u q ∂cylinderMeasure := by
  exact (cylinderHeatPointRiesz_original_heat ℓ hℓ ht u).trans
    (Eventually.of_forall fun p => cylinderHeatPointRiesz_kernel ℓ hℓ ht p u)

theorem cylinderHeatKernelSeries_hermitian (p q : CylinderCoordinates) :
    star (cylinderHeatKernelSeries ℓ hℓ ht q p) = cylinderHeatKernelSeries ℓ hℓ ht p q := by
  rw [cylinderHeatKernelSeries_gram,cylinderHeatKernelSeries_gram]
  exact inner_conj_symm _ _

theorem cylinderHeatKernelSeries_diagonal (p : CylinderCoordinates) :
    cylinderHeatKernelSeries ℓ hℓ ht p p =
      ((‖cylinderHeatPointRiesz ℓ hℓ (half_pos ht) p‖ ^ 2 : ℝ) : ℂ) := by
  rw [cylinderHeatKernelSeries_gram]
  simpa only [Complex.ofReal_pow] using
    inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (cylinderHeatPointRiesz ℓ hℓ (half_pos ht) p)

end ArithCoh.Jorgenson.Degeneration.Spin
