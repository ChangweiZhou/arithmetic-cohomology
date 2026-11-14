module
public import RequestProject.Jorgenson.Degeneration.SpinRadialUniformPointSquareSum
public import RequestProject.Jorgenson.Degeneration.SpinRadialLocalizedSquareSum

/-! # Uniform native heat basis-square bound on finite receiving strips

This estimate is independent of length and individual angular mode. Summing
all angular modes and sharp Gaussian degeneration estimates remain open.
-/
@[expose] public noncomputable section
open MeasureTheory Set Filter
namespace ArithCoh.Jorgenson.Degeneration.Spin

variable (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℤ) {t : ℝ} (ht : 0 < t)
  {D : Set ℝ} (hD : MeasurableSet D) (hDf : volume D ≠ ⊤)

include hDf in
theorem radialModeHeatBounded_integrableOn_sq (u : RadialL2) :
    IntegrableOn (fun x => ‖radialModeHeatBounded ℓ hℓ n ht u x‖ ^ 2) D := by
  have hi : IntegrableOn (fun _ : ℝ =>
      (6 + 4 * (Real.exp (-1) / t)) * ‖u‖ ^ 2) D := integrableOn_const hDf
  apply hi.mono'
    ((radialModeHeatBounded ℓ hℓ n ht u).continuous.norm.pow 2).aestronglyMeasurable
  exact Eventually.of_forall fun x => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact radialModeHeatBounded_point_sq ℓ hℓ n ht u x

theorem spinRadialLocalizedHeat_norm_sq_bounded (u : RadialL2) :
    ‖(spinRadialLocalizedSchur ℓ hℓ n t ht D hD).operator u‖ ^ 2 =
      ∫ x in D, ‖radialModeHeatBounded ℓ hℓ n ht u x‖ ^ 2 := by
  rw [spinRadialLocalizedHeat_norm_sq]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (radialModeHeatBounded_ae ℓ hℓ n ht u)] with x hx
  rw [hx]

/- Produced uniform local Hilbert–Schmidt square bound for the SAME original
heat operator. The constant depends only on t and the receiving-strip volume. -/
include hDf in
theorem spinRadialLocalizedHeat_uniform_squareSum_le {ι : Type*} [Countable ι]
    (b : HilbertBasis ι ℂ RadialL2) :
    (∑' i, ‖(spinRadialLocalizedSchur ℓ hℓ n t ht D hD).operator (b i)‖ ^ 2) ≤
      (6 + 4 * (Real.exp (-1) / t)) * volume.real D := by
  apply Real.tsum_le_of_sum_le (fun i => sq_nonneg _) 
  intro s
  have hi (i : ι) := radialModeHeatBounded_integrableOn_sq ℓ hℓ n ht hDf (b i)
  have hs : IntegrableOn (fun x => ∑ i ∈ s,
      ‖radialModeHeatBounded ℓ hℓ n ht (b i) x‖ ^ 2) D :=
    integrable_finset_sum s (fun i _ => hi i)
  have hc : IntegrableOn (fun _ : ℝ => 6 + 4 * (Real.exp (-1) / t)) D :=
    integrableOn_const hDf
  calc
    _ = ∑ i ∈ s, ∫ x in D, ‖radialModeHeatBounded ℓ hℓ n ht (b i) x‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      exact spinRadialLocalizedHeat_norm_sq_bounded ℓ hℓ n ht hD (b i)
    _ = ∫ x in D, ∑ i ∈ s, ‖radialModeHeatBounded ℓ hℓ n ht (b i) x‖ ^ 2 :=
      (integral_finset_sum s (fun i _ => hi i)).symm
    _ ≤ ∫ x in D, 6 + 4 * (Real.exp (-1) / t) :=
      integral_mono hs hc (fun x => radialModeHeatBounded_point_sum_le ℓ hℓ n ht b s x)
    _ = _ := by simp only [integral_const,smul_eq_mul,Measure.real,
      Measure.restrict_apply MeasurableSet.univ,Set.univ_inter]; ring

/- The actual literal kernel square integral obeys the SAME uniform bound. -/
include ht hD hDf in
theorem spinRadialLocalizedKernel_uniform_squareIntegral_le {ι : Type*} [Countable ι]
    (b : HilbertBasis ι ℂ RadialL2) :
    (∫ z : ℝ × ℝ, ‖spinRadialLocalizedKernel ℓ hℓ n t D z.1 z.2‖ ^ 2) ≤
      (6 + 4 * (Real.exp (-1) / t)) * volume.real D := by
  rw [← (spinRadialLocalizedHeat_hasSum ℓ hℓ n ht hD hDf b).tsum_eq]
  exact spinRadialLocalizedHeat_uniform_squareSum_le ℓ hℓ n ht hD hDf b

end ArithCoh.Jorgenson.Degeneration.Spin
