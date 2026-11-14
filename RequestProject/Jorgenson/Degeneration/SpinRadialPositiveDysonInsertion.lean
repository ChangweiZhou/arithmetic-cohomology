module
public import RequestProject.Jorgenson.Degeneration.SpinRadialPositiveDysonMeasurability
public import RequestProject.Jorgenson.Degeneration.SpinRadialGaussianTimeBridge
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Honest space-time insertion integrals for the actual positive Dyson terms. -/
@[expose] public noncomputable section
open MeasureTheory Set
namespace ArithCoh.Jorgenson.Degeneration.Spin

def radialPositiveDysonInsertion (ℓ k : ℝ) (n : ℕ) (t x y : ℝ) (p : ℝ × ℝ) : ℝ :=
  radialGaussianKernel (t * (1 - p.1)) x p.2 * radialPositiveWeight ℓ k p.2 *
    radialPositiveDysonTerm ℓ k n (t * p.1) p.2 y

def radialPositiveDysonInsertionConstant (ℓ k t : ℝ) (n : ℕ) : ℝ :=
  radialPositiveWeightBound ℓ k * (radialPositiveWeightBound ℓ k * t) ^ n / n.factorial

theorem radialPositiveDysonInsertion_measurable (ℓ k : ℝ) (hℓ : ℓ ≠ 0) (n : ℕ) (t x y : ℝ) :
    Measurable (radialPositiveDysonInsertion ℓ k n t x y) := by
  have ha : Measurable (fun p : ℝ × ℝ => (t * (1 - p.1),x,p.2)) := by fun_prop
  have hb : Measurable (fun p : ℝ × ℝ => (t * p.1,p.2,y)) := by fun_prop
  exact ((radialGaussianKernel_spaceTime_measurable.comp ha).mul
    ((radialPositiveWeight_contDiff ℓ k hℓ).continuous.measurable.comp measurable_snd)).mul
      ((radialPositiveDysonTerm_measurable ℓ k hℓ n).comp hb)

theorem radialPositiveDysonInsertion_nonneg (ℓ k : ℝ) (hℓ : ℓ ≠ 0) (n : ℕ)
    {t : ℝ} (ht : 0 < t) (x y : ℝ) {p : ℝ × ℝ} (hp : p.1 ∈ Ioo (0 : ℝ) 1) :
    0 ≤ radialPositiveDysonInsertion ℓ k n t x y p :=
  mul_nonneg (mul_nonneg (radialGaussianKernel_nonneg _ _ _) (radialPositiveWeight_nonneg ℓ k hℓ _))
    (radialPositiveDysonTerm_nonneg ℓ k hℓ n (mul_pos ht hp.1) _ _)

theorem radialPositiveDysonInsertion_bound (ℓ k : ℝ) (hℓ : ℓ ≠ 0) (n : ℕ)
    {t : ℝ} (ht : 0 < t) (x y : ℝ) {p : ℝ × ℝ} (hp : p.1 ∈ Ioo (0 : ℝ) 1) :
    radialPositiveDysonInsertion ℓ k n t x y p ≤
      radialPositiveDysonInsertionConstant ℓ k t n * radialGaussianTimeBridge t x y p := by
  let B := radialPositiveWeightBound ℓ k
  have hB : 0 ≤ B := radialPositiveWeightBound_nonneg ℓ k
  have htu : 0 < t * p.1 := mul_pos ht hp.1
  have hpow : (B * (t * p.1)) ^ n ≤ (B * t) ^ n :=
    pow_le_pow_left₀ (mul_nonneg hB htu.le)
      (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right ht.le hp.2.le) hB) n
  have hn := radialPositiveDysonTerm_gaussian_bound ℓ k hℓ n htu p.2 y
  rw [← mul_pow] at hn
  have hc : (B * (t * p.1)) ^ n / (n.factorial : ℝ) ≤ (B * t) ^ n / n.factorial :=
    div_le_div_of_nonneg_right hpow (by positivity)
  have hg := hn.trans (mul_le_mul_of_nonneg_right hc (radialGaussianKernel_nonneg (t * p.1) p.2 y))
  have h1 := mul_le_mul_of_nonneg_left hg
    (mul_nonneg (radialGaussianKernel_nonneg (t * (1 - p.1)) x p.2) (radialPositiveWeight_nonneg ℓ k hℓ p.2))
  have h2 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (radialPositiveWeight_le ℓ k hℓ p.2)
      (radialGaussianKernel_nonneg (t * (1 - p.1)) x p.2))
    (mul_nonneg (by positivity : 0 ≤ (B * t) ^ n / (n.factorial : ℝ))
      (radialGaussianKernel_nonneg (t * p.1) p.2 y))
  calc
    _ ≤ radialGaussianKernel (t * (1 - p.1)) x p.2 * radialPositiveWeightBound ℓ k *
        ((B * t) ^ n / n.factorial * radialGaussianKernel (t * p.1) p.2 y) := h1.trans h2
    _ = _ := by
      dsimp [B,radialPositiveDysonInsertionConstant,radialGaussianTimeBridge]
      ring

theorem radialGaussianTimeBridge_ae_time :
    ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Ioo (0 : ℝ) 1)).prod volume,
      p.1 ∈ Ioo (0 : ℝ) 1 := by
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_Ioo.preimage measurable_fst)).mpr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  exact ae_of_all _ fun _ => hu

theorem radialPositiveDysonInsertion_integrable (ℓ k : ℝ) (hℓ : ℓ ≠ 0) (n : ℕ)
    {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    Integrable (radialPositiveDysonInsertion ℓ k n t x y)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod volume) := by
  apply ((radialGaussianTimeBridge_integrable ht x y).const_mul (radialPositiveDysonInsertionConstant ℓ k t n)).mono'
    (radialPositiveDysonInsertion_measurable ℓ k hℓ n t x y).aestronglyMeasurable
  filter_upwards [radialGaussianTimeBridge_ae_time] with p hp
  rw [Real.norm_eq_abs,abs_of_nonneg (radialPositiveDysonInsertion_nonneg ℓ k hℓ n ht x y hp)]
  exact radialPositiveDysonInsertion_bound ℓ k hℓ n ht x y hp

end ArithCoh.Jorgenson.Degeneration.Spin
