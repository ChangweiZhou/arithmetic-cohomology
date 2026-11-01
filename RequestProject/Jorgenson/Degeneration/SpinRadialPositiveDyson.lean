module
public import RequestProject.Jorgenson.Degeneration.SpinRadialPositiveGaussian

/-! Explicit positive perturbation terms. Time is integrated over the fixed
unit interval so joint measurability is produced without any time regularity
assumption on a candidate kernel. -/
@[expose] public noncomputable section
open MeasureTheory Set
namespace ArithCoh.Jorgenson.Degeneration.Spin

def radialPositiveDysonStep (ℓ k : ℝ) (g : ℝ → ℝ → ℝ → ℝ) (t x y : ℝ) : ℝ :=
  t * ∫ u in Ioo (0 : ℝ) 1, ∫ z,
    radialGaussianKernel (t * (1 - u)) x z * radialPositiveWeight ℓ k z * g (t * u) z y

def radialPositiveDysonTerm (ℓ k : ℝ) : ℕ → ℝ → ℝ → ℝ → ℝ
  | 0 => radialGaussianKernel
  | n + 1 => radialPositiveDysonStep ℓ k (radialPositiveDysonTerm ℓ k n)

theorem radialPositiveDysonStep_measurable (ℓ k : ℝ) (hℓ : ℓ ≠ 0)
    {g : ℝ → ℝ → ℝ → ℝ}
    (hg : Measurable (fun p : ℝ × ℝ × ℝ => g p.1 p.2.1 p.2.2)) :
    Measurable (fun p : ℝ × ℝ × ℝ => radialPositiveDysonStep ℓ k g p.1 p.2.1 p.2.2) := by
  have hi : Measurable (fun q : ((ℝ × ℝ × ℝ) × ℝ) × ℝ =>
      radialGaussianKernel (q.1.1.1 * (1 - q.1.2)) q.1.1.2.1 q.2 *
        radialPositiveWeight ℓ k q.2 * g (q.1.1.1 * q.1.2) q.2 q.1.1.2.2) := by
    have ha : Measurable (fun q : ((ℝ × ℝ × ℝ) × ℝ) × ℝ =>
        (q.1.1.1 * (1 - q.1.2),q.1.1.2.1,q.2)) := by fun_prop
    have hb : Measurable (fun q : ((ℝ × ℝ × ℝ) × ℝ) × ℝ =>
        (q.1.1.1 * q.1.2,q.2,q.1.1.2.2)) := by fun_prop
    exact ((radialGaussianKernel_spaceTime_measurable.comp ha).mul
      ((radialPositiveWeight_contDiff ℓ k hℓ).continuous.measurable.comp measurable_snd)).mul (hg.comp hb)
  have hz : Measurable (fun p : (ℝ × ℝ × ℝ) × ℝ => ∫ z,
      radialGaussianKernel (p.1.1 * (1 - p.2)) p.1.2.1 z *
        radialPositiveWeight ℓ k z * g (p.1.1 * p.2) z p.1.2.2) :=
    hi.stronglyMeasurable.integral_prod_right.measurable
  exact measurable_fst.mul (hz.stronglyMeasurable.integral_prod_right (ν := volume.restrict (Ioo (0 : ℝ) 1))).measurable

theorem radialPositiveDysonTerm_measurable (ℓ k : ℝ) (hℓ : ℓ ≠ 0) (n : ℕ) :
    Measurable (fun p : ℝ × ℝ × ℝ => radialPositiveDysonTerm ℓ k n p.1 p.2.1 p.2.2) := by
  induction n with
  | zero => exact radialGaussianKernel_spaceTime_measurable
  | succ n hn => exact radialPositiveDysonStep_measurable ℓ k hℓ hn

theorem radialPositiveDysonTerm_nonneg (ℓ k : ℝ) (hℓ : ℓ ≠ 0) (n : ℕ)
    {t : ℝ} (ht : 0 < t) (x y : ℝ) : 0 ≤ radialPositiveDysonTerm ℓ k n t x y := by
  induction n generalizing t x y with
  | zero => exact radialGaussianKernel_nonneg t x y
  | succ n hn =>
    apply mul_nonneg ht.le
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    apply integral_nonneg
    intro z
    exact mul_nonneg (mul_nonneg (radialGaussianKernel_nonneg _ _ _)
      (radialPositiveWeight_nonneg ℓ k hℓ z)) (hn (mul_pos ht hu.1) z y)

end ArithCoh.Jorgenson.Degeneration.Spin
