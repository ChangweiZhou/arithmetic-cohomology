module
public import RequestProject.Jorgenson.Degeneration.SpinRadialPositiveDysonCanonical
public import Mathlib.MeasureTheory.Measure.OpenPos

/-! Uniform pointwise off-diagonal Gaussian domination for the SAME original
canonical radial spin heat kernel, independent of length and angular mode. -/
@[expose] public noncomputable section
open MeasureTheory Set
namespace ArithCoh.Jorgenson.Degeneration.Spin

private theorem continuous_real_le_of_ae {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hae : f ≤ᵐ[volume] g) : ∀ x, f x ≤ g x := by
  have hc : IsClosed {x : ℝ | f x ≤ g x} := isClosed_le hf hg
  have he : {x : ℝ | f x ≤ g x} =ᵐ[volume] univ := by
    simpa only [ae_eq_univ,mem_setOf_eq] using hae
  have hall := hc.ae_eq_univ_iff_eq.mp he
  intro x
  have hx : x ∈ ({x : ℝ | f x ≤ g x} : Set ℝ) := by rw [hall]; exact mem_univ x
  exact hx

theorem spinRadialCanonicalKernel_uniform_gaussian (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℤ)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (x y : ℝ) :
    ‖spinRadialCanonicalKernel ℓ hℓ n ht x y‖ ≤ Real.exp (t / 2) * radialGaussianKernel t x y := by
  have hae : ∀ᵐ p : ℝ × ℝ ∂(volume : Measure ℝ).prod volume,
      ‖spinRadialCanonicalKernel ℓ hℓ n ht p.1 p.2‖ ≤ Real.exp (t / 2) * radialGaussianKernel t p.1 p.2 := by
    filter_upwards [radialPositiveDysonKernel_eq_canonical_ae ℓ hℓ n ht ht1] with p hp
    change (radialPositiveDysonKernel ℓ (Cylinder.frequency n (1 / 2)) t p.1 p.2 : ℂ) =
      spinRadialCanonicalKernel ℓ hℓ n ht p.1 p.2 at hp
    rw [← hp,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (radialPositiveDysonKernel_nonneg ℓ _ hℓ ht p.1 p.2)]
    exact radialPositiveDysonKernel_uniform_gaussian ℓ _ hℓ ht p.1 p.2
  have hm : MeasurableSet {p : ℝ × ℝ |
      ‖spinRadialCanonicalKernel ℓ hℓ n ht p.1 p.2‖ ≤ Real.exp (t / 2) * radialGaussianKernel t p.1 p.2} :=
    measurableSet_le (spinRadialCanonicalKernel_measurable ℓ hℓ n ht).norm
      (measurable_const.mul (radialGaussianKernel_joint_continuous t).measurable)
  have hr := (Measure.ae_prod_iff_ae_ae hm).mp hae
  have hrow : ∀ᵐ a : ℝ ∂volume, ∀ b : ℝ,
      ‖spinRadialCanonicalKernel ℓ hℓ n ht a b‖ ≤ Real.exp (t / 2) * radialGaussianKernel t a b := by
    filter_upwards [hr] with a ha
    exact continuous_real_le_of_ae (spinRadialCanonicalKernel_row_continuous ℓ hℓ n ht a).norm
      (continuous_const.mul ((radialGaussianKernel_joint_continuous t).comp (continuous_const.prodMk continuous_id))) ha
  exact continuous_real_le_of_ae (spinRadialCanonicalKernel_column_continuous ℓ hℓ n ht y).norm
    (continuous_const.mul ((radialGaussianKernel_joint_continuous t).comp (continuous_id.prodMk continuous_const)))
    (hrow.mono (fun a ha => ha y)) x

theorem spinRadialCanonicalKernel_uniform_gaussian_formula (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℤ)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (x y : ℝ) :
    ‖spinRadialCanonicalKernel ℓ hℓ n ht x y‖ ≤ Real.exp (t / 2) *
      ((Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (-(y - x) ^ 2 / (4 * t))) := by
  rw [← radialGaussianKernel_formula ht]
  exact spinRadialCanonicalKernel_uniform_gaussian ℓ hℓ n ht ht1 x y

end ArithCoh.Jorgenson.Degeneration.Spin
