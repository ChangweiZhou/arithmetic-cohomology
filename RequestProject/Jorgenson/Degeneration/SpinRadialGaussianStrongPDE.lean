module
public import RequestProject.Jorgenson.Degeneration.SpinRadialGaussianParameterDerivative
public import RequestProject.Jorgenson.Degeneration.SpinRadialGaussianDomain

/-! # The literal Gaussian columns solve the original radial heat equation strongly -/
@[expose] public noncomputable section
open MeasureTheory
namespace ArithCoh.Jorgenson.Degeneration.Spin

/-- An everywhere-defined curve, identified below with the literal Gaussian
column at every positive time. -/
def radialGaussianColumnCurve (x t : ℝ) : RadialL2 :=
  (radialGaussianExp t x x : ℂ) • radialPolynomialGaussianL2 (1 / (4 * t)) x 0

theorem radialGaussianColumnCurve_eq {t : ℝ} (ht : 0 < t) (x : ℝ) :
    radialGaussianColumnCurve x t =
      (radialComplexGaussian_memLp ht x).toLp (radialComplexGaussian t x) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul (radialGaussianExp t x x : ℂ)
    (radialPolynomialGaussianL2 (1 / (4 * t)) x 0),
    (radialPolynomialGaussian_class_memLp (1 / (4 * t)) x 0).coeFn_toLp,
    (radialComplexGaussian_memLp ht x).coeFn_toLp] with r h1 h2 h3
  change ((radialGaussianExp t x x : ℂ) • radialPolynomialGaussianL2 (1 / (4 * t)) x 0) r = _
  rw [h1, Pi.smul_apply, h3]
  change (radialGaussianExp t x x : ℂ) * radialPolynomialGaussianL2 (1 / (4 * t)) x 0 r = _
  change radialPolynomialGaussianL2 (1 / (4 * t)) x 0 r = _ at h2
  rw [h2]
  simp only [radialPolynomialGaussian, if_pos (by positivity : 0 < 1 / (4 * t)), pow_zero, one_mul,
    radialComplexGaussian, ← Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  rw [← radialGaussianKernel_eq_exp ht x x, radialGaussianKernel_formula ht,
    radialGaussianKernel_formula ht]
  simp only [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), neg_zero, zero_div, Real.exp_zero, mul_one]
  congr 2
  ring

theorem radialGaussianColumnCurve_hasDerivAt {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (radialGaussianColumnCurve x)
      (((radialGaussianExp t x x * (-1 / (2 * t)) : ℝ) : ℂ) •
          radialPolynomialGaussianL2 (1 / (4 * t)) x 0 +
        (radialGaussianExp t x x : ℂ) •
          ((-1 / (4 * t ^ 2) : ℝ) • -radialPolynomialGaussianL2 (1 / (4 * t)) x 2)) t := by
  have hc := (radialGaussianExp_time_hasDerivAt ht x x).ofReal_comp
  have hb := (hasDerivAt_const t (1 : ℝ)).div ((hasDerivAt_id t).const_mul 4)
    (by positivity : 4 * t ≠ 0)
  have hg := (radialPolynomialGaussianL2_hasDerivAt (by positivity : 0 < 1 / (4 * t)) x 0).scomp t hb
  have hh := hc.smul hg
  convert hh using 1
  simp only [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div, zero_sub,
    Function.comp_def, Nat.zero_add, id_eq, Pi.div_apply]
  rw [add_comm]
  congr 2
  · congr 1
    ring
  · congr 1
    field_simp


def radialGaussianColumnVelocity (x t : ℝ) : RadialL2 :=
  ((radialGaussianExp t x x / (4 * t ^ 2) : ℝ) : ℂ) •
      radialPolynomialGaussianL2 (1 / (4 * t)) x 2 -
    ((radialGaussianExp t x x / (2 * t) : ℝ) : ℂ) •
      radialPolynomialGaussianL2 (1 / (4 * t)) x 0

theorem radialGaussianColumnCurve_derivative {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (radialGaussianColumnCurve x) (radialGaussianColumnVelocity x t) t := by
  convert radialGaussianColumnCurve_hasDerivAt ht x using 1
  simp only [radialGaussianColumnVelocity, RCLike.real_smul_eq_coe_smul (K := ℂ),
    smul_neg, smul_smul, sub_eq_add_neg, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_pow]
  have hcast (s : ℝ) : (RCLike.ofReal s : ℂ) = Complex.ofReal s := rfl
  simp only [hcast, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_neg,
    Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_pow]
  module


theorem radialGaussianColumnVelocity_eq_second {t : ℝ} (ht : 0 < t) (x : ℝ) :
    radialGaussianColumnVelocity x t =
      (radialComplexGaussian_second_memLp ht x).toLp
        (deriv (deriv (radialComplexGaussian t x))) := by
  let c := radialGaussianExp t x x
  let g0 := radialPolynomialGaussianL2 (1 / (4 * t)) x 0
  let g2 := radialPolynomialGaussianL2 (1 / (4 * t)) x 2
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (((c / (4 * t ^ 2) : ℝ) : ℂ) • g2)
      (((c / (2 * t) : ℝ) : ℂ) • g0),
    Lp.coeFn_smul (((c / (4 * t ^ 2) : ℝ) : ℂ)) g2,
    Lp.coeFn_smul (((c / (2 * t) : ℝ) : ℂ)) g0,
    (radialPolynomialGaussian_class_memLp (1 / (4 * t)) x 2).coeFn_toLp,
    (radialPolynomialGaussian_class_memLp (1 / (4 * t)) x 0).coeFn_toLp,
    (radialComplexGaussian_second_memLp ht x).coeFn_toLp] with r h1 h2 h3 h4 h5 h6
  change (((c / (4 * t ^ 2) : ℝ) : ℂ) • g2 - ((c / (2 * t) : ℝ) : ℂ) • g0) r = _
  change g2 r = _ at h4
  change g0 r = _ at h5
  rw [h1, Pi.sub_apply, h2, h3, Pi.smul_apply, Pi.smul_apply, h4, h5, h6,
    radialComplexGaussian_second ht]
  simp only [radialPolynomialGaussian, if_pos (by positivity : 0 < 1 / (4 * t)),
    pow_zero, one_mul, smul_eq_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
  apply congrArg Complex.ofReal
  rw [(radialGaussianKernel_second_hasDerivAt ht x r).deriv]
  have he : c * Real.exp (-(1 / (4 * t)) * (r - x) ^ 2) = radialGaussianKernel t x r := by
    dsimp [c]
    rw [← radialGaussianKernel_eq_exp ht x x, radialGaussianKernel_formula ht,
      radialGaussianKernel_formula ht]
    simp only [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), neg_zero, zero_div, Real.exp_zero, mul_one]
    congr 2
    ring
  rw [← he]
  ring


/-- The literal Gaussian column solves the SAME original unbounded radial heat
 equation in the strong Hilbert-space sense, with domain membership produced. -/
theorem radialGaussianColumn_original_heatEquation (ℓ : ℝ) (hℓ : ℓ ≠ 0)
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    ∃ hu : radialGaussianColumnCurve x t ∈ (closedRadialLaplacian ℓ 0 hℓ).domain,
      HasDerivAt (radialGaussianColumnCurve x)
        (-(closedRadialLaplacian ℓ 0 hℓ ⟨radialGaussianColumnCurve x t, hu⟩)) t := by
  obtain ⟨hu, hL⟩ := radialGaussianColumn_original_domain_action ℓ hℓ ht x
  have he := radialGaussianColumnCurve_eq ht x
  have hd : radialGaussianColumnCurve x t ∈ (closedRadialLaplacian ℓ 0 hℓ).domain := he.symm ▸ hu
  refine ⟨hd, ?_⟩
  have hact : closedRadialLaplacian ℓ 0 hℓ ⟨radialGaussianColumnCurve x t, hd⟩ =
      -(radialComplexGaussian_second_memLp ht x).toLp
        (deriv (deriv (radialComplexGaussian t x))) := by
    convert hL using 1
    exact congrArg (closedRadialLaplacian ℓ 0 hℓ) (Subtype.ext he)
  rw [hact, neg_neg, ← radialGaussianColumnVelocity_eq_second ht x]
  exact radialGaussianColumnCurve_derivative ht x

end ArithCoh.Jorgenson.Degeneration.Spin
