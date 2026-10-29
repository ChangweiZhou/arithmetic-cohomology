module
public import RequestProject.Jorgenson.Degeneration.SpinRadialGaussianProfileDerivative
public import RequestProject.Jorgenson.Degeneration.SpinRadialGaussianFullDomain
public import RequestProject.Jorgenson.Degeneration.SpinRadialGaussianTimeContinuity

/-! # Operator-norm time derivatives of the actual Gaussian integral -/
@[expose] public noncomputable section
open MeasureTheory Filter Topology
namespace ArithCoh.Jorgenson.Degeneration.Spin

def radialGaussianProfileCurve (x t : ℝ) : RadialL2 →L[ℂ] RadialL2 :=
  (radialGaussianExp t x x : ℂ) • radialPolynomialGaussianOperator (1 / (4 * t)) x 0

theorem radialGaussianProfileCurve_hasDerivAt {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (radialGaussianProfileCurve x)
      (((radialGaussianExp t x x * (-1 / (2 * t)) : ℝ) : ℂ) •
          radialPolynomialGaussianOperator (1 / (4 * t)) x 0 +
        (radialGaussianExp t x x : ℂ) •
          ((-1 / (4 * t ^ 2) : ℝ) • -radialPolynomialGaussianOperator (1 / (4 * t)) x 2)) t := by
  have hc := (radialGaussianExp_time_hasDerivAt ht x x).ofReal_comp
  have hb := (hasDerivAt_const t (1 : ℝ)).div ((hasDerivAt_id t).const_mul 4)
    (by positivity : 4 * t ≠ 0)
  have hg := (radialPolynomialGaussianOperator_hasDerivAt (by positivity : 0 < 1 / (4 * t)) x 0).scomp t hb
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


def radialGaussianProfileVelocity (x t : ℝ) : RadialL2 →L[ℂ] RadialL2 :=
  ((radialGaussianExp t x x / (4 * t ^ 2) : ℝ) : ℂ) •
      radialPolynomialGaussianOperator (1 / (4 * t)) x 2 -
    ((radialGaussianExp t x x / (2 * t) : ℝ) : ℂ) •
      radialPolynomialGaussianOperator (1 / (4 * t)) x 0

theorem radialGaussianProfileCurve_derivative {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (radialGaussianProfileCurve x) (radialGaussianProfileVelocity x t) t := by
  convert radialGaussianProfileCurve_hasDerivAt ht x using 1
  simp only [radialGaussianProfileVelocity, RCLike.real_smul_eq_coe_smul (K := ℂ),
    smul_neg, smul_smul, sub_eq_add_neg, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_pow]
  have hcast (s : ℝ) : (RCLike.ofReal s : ℂ) = Complex.ofReal s := rfl
  simp only [hcast, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_neg,
    Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_pow]
  module




theorem radialProfileOperator_congr (p q : ℝ → ℂ) (hp : Continuous p) (hq : Continuous q)
    (hip : Integrable p) (hiq : Integrable q) (he : p = q) :
    radialProfileOperator p hp hip = radialProfileOperator q hq hiq := by
  subst q
  rfl

theorem radialGaussianProfile_normalization {t : ℝ} (ht : 0 < t) :
    radialGaussianExp t 0 0 = (Real.sqrt (4 * Real.pi * t))⁻¹ := by
  rw [← radialGaussianKernel_eq_exp ht, radialGaussianKernel_formula ht]
  simp only [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), neg_zero, zero_div, Real.exp_zero, mul_one]

theorem radialGaussianProfile_literal {t : ℝ} (ht : 0 < t) (r : ℝ) :
    (radialGaussianExp t 0 0 : ℂ) * radialPolynomialGaussian (1 / (4 * t)) 0 0 r =
      radialComplexGaussian t 0 r := by
  simp only [radialPolynomialGaussian, if_pos (by positivity : 0 < 1 / (4 * t)), pow_zero,
    one_mul, sub_zero, radialComplexGaussian, ← Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  rw [radialGaussianProfile_normalization ht, radialGaussianKernel_formula ht]
  congr 2
  ring

theorem radialGaussianProfileCurve_eq {t : ℝ} (ht : 0 < t) :
    radialGaussianProfileCurve 0 t = radialGaussianOperator t ht := by
  unfold radialGaussianProfileCurve radialPolynomialGaussianOperator
  rw [← radialProfileOperator_smul]
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  filter_upwards [radialProfileOperator_ae
      (fun r => (radialGaussianExp t 0 0 : ℂ) * radialPolynomialGaussian (1 / (4 * t)) 0 0 r)
      (continuous_const.mul (radialPolynomialGaussian_continuous (1 / (4 * t)) 0 0))
      ((radialPolynomialGaussian_class_integrable (1 / (4 * t)) 0 0).const_mul (radialGaussianExp t 0 0 : ℂ)) u,
    radialGaussianOperator_ae t ht u] with x h1 h2
  rw [h1, h2]
  apply integral_congr_ae
  exact ae_of_all _ fun y => by
    change ((radialGaussianExp t 0 0 : ℂ) * radialPolynomialGaussian (1 / (4 * t)) 0 0 (x - y)) * u y = _
    rw [radialGaussianProfile_literal ht, radialGaussian_origin_translation]

theorem radialGaussianProfile_second_literal {t : ℝ} (ht : 0 < t) (r : ℝ) :
    deriv (deriv (radialComplexGaussian t 0)) r =
      ((radialGaussianExp t 0 0 / (4 * t ^ 2) : ℝ) : ℂ) * radialPolynomialGaussian (1 / (4 * t)) 0 2 r -
      ((radialGaussianExp t 0 0 / (2 * t) : ℝ) : ℂ) * radialPolynomialGaussian (1 / (4 * t)) 0 0 r := by
  rw [radialComplexGaussian_second ht, (radialGaussianKernel_second_hasDerivAt ht 0 r).deriv]
  simp only [radialPolynomialGaussian, if_pos (by positivity : 0 < 1 / (4 * t)), pow_zero,
    one_mul, sub_zero, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
  apply congrArg Complex.ofReal
  rw [radialGaussianProfile_normalization ht, radialGaussianKernel_formula ht]
  simp only [sub_zero]
  have he : -r ^ 2 / (4 * t) = -(1 / (4 * t)) * r ^ 2 := by ring
  rw [he]
  ring

theorem radialGaussianProfileVelocity_eq_second {t : ℝ} (ht : 0 < t) :
    radialGaussianProfileVelocity 0 t = radialGaussianSecondOperator t ht := by
  unfold radialGaussianProfileVelocity radialGaussianSecondOperator radialPolynomialGaussianOperator
  rw [← radialProfileOperator_smul, ← radialProfileOperator_smul, ← radialProfileOperator_sub]
  apply radialProfileOperator_congr
  exact funext fun r => (radialGaussianProfile_second_literal ht r).symm

/-- The SAME actual Gaussian integral has the literal second-jet time derivative
in operator norm, rather than only a pointwise or weak kernel derivative. -/
theorem radialGaussianEvolution_operator_hasDerivAt {t : ℝ} (ht : 0 < t) :
    HasDerivAt radialGaussianEvolution (radialGaussianSecondOperator t ht) t := by
  have hh := radialGaussianProfileCurve_derivative ht 0
  rw [radialGaussianProfileVelocity_eq_second ht] at hh
  apply hh.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ht] with s hs
  rw [radialGaussianEvolution_positive hs, radialGaussianProfileCurve_eq hs]


theorem radialGaussianEvolution_apply_hasDerivAt {t : ℝ} (ht : 0 < t) (u : RadialL2) :
    HasDerivAt (fun s => radialGaussianEvolution s u) (radialGaussianSecondOperator t ht u) t := by
  let E := (ContinuousLinearMap.apply ℂ RadialL2 u).restrictScalars ℝ
  have hd := E.hasFDerivAt.comp_hasDerivAt t (radialGaussianEvolution_operator_hasDerivAt ht)
  simpa only [E, Function.comp_apply, ContinuousLinearMap.coe_restrictScalars,
    ContinuousLinearMap.apply_apply] using hd

theorem radialGaussianEvolution_mem_originalDomain (ℓ : ℝ) (hℓ : ℓ ≠ 0)
    {t : ℝ} (ht : 0 < t) (u : RadialL2) :
    radialGaussianEvolution t u ∈ (closedRadialLaplacian ℓ 0 hℓ).domain := by
  rw [radialGaussianEvolution_positive ht]
  exact radialGaussianOperator_full_original_domain ℓ hℓ ht u

theorem radialGaussianEvolution_original_action (ℓ : ℝ) (hℓ : ℓ ≠ 0)
    {t : ℝ} (ht : 0 < t) (u : RadialL2) :
    closedRadialLaplacian ℓ 0 hℓ
      ⟨radialGaussianEvolution t u, radialGaussianEvolution_mem_originalDomain ℓ hℓ ht u⟩ =
      -radialGaussianSecondOperator t ht u := by
  simpa only [radialGaussianEvolution_positive ht] using
    radialGaussianOperator_full_original_action ℓ hℓ ht u

/-- The literal actual Schur Gaussian integral is a classical strong solution
of the SAME original free radial Laplace heat equation for EVERY L² input. -/
theorem radialGaussianEvolution_original_heatEquation (ℓ : ℝ) (hℓ : ℓ ≠ 0)
    {t : ℝ} (ht : 0 < t) (u : RadialL2) :
    HasDerivAt (fun s => radialGaussianEvolution s u)
      (-(closedRadialLaplacian ℓ 0 hℓ
        ⟨radialGaussianEvolution t u, radialGaussianEvolution_mem_originalDomain ℓ hℓ ht u⟩)) t := by
  rw [radialGaussianEvolution_original_action ℓ hℓ ht u, neg_neg]
  exact radialGaussianEvolution_apply_hasDerivAt ht u

end ArithCoh.Jorgenson.Degeneration.Spin
