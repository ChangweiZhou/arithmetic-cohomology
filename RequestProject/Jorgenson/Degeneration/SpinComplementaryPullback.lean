module
public import RequestProject.Jorgenson.Degeneration.ChartWeightedAdjointMultiplier
public import RequestProject.Jorgenson.Degeneration.SpinLogDbarPullback
public import Mathlib.Analysis.Calculus.FDeriv.Star

/-! Complementary Wirtinger covariance derived from the real derivative;
this is the missing coordinate derivative in the actual second-order comparison. -/
@[expose] public noncomputable section
namespace ArithCoh.Jorgenson.Degeneration
open ArithCoh.Archimedean
private theorem complementary_realLinear_apply (A : ℂ →L[ℝ] ℂ) (w : ℂ) :
    A w = (w.re : ℂ) * A 1 + (w.im : ℂ) * A Complex.I := by
  have hw : w = w.re • (1 : ℂ) + w.im • Complex.I := by
    simpa only [Complex.real_smul, mul_one] using (Complex.re_add_im w).symm
  calc
    A w = A (w.re • (1 : ℂ) + w.im • Complex.I) := congrArg A hw
    _ = _ := by
      rw [map_add, map_smul, map_smul]
      simp only [Complex.real_smul]

theorem chartComplementaryCoefficient_comp {f g : ℂ → ℂ} {z a : ℂ}
    (hf : DifferentiableAt ℝ f (g z)) (hg : HasDerivAt g a z) :
    chartComplementaryCoefficient (f ∘ g) z =
      chartComplementaryCoefficient f (g z) * a := by
  unfold chartComplementaryCoefficient
  rw [(hf.hasFDerivAt.comp z hg.complexToReal_fderiv).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply, smul_eq_mul, mul_one]
  rw [complementary_realLinear_apply _ a,
    complementary_realLinear_apply _ (a * Complex.I)]
  have ha : a = (a.re : ℂ) + (a.im : ℂ) * Complex.I := (Complex.re_add_im a).symm
  simp only [Complex.mul_I_re, Complex.mul_I_im, Complex.ofReal_neg]
  conv_rhs => rw [ha]
  ring_nf
  simp [Complex.I_sq]
  <;> ring

theorem chartComplementaryCoefficient_of_hasDerivAt {f : ℂ → ℂ} {z a : ℂ}
    (hf : HasDerivAt f a z) : chartComplementaryCoefficient f z = a := by
  unfold chartComplementaryCoefficient
  rw [hf.complexToReal_fderiv.fderiv]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply,
    smul_eq_mul, mul_one]
  have hi : Complex.I * (a * Complex.I) = -a := by
    calc
      _ = a * (Complex.I * Complex.I) := by ring
      _ = -a := by simp
  rw [hi]
  ring

theorem chartComplementaryCoefficient_exp (f : ℂ → ℂ) (w : ℂ)
    (hf : DifferentiableAt ℝ f (Complex.exp w)) :
    chartComplementaryCoefficient (f ∘ Complex.exp) w =
      chartComplementaryCoefficient f (Complex.exp w) * Complex.exp w :=
  chartComplementaryCoefficient_comp hf (Complex.hasDerivAt_exp w)
theorem chartComplementaryCoefficient_star (f : ℂ → ℂ) (z : ℂ) :
    chartComplementaryCoefficient (fun w => star (f w)) z = star (localDbar f z) := by
  unfold chartComplementaryCoefficient localDbar
  rw [fderiv_star]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    starL'_apply, dbarCoefficient_apply, star_mul, star_add, Complex.star_def,
    map_inv₀, map_ofNat, Complex.conj_I]
  ring

theorem chartComplementaryCoefficient_conjugate_exp (w : ℂ) :
    chartComplementaryCoefficient (fun z => star (Complex.exp z)) w = 0 := by
  rw [chartComplementaryCoefficient_star,
    localDbar_of_hasDerivAt (Complex.hasDerivAt_exp w), star_zero]

namespace Spin

theorem logHalfFrame_hasDerivAt (w : ℂ) :
    HasDerivAt logHalfFrame (logHalfFrame w / 2) w := by
  simpa only [logHalfFrame, id_eq, one_div, mul_one_div] using
    (Complex.hasDerivAt_exp (w / 2)).comp w ((hasDerivAt_id w).div_const (2 : ℂ))

theorem logCoefficient_complementary (f : ℂ → ℂ) (w : ℂ)
    (hf : DifferentiableAt ℝ f (Complex.exp w)) :
    chartComplementaryCoefficient (logCoefficient f) w =
      logHalfFrame w *
        (chartComplementaryCoefficient f (Complex.exp w) * Complex.exp w + f (Complex.exp w) / 2) := by
  have he : logCoefficient f = fun z => logHalfFrame z * f (Complex.exp z) := by
    funext z
    exact mul_comm _ _
  rw [he]
  change chartComplementaryCoefficient (fun z => logHalfFrame z * (f ∘ Complex.exp) z) w = _
  rw [chartComplementaryCoefficient_mul
    (logHalfFrame_hasDerivAt w).complexToReal_fderiv.differentiableAt
    (hf.comp w (Complex.hasDerivAt_exp w).complexToReal_fderiv.differentiableAt)]
  rw [chartComplementaryCoefficient_of_hasDerivAt (logHalfFrame_hasDerivAt w)]
  change logHalfFrame w / 2 * f (Complex.exp w) +
    logHalfFrame w * chartComplementaryCoefficient (f ∘ Complex.exp) w = _
  rw [chartComplementaryCoefficient_exp f w hf]
  ring
theorem weightedLogDerivative (F : ℂ → ℂ) (w : ℂ)
    (hF : DifferentiableAt ℝ F (Complex.exp w)) :
    chartComplementaryCoefficient
      (fun v => star (logHalfFrame v) * F (Complex.exp v)) w =
      star (logHalfFrame w) * Complex.exp w *
        chartComplementaryCoefficient F (Complex.exp w) := by
  have hs := (logHalfFrame_hasDerivAt w).complexToReal_fderiv.differentiableAt.star
  have hc := hF.comp w (Complex.hasDerivAt_exp w).complexToReal_fderiv.differentiableAt
  change chartComplementaryCoefficient
    (fun v => star (logHalfFrame v) * (F ∘ Complex.exp) v) w = _
  rw [chartComplementaryCoefficient_mul hs hc, chartComplementaryCoefficient_star,
    localDbar_of_hasDerivAt (logHalfFrame_hasDerivAt w), star_zero, zero_mul, zero_add,
    chartComplementaryCoefficient_exp F w hF]
  ring
end Spin
end ArithCoh.Jorgenson.Degeneration

