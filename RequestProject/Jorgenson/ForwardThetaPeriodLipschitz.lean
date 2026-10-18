module

public import RequestProject.Jorgenson.ForwardGaussianLatticeMoment
public import RequestProject.Jorgenson.ForwardPeriodPerturbation
public import RequestProject.Jorgenson.ForwardOuterSeries
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# Forward Jorgenson: the actual theta-series period-variation consumer

Unlike a conditional statement about arbitrary convergent series, the
final theorem binds the summands to the explicit complex period block,
constructs the coercivity margin from its Schur coefficients, and obtains
absolute convergence of the perturbed infinite theta sum from a concrete
Gaussian majorant. No Fay-period expansion is postulated here.

This module is an uncompiled Lean draft. The analytic inequalities have
independent mathematical/numerical checks but require kernel elaboration.
-/

@[expose] public noncomputable section

open scoped Topology

namespace ArithCoh.Jorgenson.ForwardThetaGaussian

/-- Complex quadratic period block, with REAL input coordinates. -/
def thetaPeriodQuadratic (B c w : ℂ) (x y : ℝ) : ℂ :=
  ((x ^ 2 : ℝ) : ℂ) * B + ((2 * x * y : ℝ) : ℂ) * c +
    ((y ^ 2 : ℝ) : ℂ) * w

/-- The actual analytic exponent defining a genus-two theta summand. -/
def thetaPeriodExponent (B c w : ℂ) (x y : ℝ) : ℂ :=
  (Real.pi : ℂ) * Complex.I * thetaPeriodQuadratic B c w x y

/-- The imaginary period form is exactly the real part of i times the
complex quadratic exponent (times -pi). -/
theorem thetaPeriodQuadratic_im (B c w : ℂ) (x y : ℝ) :
    (thetaPeriodQuadratic B c w x y).im =
      x ^ 2 * B.im + 2 * x * y * c.im + y ^ 2 * w.im := by
  simp only [thetaPeriodQuadratic, Complex.add_im, Complex.im_ofReal_mul]

theorem thetaPeriodExponent_re (B c w : ℂ) (x y : ℝ) :
    (thetaPeriodExponent B c w x y).re =
      -Real.pi * (x ^ 2 * B.im + 2 * x * y * c.im + y ^ 2 * w.im) := by
  unfold thetaPeriodExponent
  rw [mul_assoc, Complex.re_ofReal_mul, Complex.I_mul_re,
    thetaPeriodQuadratic_im]
  ring

/-- Exact linearity of the theta exponent under perturbation of all three
independent entries of the symmetric period block. -/
theorem thetaPeriodExponent_add (B c w EB Ec Ew : ℂ) (x y : ℝ) :
    thetaPeriodExponent (B + EB) (c + Ec) (w + Ew) x y =
      thetaPeriodExponent B c w x y +
        thetaPeriodExponent EB Ec Ew x y := by
  unfold thetaPeriodExponent thetaPeriodQuadratic
  ring

/-- A symmetric 2x2 complex coefficient error of size delta has quadratic
norm at most 2 delta (x²+y²). -/
theorem thetaPeriodQuadratic_error_norm (EB Ec Ew : ℂ) (delta x y : ℝ)
    (hd : 0 ≤ delta) (hB : ‖EB‖ ≤ delta)
    (hc : ‖Ec‖ ≤ delta) (hw : ‖Ew‖ ≤ delta) :
    ‖thetaPeriodQuadratic EB Ec Ew x y‖ ≤
      2 * delta * (x ^ 2 + y ^ 2) := by
  let U : ℂ := ((x ^ 2 : ℝ) : ℂ) * EB
  let V : ℂ := ((2 * x * y : ℝ) : ℂ) * Ec
  let W : ℂ := ((y ^ 2 : ℝ) : ℂ) * Ew
  have hU : ‖U‖ ≤ delta * x ^ 2 := by
    calc
      ‖U‖ = x ^ 2 * ‖EB‖ := by
        simp [U, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (sq_nonneg x)]
      _ ≤ x ^ 2 * delta := mul_le_mul_of_nonneg_left hB (sq_nonneg x)
      _ = delta * x ^ 2 := by ring
  have hV : ‖V‖ ≤ delta * (x ^ 2 + y ^ 2) := by
    calc
      ‖V‖ = |2 * x * y| * ‖Ec‖ := by
        simp [V, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ delta * |2 * x * y| := by
        have h := mul_le_mul_of_nonneg_left hc (abs_nonneg (2 * x * y))
        nlinarith
      _ ≤ delta * (x ^ 2 + y ^ 2) :=
        mul_le_mul_of_nonneg_left (abs_two_mul_le_sq_add_sq x y) hd
  have hW : ‖W‖ ≤ delta * y ^ 2 := by
    calc
      ‖W‖ = y ^ 2 * ‖Ew‖ := by
        simp [W, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (sq_nonneg y)]
      _ ≤ y ^ 2 * delta := mul_le_mul_of_nonneg_left hw (sq_nonneg y)
      _ = delta * y ^ 2 := by ring
  change ‖U + V + W‖ ≤ 2 * delta * (x ^ 2 + y ^ 2)
  calc
    ‖U + V + W‖ ≤ (‖U‖ + ‖V‖) + ‖W‖ := by
      have h1 := norm_add_le (U + V) W
      have h2 := norm_add_le U V
      linarith
    _ ≤ delta * x ^ 2 + delta * (x ^ 2 + y ^ 2) + delta * y ^ 2 :=
      add_le_add (add_le_add hU hV) hW
    _ = 2 * delta * (x ^ 2 + y ^ 2) := by ring

/-- The coefficientwise complex perturbation produces a controlled
increment of the actual theta exponent. -/
theorem thetaPeriodExponent_error_norm (EB Ec Ew : ℂ) (delta x y : ℝ)
    (hd : 0 ≤ delta) (hB : ‖EB‖ ≤ delta)
    (hc : ‖Ec‖ ≤ delta) (hw : ‖Ew‖ ≤ delta) :
    ‖thetaPeriodExponent EB Ec Ew x y‖ ≤
      Real.pi * (2 * delta) * (x ^ 2 + y ^ 2) := by
  have hblock := thetaPeriodQuadratic_error_norm EB Ec Ew delta x y hd hB hc hw
  calc
    ‖thetaPeriodExponent EB Ec Ew x y‖ =
        Real.pi * ‖thetaPeriodQuadratic EB Ec Ew x y‖ := by
      unfold thetaPeriodExponent
      rw [mul_assoc, norm_mul, norm_mul]
      simp [Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg Real.pi_pos.le]
    _ ≤ Real.pi * (2 * delta * (x ^ 2 + y ^ 2)) :=
      mul_le_mul_of_nonneg_left hblock Real.pi_pos.le
    _ = Real.pi * (2 * delta) * (x ^ 2 + y ^ 2) := by ring

/-- Explicit Schur coercivity supplies the real upper bound of the
complex exponent. -/
theorem thetaPeriodExponent_re_upper (B c w : ℂ) (a d k lambda x y : ℝ)
    (hB : B.im = a) (hc : c.im = a * d)
    (hw : w.im = a * d ^ 2 + k)
    (hlambda : 0 ≤ lambda) (ha : 2 * lambda ≤ a)
    (hk : (1 + 2 * d ^ 2) * lambda ≤ k) :
    (thetaPeriodExponent B c w x y).re ≤
      -Real.pi * lambda * (x ^ 2 + y ^ 2) := by
  have hform : x ^ 2 * B.im + 2 * x * y * c.im + y ^ 2 * w.im =
      modelImagQuadratic a d k x y := by
    rw [hB, hc, hw]
    unfold modelImagQuadratic
    ring
  have hquad := modelImagQuadratic_lower a d k lambda x y hlambda ha hk
  rw [thetaPeriodExponent_re, hform]
  simpa only [mul_assoc] using
    (mul_le_mul_of_nonpos_left hquad (neg_nonpos.mpr Real.pi_pos.le))

/-- True pointwise complex theta-summand stability with a retained
Gaussian exponent, uniform in BOTH integer Fourier indices. -/
theorem thetaPeriodTerm_stability
    (B c w EB Ec Ew : ℂ) (a d k lambda delta x y : ℝ)
    (hB : B.im = a) (hc : c.im = a * d)
    (hw : w.im = a * d ^ 2 + k)
    (hlambda : 0 ≤ lambda) (ha : 2 * lambda ≤ a)
    (hk : (1 + 2 * d ^ 2) * lambda ≤ k)
    (hd : 0 ≤ delta) (hsmall : 4 * delta ≤ lambda)
    (heB : ‖EB‖ ≤ delta) (hec : ‖Ec‖ ≤ delta)
    (hew : ‖Ew‖ ≤ delta) :
    ‖Complex.exp (thetaPeriodExponent (B + EB) (c + Ec) (w + Ew) x y) -
      Complex.exp (thetaPeriodExponent B c w x y)‖ ≤
      (2 * Real.pi * delta * (x ^ 2 + y ^ 2)) *
        Real.exp (-Real.pi * (lambda / 2) * (x ^ 2 + y ^ 2)) := by
  have hQ : 0 ≤ x ^ 2 + y ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hz := thetaPeriodExponent_re_upper B c w a d k lambda x y
    hB hc hw hlambda ha hk
  have he := thetaPeriodExponent_error_norm EB Ec Ew delta x y hd heB hec hew
  have hcoeff : 0 ≤ 2 * delta := by linarith
  have hmargin : 2 * (2 * delta) ≤ lambda := by linarith
  have h := complexExp_gaussian_margin
    (thetaPeriodExponent B c w x y)
    (thetaPeriodExponent EB Ec Ew x y)
    lambda (2 * delta) (x ^ 2 + y ^ 2) hQ hcoeff hmargin hz he
  rw [thetaPeriodExponent_add] 
  convert h using 1 <;> ring

/-- Genuine complex theta summand, indexed in the same normal/transverse
order as the existing Fourier--Jacobi development. -/
def perturbedThetaSummand (B c w : ℂ) (p : ℤ × ℤ) : ℂ :=
  Complex.exp (thetaPeriodExponent B c w (p.2 : ℝ) (p.1 : ℝ))

/-- Identifies our period-coordinate exponent with the ALREADY CONSTRUCTED
Jacobi theta summand, rather than inventing a second theta function. -/
theorem perturbedThetaSummand_eq_pinchingTerm (B c w : ℂ) (p : ℤ × ℤ) :
    perturbedThetaSummand B c w p = pinchingTerm B c w p.2 p.1 := by
  unfold perturbedThetaSummand thetaPeriodExponent thetaPeriodQuadratic
  rw [pinchingTerm_eq_exp]
  congr 1
  push_cast
  ring

/-- Fully identified stability of the ACTUAL absolutely convergent
period-theta lattice sum.  The only smallness bound concerns the
independently verified complex period entry error delta. -/
theorem actualThetaPeriod_lipschitz
    (B c w EB Ec Ew : ℂ) (a d k delta : ℝ)
    (hB : B.im = a) (hc : c.im = a * d)
    (hw : w.im = a * d ^ 2 + k)
    (ha : 0 < a) (hk : 0 < k)
    (hd : 0 ≤ delta)
    (hsmall : 4 * delta ≤ modelSpectralMargin a d k)
    (heB : ‖EB‖ ≤ delta) (hec : ‖Ec‖ ≤ delta)
    (hew : ‖Ew‖ ≤ delta) :
    Summable (perturbedThetaSummand (B + EB) (c + Ec) (w + Ew)) ∧
      ‖(∑' p, perturbedThetaSummand (B + EB) (c + Ec) (w + Ew) p) -
        (∑' p, perturbedThetaSummand B c w p)‖ ≤
      2 * Real.pi * delta *
        thetaPeriodStabilityConstant (modelSpectralMargin a d k / 2) := by
  let lambda : ℝ := modelSpectralMargin a d k
  have hlambda : 0 < lambda := modelSpectralMargin_pos a d k ha hk
  have hbase : Summable (perturbedThetaSummand B c w) := by
    have hs := pinchingDouble_summable B c w a d k hB hc hw ha hk
    have heq : perturbedThetaSummand B c w =
        (fun p : ℤ × ℤ => pinchingTerm B c w p.2 p.1) := by
      funext p
      exact perturbedThetaSummand_eq_pinchingTerm B c w p
    rw [heq]
    exact hs
  have hpoint (p : ℤ × ℤ) :
      ‖perturbedThetaSummand (B + EB) (c + Ec) (w + Ew) p -
          perturbedThetaSummand B c w p‖ ≤
        2 * Real.pi * delta * latticeGaussianMoment2 (lambda / 2) p := by
    have hterm := thetaPeriodTerm_stability B c w EB Ec Ew a d k lambda delta
      (p.2 : ℝ) (p.1 : ℝ) hB hc hw hlambda.le
      (modelSpectralMargin_two_le a d k ha hk)
      (modelSpectralMargin_transverse_le a d k ha hk)
      hd hsmall heB hec hew
    rw [latticeGaussianMoment2_eq]
    unfold perturbedThetaSummand
    convert hterm using 1 <;> ring
  exact thetaLattice_stability_of_pointwise _ _ _ _
    (half_pos hlambda) hd hbase hpoint

end ArithCoh.Jorgenson.ForwardThetaGaussian
