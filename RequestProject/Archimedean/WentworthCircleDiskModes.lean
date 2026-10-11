module

public import RequestProject.Archimedean.WentworthCircleAbsDGraph
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.Calculus.Deriv.Pow

set_option autoImplicit false

/-!
# Geometric disk modes and the outward normal derivative

`diskMode n ε z` is a genuine harmonic polynomial in the Euclidean complex
plane for each nonzero radius ε. Positive and negative frequencies use
holomorphic and antiholomorphic polynomials respectively. On the radius-ε
circle its boundary value is `exp(I*n*θ)` and its increasing-radial derivative
is `(abs(n)/ε) exp(I*n*θ)`. This is the outward normal for the disk, not for
its complement. No global punctured-surface extension is assumed.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthCircle

open InnerProductSpace MeasureTheory
open scoped ComplexConjugate

/-- The total geometric boundary length, with the normalization used in §3. -/
theorem arcLength_univ (ε : ℝ) (hε : 0 ≤ ε) :
    arcLength ε Set.univ = ENNReal.ofReal (2 * Real.pi * ε) := by
  rw [arcLength_eq ε hε]
  simp

/-- The circle period is 2π, so these are exactly the paper's `exp(i n θ)` modes. -/
theorem fourier_angle (n : ℤ) (θ : ℝ) :
    fourier n (θ : Angle) = Complex.exp (Complex.I * n * θ) := by
  rw [fourier_coe_apply]
  congr 1
  push_cast
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hp]

/-- The angular embedding parametrizes the unit Euclidean circle. -/
theorem norm_fourier_one (θ : Angle) : ‖fourier 1 θ‖ = 1 := Circle.norm_coe _

/-- Holomorphic / antiholomorphic polynomial extending the signed boundary mode. -/
def diskMode : ℤ → ℝ → ℂ → ℂ
  | .ofNat n, ε, z => (z / ε) ^ n
  | .negSucc n, ε, z => conj ((z / ε) ^ (n + 1))

/-- Harmonicity is proved for the actual Euclidean polynomial, including zero. -/
theorem diskMode_harmonic (n : ℤ) (ε : ℝ) (z : ℂ) :
    HarmonicAt (diskMode n ε) z := by
  cases n with
  | ofNat n => exact ((analyticAt_id.div_const (c := (ε : ℂ))).pow n).harmonicAt
  | negSucc n => exact ((analyticAt_id.div_const (c := (ε : ℂ))).pow (n + 1)).harmonicAt_conj

private theorem fourier_nat (m : ℕ) (θ : Angle) :
    fourier (m : ℤ) θ = (fourier 1 θ) ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.cast_succ, fourier_add, ih, pow_succ]

/-- Identification with the actual polar-coordinate Fourier mode. -/
theorem diskMode_polar (n : ℤ) (ε r : ℝ) (θ : Angle) :
    diskMode n ε ((r : ℂ) * fourier 1 θ) =
      ((r / ε) ^ n.natAbs : ℝ) • fourier n θ := by
  have hdiv : (r : ℂ) * fourier 1 θ / ε = (r / ε : ℝ) * fourier 1 θ := by
    push_cast
    ring
  cases n with
  | ofNat m =>
      change (((r : ℂ) * fourier 1 θ / ε) ^ m) =
        ((r / ε) ^ m : ℝ) • fourier (m : ℤ) θ
      rw [hdiv, fourier_nat]
      simp only [mul_pow, Complex.real_smul, Complex.ofReal_pow]
  | negSucc m =>
      change conj (((r : ℂ) * fourier 1 θ / ε) ^ (m + 1)) =
        ((r / ε) ^ (m + 1) : ℝ) • fourier (Int.negSucc m) θ
      rw [hdiv, Int.negSucc_eq, ← Nat.cast_succ, fourier_neg, fourier_nat]
      simp only [mul_pow, map_mul, map_pow, Complex.conj_ofReal,
        Complex.real_smul, Complex.ofReal_pow]

/-- Exact boundary values at positive radius, with no omitted normalization. -/
theorem diskMode_boundary (n : ℤ) (ε : ℝ) (hε : ε ≠ 0) (θ : Angle) :
    diskMode n ε ((ε : ℂ) * fourier 1 θ) = fourier n θ := by
  rw [diskMode_polar]
  simp [hε]

/-- The disk's outward normal is the increasing-radial direction. -/
theorem diskMode_outward_derivative (n : ℤ) (ε : ℝ) (hε : ε ≠ 0) (θ : Angle) :
    HasDerivAt (fun r : ℝ => diskMode n ε ((r : ℂ) * fourier 1 θ))
      ((frequency n / ε) • fourier n θ) ε := by
  simp_rw [diskMode_polar]
  convert (((hasDerivAt_id ε).div_const ε).pow n.natAbs).smul_const (fourier n θ) using 1
  simp [frequency, hε, div_eq_mul_inv]

/-- Wentworth Remark 3.2 on each genuine disk boundary mode, εP_B(ε)=|V|. -/
theorem diskMode_scaled_outward_derivative (n : ℤ) (ε : ℝ) (hε : ε ≠ 0) (θ : Angle) :
    ε • deriv (fun r : ℝ => diskMode n ε ((r : ℂ) * fourier 1 θ)) ε =
      frequency n • fourier n θ := by
  rw [(diskMode_outward_derivative n ε hε θ).deriv, smul_smul]
  congr 1
  field_simp

/-- The actual radial normal derivative, as a continuous boundary function. -/
def diskNormalMap (n : ℤ) (ε : ℝ) (hε : ε ≠ 0) : C(Angle, ℂ) where
  toFun θ := deriv (fun r : ℝ => diskMode n ε ((r : ℂ) * fourier 1 θ)) ε
  continuous_toFun := by
    have heq : (fun θ : Angle =>
        deriv (fun r : ℝ => diskMode n ε ((r : ℂ) * fourier 1 θ)) ε) =
        fun θ => (frequency n / ε) • fourier n θ :=
      funext fun θ => (diskMode_outward_derivative n ε hε θ).deriv
    rw [heq]
    exact continuous_const.smul (fourier n).continuous

theorem diskNormalMap_eq (n : ℤ) (ε : ℝ) (hε : ε ≠ 0) :
    diskNormalMap n ε hε = ((frequency n / ε : ℝ) : ℂ) • fourier n := by
  ext θ
  change deriv (fun r : ℝ => diskMode n ε ((r : ℂ) * fourier 1 θ)) ε = _
  rw [(diskMode_outward_derivative n ε hε θ).deriv]
  simp [Complex.real_smul]

/-- L² class of the actual geometric normal derivative of the harmonic disk mode. -/
def diskNormalTrace (n : ℤ) (ε : ℝ) (hε : ε ≠ 0) : H :=
  ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ (diskNormalMap n ε hε)

/-- The geometric single-mode normal trace is identified with the constructed |V|,
not merely assigned the same eigenvalue by definition. -/
theorem diskNormalTrace_scaled (n : ℤ) (ε : ℝ) (hε : ε ≠ 0) :
    (ε : ℂ) • diskNormalTrace n ε hε = absD ⟨mode n, mode_mem_domain n⟩ := by
  have hm : ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ
      (fourier n : C(Angle, ℂ)) = mode n :=
    (congrFun (coe_fourierBasis (T := 2 * Real.pi)) n).symm
  rw [diskNormalTrace, diskNormalMap_eq, map_smul, hm, absD_mode, smul_smul]
  congr 1
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hε]

end ArithCoh.Archimedean.WentworthCircle

end
