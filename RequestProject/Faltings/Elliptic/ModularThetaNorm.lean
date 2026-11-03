module

public import RequestProject.Theta.Analytic.GenusOne
public import RequestProject.Theta.Analytic.ThetaMetric
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Faltings' `‖θ‖` in genus one and its transformation law (roadmap row E01, M20a)

Faltings, p. 416: `θ(τ, z) = Σ_n e^{πin²τ} e^{2πinz}` (Mathlib's `jacobiTheta₂ z τ`) and
`‖θ‖(a + ib, x + iy) = b^{1/4} e^{-πy²/b} |θ(a + ib, x + iy)|`.

Main results:
* `faltingsEllipticThetaNorm_eq_thetaNorm`: `‖θ‖` is the `g = 1` case of the theta package's
  `ArithCoh.Theta.thetaNorm`;
* invariance of `‖θ‖` under the theta transformations:
  `faltingsEllipticThetaNorm_inversion` (`(τ, z) ↦ (-1/τ, z/τ)`),
  `faltingsEllipticThetaNorm_add_two` (`τ ↦ τ + 2`),
  `faltingsEllipticThetaNorm_add_one_half` (`(τ, z) ↦ (τ + 1, z + 1/2)`),
  `faltingsEllipticThetaNorm_add_one`, `faltingsEllipticThetaNorm_add_tau` (the lattice
  `⟨1, τ⟩` in `z`).
-/

@[expose] public noncomputable section

open Complex
open scoped Real

namespace ArithCoh.Faltings.Elliptic

/-- Faltings' `‖θ‖(τ, z) = b^{1/4} e^{-πy²/b} |θ(τ, z)|`, `τ = a + ib`, `z = x + iy`. -/
def faltingsEllipticThetaNorm (τ z : ℂ) : ℝ :=
  τ.im ^ (1 / 4 : ℝ) * Real.exp (-π * z.im ^ 2 / τ.im) * ‖jacobiTheta₂ z τ‖

/-- `‖θ‖` is the genus-one instance of `ArithCoh.Theta.thetaNorm`. -/
theorem faltingsEllipticThetaNorm_eq_thetaNorm (τ z : ℂ) :
    faltingsEllipticThetaNorm τ z =
      ArithCoh.Theta.thetaNorm (Matrix.of fun _ _ => τ : Matrix (Fin 1) (Fin 1) ℂ)
        (fun _ => z) := by
  unfold faltingsEllipticThetaNorm ArithCoh.Theta.thetaNorm ArithCoh.Theta.thetaWeight
  rw [ArithCoh.Theta.riemannTheta_fin_one]
  have hdet : (ArithCoh.Theta.imMat (Matrix.of fun _ _ => τ : Matrix (Fin 1) (Fin 1) ℂ)).det =
      τ.im := by
    simp [ArithCoh.Theta.imMat, Matrix.det_unique]
  have hinv : (ArithCoh.Theta.imMat (Matrix.of fun _ _ => τ : Matrix (Fin 1) (Fin 1) ℂ))⁻¹ =
      Matrix.of fun _ _ => τ.im⁻¹ := by
    ext i j
    fin_cases i; fin_cases j
    simp [ArithCoh.Theta.imMat, Matrix.inv_subsingleton, Matrix.diagonal_apply_eq,
      Ring.inverse_eq_inv']
  rw [hdet, hinv]
  congr 3
  simp [ArithCoh.Theta.imVec, Matrix.mulVec, dotProduct]
  ring

theorem faltingsEllipticThetaNorm_nonneg {τ : ℂ} (hτ : 0 ≤ τ.im) (z : ℂ) :
    0 ≤ faltingsEllipticThetaNorm τ z := by
  unfold faltingsEllipticThetaNorm
  have := Real.rpow_nonneg hτ (1 / 4 : ℝ)
  positivity

/-- Lattice periodicity in `z`: `‖θ‖(τ, z + 1) = ‖θ‖(τ, z)`. -/
theorem faltingsEllipticThetaNorm_add_one (τ z : ℂ) :
    faltingsEllipticThetaNorm τ (z + 1) = faltingsEllipticThetaNorm τ z := by
  unfold faltingsEllipticThetaNorm
  rw [jacobiTheta₂_add_left]
  simp

/-- Lattice periodicity in `z`: `‖θ‖(τ, z + τ) = ‖θ‖(τ, z)` for `Im τ > 0`. -/
theorem faltingsEllipticThetaNorm_add_tau {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    faltingsEllipticThetaNorm τ (z + τ) = faltingsEllipticThetaNorm τ z := by
  unfold faltingsEllipticThetaNorm
  rw [jacobiTheta₂_add_left', norm_mul, Complex.norm_exp]
  have hre : (-π * I * (τ + 2 * z)).re = π * τ.im + 2 * π * z.im := by
    simp [Complex.mul_re, Complex.mul_im]
    ring
  rw [hre]
  have he : Real.exp (-π * (z + τ).im ^ 2 / τ.im) * Real.exp (π * τ.im + 2 * π * z.im) =
      Real.exp (-π * z.im ^ 2 / τ.im) := by
    rw [← Real.exp_add]
    congr 1
    simp only [Complex.add_im]
    field_simp
    ring
  calc τ.im ^ (1 / 4 : ℝ) * Real.exp (-π * (z + τ).im ^ 2 / τ.im) *
        (Real.exp (π * τ.im + 2 * π * z.im) * ‖jacobiTheta₂ z τ‖)
      = τ.im ^ (1 / 4 : ℝ) * (Real.exp (-π * (z + τ).im ^ 2 / τ.im) *
          Real.exp (π * τ.im + 2 * π * z.im)) * ‖jacobiTheta₂ z τ‖ := by ring
    _ = _ := by rw [he]

/-- `‖θ‖(τ + 2, z) = ‖θ‖(τ, z)`. -/
theorem faltingsEllipticThetaNorm_add_two (τ z : ℂ) :
    faltingsEllipticThetaNorm (τ + 2) z = faltingsEllipticThetaNorm τ z := by
  unfold faltingsEllipticThetaNorm
  rw [jacobiTheta₂_add_right]
  simp

/-- `θ(z + 1/2, τ + 1) = θ(z, τ)`. -/
theorem faltingsElliptic_jacobiTheta₂_add_one_half (z τ : ℂ) :
    jacobiTheta₂ (z + 1 / 2) (τ + 1) = jacobiTheta₂ z τ := by
  unfold jacobiTheta₂
  refine tsum_congr fun n => ?_
  unfold jacobiTheta₂_term
  have hev : Even (n * (n + 1)) := Int.even_mul_succ_self n
  obtain ⟨k, hk⟩ := hev
  have : 2 * π * I * n * (z + 1 / 2) + π * I * n ^ 2 * (τ + 1) =
      (2 * π * I * n * z + π * I * n ^ 2 * τ) + (k : ℂ) * (2 * π * I) := by
    have hk' : ((n : ℂ) * (n + 1)) = (k : ℂ) + k := by exact_mod_cast hk
    linear_combination (π * I) * hk'
  rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- `‖θ‖(τ + 1, z + 1/2) = ‖θ‖(τ, z)`. -/
theorem faltingsEllipticThetaNorm_add_one_half (τ z : ℂ) :
    faltingsEllipticThetaNorm (τ + 1) (z + 1 / 2) = faltingsEllipticThetaNorm τ z := by
  unfold faltingsEllipticThetaNorm
  rw [faltingsElliptic_jacobiTheta₂_add_one_half]
  simp

/-- The exponent identity behind the inversion law:
`Im(z/τ)² |τ|²/b + Im(z²/τ) = y²/b`. -/
theorem faltingsElliptic_inversion_exponent {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    -π * (z / τ).im ^ 2 / (-1 / τ).im + (π * I * z ^ 2 / τ).re = -π * z.im ^ 2 / τ.im := by
  have hτ0 : τ ≠ 0 := by rintro rfl; simp at hτ
  have hn : Complex.normSq τ ≠ 0 := (Complex.normSq_pos.2 hτ0).ne'
  have hb : τ.im ≠ 0 := hτ.ne'
  have h1 : (-1 / τ).im = τ.im / Complex.normSq τ := by
    simp [neg_div]
  have h2 : (z / τ).im = (z.im * τ.re - z.re * τ.im) / Complex.normSq τ := by
    simp [Complex.div_im]
    ring
  have h3 : (π * I * z ^ 2 / τ).re =
      -π * ((z.re ^ 2 - z.im ^ 2) * (-τ.im) + 2 * z.re * z.im * τ.re) / Complex.normSq τ := by
    simp [Complex.div_re, Complex.mul_re, Complex.mul_im, pow_two]
    ring
  rw [h1, h2, h3, Complex.normSq_apply]
  have hn' : τ.re * τ.re + τ.im * τ.im ≠ 0 := by rwa [← Complex.normSq_apply]
  field_simp
  ring

/-- **Theta inversion for `‖θ‖`**: `‖θ‖(-1/τ, z/τ) = ‖θ‖(τ, z)` for `Im τ > 0`. -/
theorem faltingsEllipticThetaNorm_inversion {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    faltingsEllipticThetaNorm (-1 / τ) (z / τ) = faltingsEllipticThetaNorm τ z := by
  have hτ0 : τ ≠ 0 := by rintro rfl; simp at hτ
  have hfe := jacobiTheta₂_functional_equation z τ
  have hs : (-I * τ) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; simp [hτ0]
  -- `θ(z/τ, -1/τ) = (-iτ)^{1/2} e^{πiz²/τ} θ(z, τ)`
  have hθ : jacobiTheta₂ (z / τ) (-1 / τ) =
      (-I * τ) ^ (1 / 2 : ℂ) * cexp (π * I * z ^ 2 / τ) * jacobiTheta₂ z τ := by
    have he : cexp (π * I * z ^ 2 / τ) * cexp (-π * I * z ^ 2 / τ) = 1 := by
      rw [← Complex.exp_add, ← Complex.exp_zero]; congr 1; ring
    rw [hfe]
    calc jacobiTheta₂ (z / τ) (-1 / τ)
        = ((-I * τ) ^ (1 / 2 : ℂ) * (1 / (-I * τ) ^ (1 / 2 : ℂ))) *
            (cexp (π * I * z ^ 2 / τ) * cexp (-π * I * z ^ 2 / τ)) *
            jacobiTheta₂ (z / τ) (-1 / τ) := by rw [he, mul_one_div_cancel hs]; ring
      _ = _ := by ring
  have hnorm_s : ‖(-I * τ) ^ (1 / 2 : ℂ)‖ = ‖τ‖ ^ (1 / 2 : ℝ) := by
    have := Complex.norm_cpow_real (-I * τ) (1 / 2 : ℝ)
    push_cast at this
    rw [this, norm_mul, norm_neg, Complex.norm_I, one_mul]
  have him : (-1 / τ).im = τ.im / ‖τ‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]; simp [neg_div]
  have hnτ : 0 < ‖τ‖ := norm_pos_iff.2 hτ0
  have hpow : (-1 / τ).im ^ (1 / 4 : ℝ) * ‖τ‖ ^ (1 / 2 : ℝ) = τ.im ^ (1 / 4 : ℝ) := by
    rw [him, Real.div_rpow hτ.le (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul hnτ.le]
    norm_num
    field_simp
  unfold faltingsEllipticThetaNorm
  rw [hθ, norm_mul, norm_mul, hnorm_s, Complex.norm_exp]
  have hexp := faltingsElliptic_inversion_exponent hτ z
  calc (-1 / τ).im ^ (1 / 4 : ℝ) * Real.exp (-π * (z / τ).im ^ 2 / (-1 / τ).im) *
        (‖τ‖ ^ (1 / 2 : ℝ) * Real.exp (π * I * z ^ 2 / τ).re * ‖jacobiTheta₂ z τ‖)
      = ((-1 / τ).im ^ (1 / 4 : ℝ) * ‖τ‖ ^ (1 / 2 : ℝ)) *
          Real.exp (-π * (z / τ).im ^ 2 / (-1 / τ).im + (π * I * z ^ 2 / τ).re) *
          ‖jacobiTheta₂ z τ‖ := by rw [Real.exp_add]; ring
    _ = _ := by rw [hpow, hexp]

end ArithCoh.Faltings.Elliptic
