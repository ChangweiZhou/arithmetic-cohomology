module

public import RequestProject.Jorgenson.ForwardSquareEpsteinSpectralDirichletBridge
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# The actual completed square Mellin function is the Epstein Gamma-factor

This is the source-level attachment required before turning the
independently obtained first Kronecker limit into the actual finite
value F(1)-1 of the constructed square completed Mellin function.

On the ORIGINAL convergence half-line s>1, the already checked
square spectral Dirichlet equality gives

  Z_sq(s) = (4*pi)^(-s)*Lambda_sq(s)/Gamma(s).

The new original-spectrum-to-Epstein bridge gives

  Z_sq(s) = (4*pi²)^(-s)*E_sq(s).

Using the TRUE complex-power factorization with positive real
bases and nonvanishing Gamma, cancellation yields

  Lambda_sq(s) = pi^(-s)*Gamma(s)*E_sq(s),

where neither Lambda nor E is DEFINED to equal the target. This
keeps all the 4*pi versus 4*pi² normalization explicit.

The finite-part derivative transfer at s=1 is a subsequent step.
No new branch, Lean/Lake compilation, or CI; uncompiled candidate.
-/

@[expose] public noncomputable section

open ArithCoh.Jorgenson.ForwardThetaGaussian

namespace ArithCoh.Jorgenson.ForwardSquareEpstein

/-- The actual Gamma factor multiplying the original square Epstein
Dirichlet function in the completed theta Mellin transform. -/
def squareMellinScale (z : ℂ) : ℂ :=
  (Real.pi : ℂ) ^ (-z) * Complex.Gamma z

theorem squareMellinScale_one :
    squareMellinScale 1 = (Real.pi : ℂ)⁻¹ := by
  simp [squareMellinScale, Complex.Gamma_one, Complex.cpow_neg_one]

/-- Correct separation of the ORIGINAL eigenvalue scale 4*pi²
from the square-theta Mellin scale 4*pi. -/
theorem squareEpstein_positive_scale_factor (s : ℂ) :
    (4 * (Real.pi : ℂ) ^ 2) ^ (-s) =
      (4 * (Real.pi : ℂ)) ^ (-s) *
        (Real.pi : ℂ) ^ (-s) := by
  have h := Complex.mul_cpow_ofReal_nonneg
    (by positivity : 0 ≤ 4 * Real.pi)
    Real.pi_pos.le (-s)
  convert h using 1 <;> push_cast <;> ring

/-- Genuine original theta-Mellin versus original square-Epstein
identity in the region of actual spectral convergence. No
analytic-continuation or eta-value premise is present. -/
theorem squareCompletedMellin_eq_originalEpstein
    (s : ℝ) (hs : 1 < s) :
    squareCompletedMellin (s : ℂ) =
      squareMellinScale (s : ℂ) *
        (originalSquareEpsteinSeries s : ℂ) := by
  let b : ℂ := (4 * (Real.pi : ℂ)) ^ (-(s : ℂ))
  let c : ℂ := (Real.pi : ℂ) ^ (-(s : ℂ))
  let E : ℂ := (originalSquareEpsteinSeries s : ℂ)
  let Γ : ℂ := Complex.Gamma (s : ℂ)
  let Λ : ℂ := squareCompletedMellin (s : ℂ)
  have hs0 : (s : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr
      (ne_of_gt (lt_trans zero_lt_one hs))
  have hΓ : Γ ≠ 0 := by
    apply Complex.Gamma_ne_zero_of_re_pos
    simpa only [Complex.ofReal_re] using
      (lt_trans zero_lt_one hs)
  have hb0 : (4 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hb : b ≠ 0 :=
    (Complex.cpow_ne_zero_iff).mpr (Or.inl hb0)
  have heq : b * Λ / Γ = b * c * E := by
    calc
      _ = squareRegularizedZeta (s : ℂ) :=
        (squareRegularizedZeta_eq_completed hs0).symm
      _ = (4 * (Real.pi : ℂ) ^ 2) ^ (-(s : ℂ)) * E :=
        squareRegularizedZeta_eq_originalEpstein s hs
      _ = b * c * E := by
        rw [squareEpstein_positive_scale_factor]
        ring
  have hcancel : b * Λ = b * (squareMellinScale (s : ℂ) * E) := by
    calc
      b * Λ = (b * Λ / Γ) * Γ := by
        rw [div_mul_cancel₀ _ hΓ]
      _ = (b * c * E) * Γ :=
        congrArg (fun z : ℂ => z * Γ) heq
      _ = b * (squareMellinScale (s : ℂ) * E) := by
        dsimp [squareMellinScale, c, Γ]
        ring
  exact (mul_left_cancel₀ hb hcancel)

end ArithCoh.Jorgenson.ForwardSquareEpstein
