module

public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum

/-!
# Elliptic normalization: theta shifted to the two punctures

The pinned Mathlib already constructs the true Jacobi theta series and proves
its 1-periodicity and tau quasi-periodicity.  We use those theorems directly
to build the cocycle of the two-marked-point theta ratio.  The result is
independent of the as-yet-unformalized global plumbing matching equation.

NO theorem in this file asserts the Fay period expansion or the original,
unrestricted Jorgenson Theorem 2.4.  Kernel compilation is outstanding.
-/

@[expose] public noncomputable section

namespace ArithCoh.Jorgenson.ForwardElliptic

open Complex

/-- The zero of the standard theta_3 function, modulo the period lattice. -/
def halfPeriod (τ : ℂ) : ℂ := (1 + τ) / 2

/-- Theta translated so that the half-period zero occurs at P. -/
def markedTheta (τ P z : ℂ) : ℂ :=
  jacobiTheta₂ (z - P - halfPeriod τ) τ

/-- Its z derivative, reusing Mathlib's actual termwise differentiated series. -/
def markedThetaPrime (τ P z : ℂ) : ℂ :=
  jacobiTheta₂' (z - P - halfPeriod τ) τ

/-- Marked theta has exactly period 1 in the z variable. -/
theorem markedTheta_add_one (τ P z : ℂ) :
    markedTheta τ P (z + 1) = markedTheta τ P z := by
  unfold markedTheta
  rw [show z + 1 - P - halfPeriod τ =
    (z - P - halfPeriod τ) + 1 by ring,
    jacobiTheta₂_add_left]

/-- Its holomorphic z derivative has the same period 1. -/
theorem markedThetaPrime_add_one (τ P z : ℂ) :
    markedThetaPrime τ P (z + 1) = markedThetaPrime τ P z := by
  unfold markedThetaPrime
  rw [show z + 1 - P - halfPeriod τ =
    (z - P - halfPeriod τ) + 1 by ring,
    jacobiTheta₂'_add_left]

/-- Exact tau quasi-period, with a factor that remembers the marked point. -/
theorem markedTheta_add_tau (τ P z : ℂ) :
    markedTheta τ P (z + τ) =
      Complex.exp (-(Real.pi : ℂ) * Complex.I *
        (τ + 2 * (z - P - halfPeriod τ))) * markedTheta τ P z := by
  unfold markedTheta
  rw [show z + τ - P - halfPeriod τ =
    (z - P - halfPeriod τ) + τ by ring,
    jacobiTheta₂_add_left']

/-- The derivative transforms with the genuine inhomogeneous term -2*pi*i. -/
theorem markedThetaPrime_add_tau (τ P z : ℂ) :
    markedThetaPrime τ P (z + τ) =
      Complex.exp (-(Real.pi : ℂ) * Complex.I *
        (τ + 2 * (z - P - halfPeriod τ))) *
        (markedThetaPrime τ P z - 2 * (Real.pi : ℂ) * Complex.I *
          markedTheta τ P z) := by
  unfold markedThetaPrime markedTheta
  rw [show z + τ - P - halfPeriod τ =
    (z - P - halfPeriod τ) + τ by ring,
    jacobiTheta₂'_add_left']

/-- The raw ratio is a meromorphic function away from denominator zeros. -/
def thetaRatio (τ P Q z : ℂ) : ℂ :=
  markedTheta τ P z / markedTheta τ Q z

theorem thetaRatio_add_one (τ P Q z : ℂ) :
    thetaRatio τ P Q (z + 1) = thetaRatio τ P Q z := by
  unfold thetaRatio
  rw [markedTheta_add_one, markedTheta_add_one]

/-- Cross-multiplied automorphy, valid even when either theta vanishes.
The ratio's tau multiplier is exp(2*pi*i*(P-Q)). -/
theorem thetaRatio_tau_cross (τ P Q z : ℂ) :
    markedTheta τ P (z + τ) * markedTheta τ Q z =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (P - Q)) *
        markedTheta τ P z * markedTheta τ Q (z + τ) := by
  rw [markedTheta_add_tau τ P z, markedTheta_add_tau τ Q z]
  have hfactor :
      Complex.exp (-(Real.pi : ℂ) * Complex.I *
        (τ + 2 * (z - P - halfPeriod τ))) =
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (P - Q)) *
          Complex.exp (-(Real.pi : ℂ) * Complex.I *
            (τ + 2 * (z - Q - halfPeriod τ))) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [hfactor]
  ring

/-- The quotient has the claimed tau automorphy away from its pole divisor. -/
theorem thetaRatio_add_tau (τ P Q z : ℂ)
    (hQ : markedTheta τ Q z ≠ 0) :
    thetaRatio τ P Q (z + τ) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (P - Q)) *
        thetaRatio τ P Q z := by
  have hQshift : markedTheta τ Q (z + τ) ≠ 0 := by
    rw [markedTheta_add_tau]
    exact mul_ne_zero (Complex.exp_ne_zero _) hQ
  have hc := thetaRatio_tau_cross τ P Q z
  unfold thetaRatio
  field_simp [hQ, hQshift]
  convert hc using 1 <;> ring

/-- The normalized zero is at the marked point. This uses theta symmetry,
1-periodicity, tau quasi-periodicity and exp(-pi*i)=-1. -/
theorem markedTheta_at_marked_point (τ P : ℂ) :
    markedTheta τ P P = 0 := by
  let s : ℂ := halfPeriod τ
  have heq : (-s + 1) + τ = s := by
    dsimp [s, halfPeriod]
    ring
  have hp : τ + 2 * (-s + 1) = (1 : ℂ) := by
    dsimp [s, halfPeriod]
    ring
  have hexp : Complex.exp (-(Real.pi : ℂ) * Complex.I) = -1 := by
    rw [show -(Real.pi : ℂ) * Complex.I = -((Real.pi : ℂ) * Complex.I) by ring,
      Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  have hself : jacobiTheta₂ (-s) τ = -jacobiTheta₂ (-s) τ := by
    calc
      jacobiTheta₂ (-s) τ = jacobiTheta₂ s τ := jacobiTheta₂_neg_left s τ
      _ = jacobiTheta₂ ((-s + 1) + τ) τ := by rw [heq]
      _ = Complex.exp (-(Real.pi : ℂ) * Complex.I *
            (τ + 2 * (-s + 1))) * jacobiTheta₂ (-s + 1) τ :=
          jacobiTheta₂_add_left' (-s + 1) τ
      _ = -jacobiTheta₂ (-s) τ := by
        rw [hp, mul_one, hexp, jacobiTheta₂_add_left]
        ring
  have htwice : (2 : ℂ) * jacobiTheta₂ (-s) τ = 0 := by
    calc
      (2 : ℂ) * jacobiTheta₂ (-s) τ =
          jacobiTheta₂ (-s) τ - (-jacobiTheta₂ (-s) τ) := by ring
      _ = 0 := by rw [← hself]; ring
  have hz : jacobiTheta₂ (-s) τ = 0 :=
    (mul_eq_zero.mp htwice).resolve_left (by norm_num)
  simpa [markedTheta, s, sub_self] using hz

end ArithCoh.Jorgenson.ForwardElliptic
