module

public import RequestProject.Jorgenson.ForwardHumbertThetaFactorization
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Algebra.Ring.Int.Parity
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Tactic.Ring

/-!
# Integral half-shear phases and odd-sector cancellation

For c=-B/2+r/2 with integer r and w=(B+D)/4, the genuine theta
quadratic is B(m-n/2)^2+D(n/2)^2+r*m*n.
When r is even the full theta is theta3(B)theta3(D)+theta2(B)theta2(D).
When r is odd the *entire odd-n sector* cancels exactly, yielding
just theta3(B)theta3(D). Both branches have the same leading theta
limit as Im D tends to infinity. The full outer tsum reindexing for
this integer-shift family remains outside this uncompiled Lean source.
-/

@[expose] public noncomputable section

namespace ArithCoh.Jorgenson.ForwardHumbert

/-- Quadratic form after the integer A/B-cycle shear. -/
def integerShiftQuadratic (B D : ℂ) (r m n : ℤ) : ℂ :=
  adaptedThetaQuadratic B D m n +
    (r : ℂ) * (m : ℂ) * (n : ℂ)

/-- Even normal modes have no nontrivial shear phase. -/
theorem integerShiftQuadratic_even (B D : ℂ) (r l k : ℤ) :
    integerShiftQuadratic B D r (l + k) (2 * k) =
      B * (l : ℂ) ^ 2 + D * (k : ℂ) ^ 2 +
      ((2 * r * (l + k) * k : ℤ) : ℂ) := by
  unfold integerShiftQuadratic
  rw [adaptedThetaQuadratic_even]
  push_cast
  ring

/-- Odd normal modes have a half-integer Gaussian and a real integer phase. -/
theorem integerShiftQuadratic_odd (B D : ℂ) (r l k : ℤ) :
    integerShiftQuadratic B D r (l + k + 1) (2 * k + 1) =
      B * ((l : ℂ) + 1 / 2) ^ 2 +
      D * ((k : ℂ) + 1 / 2) ^ 2 +
      ((r * (l + k + 1) * (2 * k + 1) : ℤ) : ℂ) := by
  unfold integerShiftQuadratic
  rw [adaptedThetaQuadratic_odd]
  push_cast
  ring

/-- Integer phase in the exponent is exactly an integer power of -1. -/
theorem exp_piI_integer (n : ℤ) :
    Complex.exp ((Real.pi : ℂ) * Complex.I * (n : ℂ)) =
      (-1 : ℂ) ^ n := by
  rw [show (Real.pi : ℂ) * Complex.I * (n : ℂ) =
       (n : ℂ) * ((Real.pi : ℂ) * Complex.I) by ring]
  rw [Complex.exp_int_mul, Complex.exp_pi_mul_I]

/-- A change by an EVEN integer multiple of πi does not change a term. -/
theorem exp_two_piI_integer (n : ℤ) :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) = 1 := by
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) =
       (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by ring]
  rw [Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]

/-- Reflection of a half-integer lattice is an actual involution. -/
def halfIndexReflection : ℤ ≃ ℤ where
  toFun := fun l => -l-1
  invFun := fun l => -l-1
  left_inv := by intro l; dsimp; ring
  right_inv := by intro l; dsimp; ring

/-- Reflection preserves the half-integer Gaussian square. -/
theorem reflected_half_square (l : ℤ) :
    (((halfIndexReflection l : ℤ) : ℂ) + 1 / 2) ^ 2 =
      ((l : ℂ) + 1 / 2) ^ 2 := by
  change (((-l - 1 : ℤ) : ℂ) + 1 / 2) ^ 2 =
    ((l : ℂ) + 1 / 2) ^ 2
  push_cast
  ring

/-- General absolute-sum cancellation by a fixed-point-free reflection.
No finite truncation is assumed. -/
theorem tsum_zero_of_half_reflection (f : ℤ → ℂ)
    (hanti : ∀ l, f (halfIndexReflection l) = -f l) :
    (∑' l : ℤ, f l) = 0 := by
  have he : (∑' l : ℤ, f l) =
      (∑' l : ℤ, f (halfIndexReflection l)) := by
    exact (Equiv.tsum_eq halfIndexReflection f).symm
  have hh : (∑' l : ℤ, f l) = -(∑' l : ℤ, f l) := by
    calc
      _ = ∑' l : ℤ, f (halfIndexReflection l) := he
      _ = ∑' l : ℤ, -f l := tsum_congr hanti
      _ = -(∑' l : ℤ, f l) := tsum_neg
  have ht : (2 : ℂ) * (∑' l : ℤ, f l) = 0 := by
    have hs : (∑' l : ℤ, f l) + (∑' l : ℤ, f l) = 0 := by
      calc
        _ = -(∑' l : ℤ, f l) + (∑' l : ℤ, f l) :=
          congrArg (fun z : ℂ => z + (∑' l : ℤ, f l)) hh
        _ = 0 := neg_add_cancel _
    simpa only [two_mul] using hs
  exact (mul_eq_zero.mp ht).resolve_left (by norm_num)


/-- The literal odd-n layer of the shifted genus-two theta sum. -/
def shiftedOddLayer (B D : ℂ) (r j l : ℤ) : ℂ :=
  Complex.exp ((Real.pi : ℂ) * Complex.I *
    integerShiftQuadratic B D r (l + j + 1) (2 * j + 1))

/-- When the integral shear r is odd, the reflected odd-n summand
changes sign. The integer phase difference is itself odd. -/
theorem shiftedOddLayer_reflection (B D : ℂ) (r j l : ℤ)
    (hr : Odd r) :
    shiftedOddLayer B D r j (halfIndexReflection l) =
      -shiftedOddLayer B D r j l := by
  let delta : ℤ := r * (-2 * l - 1) * (2 * j + 1)
  have hoddLeft : Odd (-2 * l - 1) := ⟨-l-1, by ring⟩
  have hoddRight : Odd (2 * j + 1) := ⟨j, by ring⟩
  have hodd : Odd delta := by
    dsimp [delta]
    exact (Int.odd_mul).mpr
      ⟨(Int.odd_mul).mpr ⟨hr, hoddLeft⟩, hoddRight⟩
  have hQ :
      integerShiftQuadratic B D r (halfIndexReflection l + j + 1)
        (2 * j + 1) =
      integerShiftQuadratic B D r (l + j + 1) (2 * j + 1) +
        (delta : ℂ) := by
    dsimp [halfIndexReflection, delta, integerShiftQuadratic,
      adaptedThetaQuadratic, adaptedNormalPeriod]
    push_cast
    ring
  unfold shiftedOddLayer
  have hphase : (-1 : ℂ) ^ delta = -1 := by
    rw [neg_one_zpow_eq_ite, if_neg (Int.not_even_iff_odd.mpr hodd)]
  rw [hQ, mul_add, Complex.exp_add, exp_piI_integer delta, hphase]
  ring

/-- Every odd normal Fourier layer vanishes for an ODD integral
symplectic shear. This is an actual infinite-tSum reindexing lemma;
its analytic absolute convergence follows separately from positive
imaginary quadratic form, just as in the unshifted source. -/
theorem shiftedOddLayer_tsum_zero (B D : ℂ) (r j : ℤ) (hr : Odd r) :
    (∑' l : ℤ, shiftedOddLayer B D r j l) = 0 := by
  exact tsum_zero_of_half_reflection
    (shiftedOddLayer B D r j)
    (fun l => shiftedOddLayer_reflection B D r j l hr)

end ArithCoh.Jorgenson.ForwardHumbert

