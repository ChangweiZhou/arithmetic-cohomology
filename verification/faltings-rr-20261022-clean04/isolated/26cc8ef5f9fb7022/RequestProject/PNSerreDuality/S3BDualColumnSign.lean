module

public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.Ring

/-! Column normalization for the existing dual total differential. The exponent
is computed in integers, so no negative exponent is lost in the retained tail.
At c+1=N the normalization is exactly the verified exterior-order sign. -/

@[expose] public section
namespace ArithCoh.PNSerre

/-- The unique column sign starting at one and satisfying the actual dual
row recurrence. The triangular number is a natural number, but subtraction
in the exponent is integer subtraction. -/
def s3bDualColumnSign (N m : ℕ) : ℤˣ :=
  ((m : ℤ) * N - (m.choose 2 : ℤ)).negOnePow

@[simp] theorem s3bDualColumnSign_zero (N : ℕ) : s3bDualColumnSign N 0 = 1 := by
  simp [s3bDualColumnSign]

/-- Adjacent retained columns have the sign required by the actual totG row. -/
theorem s3bDualColumnSign_succ (N m : ℕ) :
    s3bDualColumnSign N (m + 1) = ((N : ℤ) - m).negOnePow * s3bDualColumnSign N m := by
  have hc : (m + 1).choose 2 = m + m.choose 2 := by
    simpa only [Nat.choose_one_right] using Nat.choose_succ_succ m 1
  unfold s3bDualColumnSign
  rw [hc, Nat.cast_add, Nat.cast_add, Nat.cast_one]
  rw [show ((m : ℤ) + 1) * N - ((m : ℤ) + (m.choose 2 : ℤ)) =
    ((N : ℤ) - m) + ((m : ℤ) * N - (m.choose 2 : ℤ)) by ring]
  exact Int.negOnePow_add _ _

/-- Multiplying by the original horizontal sign cancels the column change. -/
theorem s3bDualColumnSign_recurrence (N m : ℕ) :
    s3bDualColumnSign N (m + 1) * ((N : ℤ) - m).negOnePow =
      s3bDualColumnSign N m := by
  rw [s3bDualColumnSign_succ]
  calc
    ((N : ℤ) - m).negOnePow * s3bDualColumnSign N m * ((N : ℤ) - m).negOnePow =
      (((N : ℤ) - m).negOnePow * ((N : ℤ) - m).negOnePow) * s3bDualColumnSign N m := by
        ac_rfl
    _ = _ := by rw [Int.units_mul_self, one_mul]

/-- In total degree m+p, the actual totG coefficient becomes the standard
Čech-total coefficient (-1)^p after this column normalization. -/
theorem s3bDualColumnSign_totalCoefficient (N m p : ℕ) :
    s3bDualColumnSign N (m + 1) * ((N : ℤ) - ((m : ℤ) + p)).negOnePow =
      (p : ℤ).negOnePow * s3bDualColumnSign N m := by
  rw [show (N : ℤ) - ((m : ℤ) + p) = ((N : ℤ) - m) - p by ring,
    Int.negOnePow_sub, ← mul_assoc, s3bDualColumnSign_recurrence, mul_comm]

/-- For relative curves, the actual column normalization at c=N-1 agrees
with the established exterior-order reversal, rather than an arbitrary unit. -/
theorem s3bDualColumnSign_codimension (N c : ℕ) (hc : c + 1 = N) :
    s3bDualColumnSign N c = ((c.choose 2 : ℕ) : ℤ).negOnePow := by
  subst N
  unfold s3bDualColumnSign
  rw [Int.negOnePow_sub]
  have he : Even ((c : ℤ) * (c + 1 : ℕ)) := by
    simpa only [Nat.cast_add, Nat.cast_one] using Int.even_mul_succ_self (c : ℤ)
  rw [Int.negOnePow_even _ he, one_mul]

/-- Its action in any coefficient ring is the same concrete signed power. -/
theorem s3bDualColumnSign_codimension_cast (R : Type*) [Ring R]
    (N c : ℕ) (hc : c + 1 = N) :
    ((s3bDualColumnSign N c : ℤ) : R) = (-1 : R) ^ (c * (c - 1) / 2) := by
  rw [s3bDualColumnSign_codimension N c hc, Int.cast_negOnePow_natCast,
    Nat.choose_two_right]

end ArithCoh.PNSerre
