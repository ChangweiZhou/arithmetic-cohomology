import RequestProject.Parshin.RationalCompensation.Arithmetic

set_option autoImplicit false
namespace ArithCoh.Parshin.RationalCompensation

def pellPair : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 => let p := pellPair n; (3*p.1+4*p.2, 2*p.1+3*p.2)

theorem pell_norm (n : ℕ) : (pellPair n).1^2 - 2*(pellPair n).2^2 = 1 := by
  induction n with
  | zero => norm_num [pellPair]
  | succ n ih => exact pell_step _ _ ih

/-- The Pell norm supplies an integral Bezout witness for the primitive
rational pair (U, 2W), without assuming coprimality. -/
theorem pell_primitive (n : ℕ) : Primitive (pellPair n).1 (2*(pellPair n).2) := by
  refine ⟨(pellPair n).1, -(pellPair n).2, ?_⟩
  nlinarith [pell_norm n]

theorem pell_odd_part (n : ℕ) :
    oddPart (pellPair n).1 (2*(pellPair n).2) = 2*(pellPair n).1^2-1 := by
  rw [oddPart_even, pell_norm, one_mul]
  have h := pell_norm n
  have hp : 0 ≤ (pellPair n).1^2 + 2*(pellPair n).2^2 := by positivity
  rw [abs_of_nonneg hp]
  linarith

end ArithCoh.Parshin.RationalCompensation
