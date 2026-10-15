import RequestProject.Faltings.RRVariation

/-!
# Faltings 1984, Theorem 4(c): nsmul scaling of the intersection pairing

Scalar-multiplication transport for the symmetric biadditive
`AdditiveIntersection.pair`, plus the polynomial RR expansion of
`rrQuadratic` along `E + n • d`. Used by the RR-to-Hodge coefficient
comparison.
-/

set_option autoImplicit false
noncomputable section

namespace ArithCoh.Faltings

variable {D : Type*} [AddCommGroup D]

theorem pair_nsmul_right
    (I : AdditiveIntersection D) (a b : D) (n : ℕ) :
    I.pair a (n • b) = (n : ℝ) * I.pair a b := by
  induction n with
  | zero =>
      simp only [zero_smul, I.zero_right, Nat.cast_zero, zero_mul]
  | succ n ih =>
      rw [succ_nsmul, I.add_right, ih]
      push_cast
      ring

theorem pair_nsmul_left
    (I : AdditiveIntersection D) (a b : D) (n : ℕ) :
    I.pair (n • a) b = (n : ℝ) * I.pair a b := by
  calc
    I.pair (n • a) b = I.pair b (n • a) := I.symm _ _
    _ = (n : ℝ) * I.pair b a := pair_nsmul_right I b a n
    _ = (n : ℝ) * I.pair a b := by rw [I.symm b a]

/-- Exactly the polynomial RR expansion along E + nD.
This is DERIVED from the existing symmetric biadditive pairing and the
RR quadratic expression, not introduced as a hypothesis. -/
theorem rrQuadratic_translate_nsmul
    (I : AdditiveIntersection D) (omega E d : D) (chiO : ℝ) (n : ℕ) :
    rrQuadratic I omega chiO (E + n • d) =
      (n : ℝ)^2 * I.pair d d / 2 +
        (n : ℝ) * (I.pair E d - I.pair d omega / 2) +
        rrQuadratic I omega chiO E := by
  have h := rrQuadratic_add I omega chiO E (n • d)
  have hED : I.pair E (n • d) = (n : ℝ) * I.pair E d :=
    pair_nsmul_right I E d n
  have hSelf :
      I.pair (n • d) ((n • d) - omega) =
        (n : ℝ)^2 * I.pair d d - (n : ℝ) * I.pair d omega := by
    rw [I.sub_right,
      pair_nsmul_left I d (n • d) n,
      pair_nsmul_right I d d n,
      pair_nsmul_left I d omega n]
    ring
  rw [hED, hSelf] at h
  linarith

end ArithCoh.Faltings
