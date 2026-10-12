import RequestProject.Faltings.Calculus.DeterminantFrameReverse

/-!
# Faltings 1984 Theorem 1: conditional uniqueness of the determinant norm

Extend the prior framed Green construction from one insertion to *any
finite multiset of point occurrences*, represented by a list modulo
commuting adjacent inserts. This handles repeated points correctly.

For ANY other homogeneous candidate Hermitian norm respecting the SAME
geometric point-insertion maps and Green point-fibre factors, induction
from the empty divisor forces equality with the explicit construction
times ONE global constant. No metric or isometry is postulated for the
CONSTRUCTED norm; the insertion property is assumed here only for the
COMPETING norm in the usual uniqueness proof.

To identify this with full Theorem 1 the original geometric line/
insertion atlas and presentation/theta descent remain conditional.
-/

set_option autoImplicit false
noncomputable section

namespace ArithCoh.Faltings.Calculus

variable {P : Type*} [Fintype P] [DecidableEq P]

/-- An actual finite list of point occurrences, permitting repetition.
The weights forget the ordering, as a divisor must. -/
def greenDivisorOfList : List P → P → ℝ
  | [] => fun _ => 0
  | p :: ps => insertPointWeight (greenDivisorOfList ps) p

/-- The local swap generator for permutation-independence.
The source's repeated-point divisor weights are order independent. -/
theorem greenDivisorOfList_adjacent_swap
    (p q : P) (ps : List P) :
    greenDivisorOfList (p :: q :: ps) =
      greenDivisorOfList (q :: p :: ps) := by
  change insertPointWeight (insertPointWeight (greenDivisorOfList ps) q) p =
    insertPointWeight (insertPointWeight (greenDivisorOfList ps) p) q
  exact insertPointWeight_comm (greenDivisorOfList ps) q p

/-- A coordinate change under a point insertion sends the previously
chosen nonzero determinant frame to the new chosen frame. This is
derived from the explicit quotient scalar, not an isometry premise. -/
theorem greenDeterminantFrameInsertion_on_frame
    (frame : (P → ℝ) → ℂ)
    (hframe : ∀ D, frame D ≠ 0)
    (D : P → ℝ) (p : P) :
    greenDeterminantFrameInsertion frame D p (frame D) =
      frame (insertPointWeight D p) := by
  unfold greenDeterminantFrameInsertion
  field_simp [hframe D]

/-- Uniqueness UP TO ONE BASE NORMALIZATION along the entire finite
effective divisor semigroup (arbitrarily repeated point occurrences).
Only a candidate norm's ordinary complex homogeneity and insertion
property are assumed; the explicit constructed norm was proved
isometric independently in DeterminantFrameReverse. -/
theorem greenDeterminantFrameNorm_unique_on_finite_divisors
    (G : P → P → ℝ) (rho : P → ℝ)
    (hSym : ∀ p q, G p q = G q p)
    (frame : (P → ℝ) → ℂ)
    (hframe : ∀ D, frame D ≠ 0)
    (candidate : (P → ℝ) → ℂ → ℝ)
    (base : ℝ)
    (hBase :
      candidate (greenDivisorOfList []) (frame (greenDivisorOfList [])) =
        base * repeatedPointGreenNormScale G rho (greenDivisorOfList []))
    (hHomogeneous : ∀ (D : P → ℝ) (a z : ℂ),
      candidate D (a * z) = ‖a‖ * candidate D z)
    (hInsert : ∀ (D : P → ℝ) (p : P) (z : ℂ),
      candidate (insertPointWeight D p)
          (greenDeterminantFrameInsertion frame D p z) =
        candidate D z * Real.exp (greenInsertionFibreLog G rho D p))
    (ps : List P) (z : ℂ) :
    candidate (greenDivisorOfList ps) z =
      base * greenDeterminantFrameNorm G rho frame (greenDivisorOfList ps) z := by
  have hFrame :
      ∀ (xs : List P),
        candidate (greenDivisorOfList xs) (frame (greenDivisorOfList xs)) =
          base * repeatedPointGreenNormScale G rho (greenDivisorOfList xs) := by
    intro xs
    induction xs with
    | nil => exact hBase
    | cons p xs ih =>
        calc
          candidate (greenDivisorOfList (p :: xs))
              (frame (greenDivisorOfList (p :: xs))) =
              candidate (greenDivisorOfList xs) (frame (greenDivisorOfList xs)) *
                Real.exp (greenInsertionFibreLog G rho (greenDivisorOfList xs) p) := by
                  change candidate (insertPointWeight (greenDivisorOfList xs) p)
                    (frame (insertPointWeight (greenDivisorOfList xs) p)) = _
                  rw [← greenDeterminantFrameInsertion_on_frame frame hframe
                    (greenDivisorOfList xs) p]
                  exact hInsert (greenDivisorOfList xs) p (frame (greenDivisorOfList xs))
          _ = base * repeatedPointGreenNormScale G rho
                (greenDivisorOfList (p :: xs)) := by
                  rw [ih]
                  change base * repeatedPointGreenNormScale G rho (greenDivisorOfList xs) *
                    Real.exp (greenInsertionFibreLog G rho (greenDivisorOfList xs) p) =
                    base * repeatedPointGreenNormScale G rho
                      (insertPointWeight (greenDivisorOfList xs) p)
                  rw [repeatedPointGreenNormScale_insert G rho hSym]
                  ring
  let D := greenDivisorOfList ps
  have hcancel : (z / frame D) * frame D = z := by
    field_simp [hframe D]
  calc
    candidate D z = candidate D ((z / frame D) * frame D) := by rw [hcancel]
    _ = ‖z / frame D‖ * candidate D (frame D) := hHomogeneous D _ _
    _ = base * greenDeterminantFrameNorm G rho frame D z := by
      rw [norm_div, hFrame ps]
      unfold greenDeterminantFrameNorm
      ring

end ArithCoh.Faltings.Calculus
