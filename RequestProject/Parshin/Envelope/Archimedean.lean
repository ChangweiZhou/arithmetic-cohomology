module
public import RequestProject.Parshin.Envelope.CauchyBinet
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic
set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped BigOperators ComplexConjugate Set.powersetCard
namespace ArithCoh.Parshin.Envelope

/-- The same full set of maximal minors controls the complex Gram determinant. -/
theorem gram_cauchy_binet {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℂ) :
    (A*A.conjTranspose).det = ∑ s : Set.powersetCard (Fin m) r,
      ((‖(A.submatrix id (selection s)).det‖^2 : ℝ) : ℂ) := by
  rw [rectangular_cauchy_binet]
  apply Finset.sum_congr rfl
  intro s _
  have he : A.conjTranspose.submatrix (selection s) id=(A.submatrix id (selection s)).conjTranspose := rfl
  rw [he,Matrix.det_conjTranspose]
  simpa only [Complex.ofReal_pow] using Complex.mul_conj' ((A.submatrix id (selection s)).det)

def minorMass {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℂ) : ℝ :=
  ∑ s : Set.powersetCard (Fin m) r, ‖(A.submatrix id (selection s)).det‖^2

theorem real_gram_determinant {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℂ) :
    (A*A.conjTranspose).det.re=minorMass A := by
  rw [gram_cauchy_binet]
  unfold minorMass
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro s _
  exact Complex.ofReal_re _

theorem selected_minor_le_mass {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℂ)
    (s : Set.powersetCard (Fin m) r) :
    ‖(A.submatrix id (selection s)).det‖^2 ≤ minorMass A :=
  by
    unfold minorMass
    exact Finset.single_le_sum (f := fun t : Set.powersetCard (Fin m) r =>
      ‖(A.submatrix id (selection t)).det‖^2)
      (fun t _ => sq_nonneg _) (Finset.mem_univ s)

theorem minorMass_pos {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℂ)
    (s : Set.powersetCard (Fin m) r) (hs : (A.submatrix id (selection s)).det ≠ 0) :
    0 < minorMass A := by
  have hh := selected_minor_le_mass A s
  have hn := norm_pos_iff.mpr hs
  nlinarith

/-- In normalized Hermitian frames, the log determinant norm of the
quotient metric is -1/2 log det(AA*). -/
def logEnvelope {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℂ) : ℝ :=
  -(1/2)*Real.log (minorMass A)

theorem logEnvelope_le_selected {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℂ)
    (s : Set.powersetCard (Fin m) r) (hs : (A.submatrix id (selection s)).det ≠ 0) :
    logEnvelope A ≤ -Real.log ‖(A.submatrix id (selection s)).det‖ := by
  have hp := norm_pos_iff.mpr hs
  have hm := selected_minor_le_mass A s
  have hl := Real.log_le_log (sq_pos_of_pos hp) hm
  have he : Real.log (‖(A.submatrix id (selection s)).det‖^2)=
      2*Real.log ‖(A.submatrix id (selection s)).det‖ := by
    rw [pow_two,Real.log_mul (ne_of_gt hp) (ne_of_gt hp)]
    ring
  unfold logEnvelope
  rw [he] at hl
  linarith

/-- Adding squared-minor mass decreases the quotient determinant cost. -/
theorem logEnvelope_mass_monotone {r m n : ℕ}
    (A : Matrix (Fin r) (Fin m) ℂ) (B : Matrix (Fin r) (Fin n) ℂ)
    (hA : 0 < minorMass A) (h : minorMass A ≤ minorMass B) : logEnvelope B ≤ logEnvelope A := by
  have hl := Real.log_le_log hA h
  unfold logEnvelope
  linarith
/-- A precise soft-min estimate: the full squared-minor sum differs from
its largest summand by at most one half the logarithm of the number of minors.
This estimate alone does not assert a geometric tropicalization formula. -/
theorem logEnvelope_soft_min {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℂ)
    (s : Set.powersetCard (Fin m) r) (hs : (A.submatrix id (selection s)).det ≠ 0)
    (hmax : ∀ t : Set.powersetCard (Fin m) r,
      ‖(A.submatrix id (selection t)).det‖^2 ≤ ‖(A.submatrix id (selection s)).det‖^2) :
    -Real.log ‖(A.submatrix id (selection s)).det‖ -
        (1/2)*Real.log (Fintype.card (Set.powersetCard (Fin m) r) : ℝ) ≤ logEnvelope A ∧
    logEnvelope A ≤ -Real.log ‖(A.submatrix id (selection s)).det‖ := by
  letI : Nonempty (Set.powersetCard (Fin m) r) := ⟨s⟩
  have hp := norm_pos_iff.mpr hs
  have hn : 0 < (Fintype.card (Set.powersetCard (Fin m) r) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hm : minorMass A ≤ (Fintype.card (Set.powersetCard (Fin m) r) : ℝ) *
      ‖(A.submatrix id (selection s)).det‖^2 := by
    unfold minorMass
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
      Finset.sum_le_sum (fun t (_ : t ∈ Finset.univ) => hmax t)
  have hh := Real.log_le_log (minorMass_pos A s hs) hm
  rw [Real.log_mul (ne_of_gt hn) (ne_of_gt (sq_pos_of_pos hp))] at hh
  have he : Real.log (‖(A.submatrix id (selection s)).det‖^2)=
      2*Real.log ‖(A.submatrix id (selection s)).det‖ := by
    rw [pow_two,Real.log_mul (ne_of_gt hp) (ne_of_gt hp)]
    ring
  rw [he] at hh
  refine ⟨?_,logEnvelope_le_selected A s hs⟩
  unfold logEnvelope
  linarith

/-- The inverse Gram form has reciprocal determinant. Together with
quotientNorm_energy this is the algebraic determinant formula for the metric. -/
theorem inverse_gram_determinant {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℂ) :
    ((A*A.conjTranspose)⁻¹).det = (minorMass A : ℂ)⁻¹ := by
  rw [Matrix.det_nonsing_inv,Ring.inverse_eq_inv,gram_cauchy_binet]
  congr 1
  simp only [minorMass,Complex.ofReal_sum,Complex.ofReal_pow]
end ArithCoh.Parshin.Envelope
