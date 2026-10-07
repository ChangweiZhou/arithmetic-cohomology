module
public import RequestProject.Parshin.PrymIndependent.HermitianPresentation
set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped BigOperators ComplexConjugate Set.powersetCard

namespace ArithCoh.Parshin.PrymIndependent

/-! Weighted complex Plücker mass from a supplied diagonal source cometric.
The weights and product coordinates are explicit inputs. No geometric Hodge
metric, stable lattice, or degeneration is identified by this module. -/

/-- A real diagonal source cometric, written in complex coordinates. -/
def diagonalCometric {m : ℕ} (w : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.diagonal (fun j => (w j : ℂ))

/-- The complete weighted maximal-minor mass. -/
def weightedMinorMass {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℂ)
    (w : Fin m → ℝ) : ℝ :=
  ∑ s : Set.powersetCard (Fin m) r,
    ‖(A.submatrix id (Envelope.selection s)).det‖ ^ 2 *
      ∏ j : Fin r, w (Envelope.selection s j)

/-- Selecting rows after diagonal scaling gives the corresponding selected
diagonal on the square adjoint minor. This is an actual matrix identity. -/
theorem selected_row_diagonal_identity {r m : ℕ}
    (A : Matrix (Fin r) (Fin m) ℂ) (w : Fin m → ℝ) (s : Fin r → Fin m) :
    (diagonalCometric w * A.conjTranspose).submatrix s id =
      Matrix.diagonal (fun j : Fin r => (w (s j) : ℂ)) *
        (A.submatrix id s).conjTranspose := by
  ext i j
  simp [diagonalCometric, Matrix.diagonal_mul, Matrix.submatrix_apply,
    Matrix.conjTranspose_apply]

/-- Diagonal-cometric Cauchy--Binet: every maximal minor receives the
product of its selected real cometric weights. -/
theorem weighted_gram_cauchy_binet {r m : ℕ}
    (A : Matrix (Fin r) (Fin m) ℂ) (w : Fin m → ℝ) :
    (sourceCometricGram A (diagonalCometric w)).det =
      ∑ s : Set.powersetCard (Fin m) r,
        ((‖(A.submatrix id (Envelope.selection s)).det‖ ^ 2 *
          ∏ j : Fin r, w (Envelope.selection s j) : ℝ) : ℂ) := by
  unfold sourceCometricGram
  rw [Matrix.mul_assoc, Envelope.rectangular_cauchy_binet]
  apply Finset.sum_congr rfl
  intro s hs
  rw [selected_row_diagonal_identity, Matrix.det_mul, Matrix.det_diagonal,
    Matrix.det_conjTranspose]
  let p := (A.submatrix id (Envelope.selection s)).det
  have hp : p * conj p = ((‖p‖ ^ 2 : ℝ) : ℂ) := by
    simpa only [Complex.ofReal_pow] using Complex.mul_conj' p
  change p * ((∏ j : Fin r, (w (Envelope.selection s j) : ℂ)) * conj p) = _
  rw [Complex.ofReal_mul, Complex.ofReal_prod]
  calc
    p * ((∏ j : Fin r, (w (Envelope.selection s j) : ℂ)) * conj p) =
        (p * conj p) * ∏ j : Fin r, (w (Envelope.selection s j) : ℂ) := by ring
    _ = _ := by rw [hp]

theorem real_weighted_gram_determinant {r m : ℕ}
    (A : Matrix (Fin r) (Fin m) ℂ) (w : Fin m → ℝ) :
    (sourceCometricGram A (diagonalCometric w)).det.re = weightedMinorMass A w := by
  rw [weighted_gram_cauchy_binet, Complex.re_sum]
  unfold weightedMinorMass
  apply Finset.sum_congr rfl
  intro s hs
  exact Complex.ofReal_re _

theorem weightedMinorMass_one {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℂ) :
    weightedMinorMass A (fun _ => 1) = Envelope.minorMass A := by
  simp [weightedMinorMass, Envelope.minorMass]

theorem weightedMinorMass_nonneg {r m : ℕ}
    (A : Matrix (Fin r) (Fin m) ℂ) (w : Fin m → ℝ) (hw : ∀ j, 0 ≤ w j) :
    0 ≤ weightedMinorMass A w := by
  unfold weightedMinorMass
  apply Finset.sum_nonneg
  intro s hs
  exact mul_nonneg (sq_nonneg _) (Finset.prod_nonneg (fun j hj => hw _))

theorem weighted_selected_minor_le_mass {r m : ℕ}
    (A : Matrix (Fin r) (Fin m) ℂ) (w : Fin m → ℝ) (hw : ∀ j, 0 ≤ w j)
    (s : Set.powersetCard (Fin m) r) :
    ‖(A.submatrix id (Envelope.selection s)).det‖ ^ 2 *
      (∏ j : Fin r, w (Envelope.selection s j)) ≤ weightedMinorMass A w := by
  unfold weightedMinorMass
  exact Finset.single_le_sum
    (f := fun t : Set.powersetCard (Fin m) r =>
      ‖(A.submatrix id (Envelope.selection t)).det‖ ^ 2 *
        ∏ j : Fin r, w (Envelope.selection t j))
    (fun t ht => mul_nonneg (sq_nonneg _) (Finset.prod_nonneg (fun j hj => hw _)))
    (Finset.mem_univ s)

/-- Strictly positive weights and one genuine nonzero maximal minor give
a positive weighted mass, so the logarithmic cost has its norm meaning. -/
theorem weightedMinorMass_pos {r m : ℕ}
    (A : Matrix (Fin r) (Fin m) ℂ) (w : Fin m → ℝ) (hw : ∀ j, 0 < w j)
    (s : Set.powersetCard (Fin m) r)
    (hs : (A.submatrix id (Envelope.selection s)).det ≠ 0) :
    0 < weightedMinorMass A w := by
  have hp : 0 < ‖(A.submatrix id (Envelope.selection s)).det‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr hs)
  have hprod : 0 < ∏ j : Fin r, w (Envelope.selection s j) :=
    Finset.prod_pos (fun j hj => hw _)
  exact lt_of_lt_of_le (mul_pos hp hprod)
    (weighted_selected_minor_le_mass A w (fun j => le_of_lt (hw j)) s)

theorem weighted_gram_det_re_pos {r m : ℕ}
    (A : Matrix (Fin r) (Fin m) ℂ) (w : Fin m → ℝ) (hw : ∀ j, 0 < w j)
    (s : Set.powersetCard (Fin m) r)
    (hs : (A.submatrix id (Envelope.selection s)).det ≠ 0) :
    0 < (sourceCometricGram A (diagonalCometric w)).det.re := by
  rw [real_weighted_gram_determinant]
  exact weightedMinorMass_pos A w hw s hs

theorem diagonal_cometric_logEnvelope {r m : ℕ}
    (A : Matrix (Fin r) (Fin m) ℂ) (w : Fin m → ℝ) :
    sourceCometricLogEnvelope A (diagonalCometric w) =
      -(1 / 2) * Real.log (weightedMinorMass A w) := by
  rw [sourceCometricLogEnvelope, real_weighted_gram_determinant]

end ArithCoh.Parshin.PrymIndependent
