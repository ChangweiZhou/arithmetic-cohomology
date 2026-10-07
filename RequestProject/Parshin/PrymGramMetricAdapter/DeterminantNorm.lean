import RequestProject.Parshin.PrymSeparating.GramScaling
import Mathlib.Analysis.Matrix.PosDef

set_option autoImplicit false

noncomputable section

open scoped ComplexOrder

namespace ArithCoh.Parshin.PrymGramMetricAdapter

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The unsquared determinant norm in the frame whose Gram matrix is `G`. -/
def determinantNorm (G : Matrix ι ι ℂ) : ℝ :=
  PrymSeparating.gramDeterminantNorm G

/-- The logarithm of the unsquared determinant norm. -/
def determinantLogNorm (G : Matrix ι ι ℂ) : ℝ :=
  Real.log (determinantNorm G)

/-- The Gram matrix after changing the frame by the column matrix `U`. -/
def basisCongruence (G U : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  U.conjTranspose * G * U

@[simp] theorem determinantNorm_eq_sqrt (G : Matrix ι ι ℂ) :
    determinantNorm G = Real.sqrt G.det.re := rfl

theorem determinantNorm_nonneg (G : Matrix ι ι ℂ) : 0 ≤ determinantNorm G :=
  Real.sqrt_nonneg _

/-- A Hermitian determinant is real; this follows directly from conjugate transpose. -/
theorem determinant_im_eq_zero {G : Matrix ι ι ℂ} (hG : G.IsHermitian) :
    G.det.im = 0 := by
  have hstar : star G.det = G.det := by
    rw [← Matrix.det_conjTranspose, hG.eq]
  have him := congrArg Complex.im hstar
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

theorem determinant_eq_ofReal {G : Matrix ι ι ℂ} (hG : G.IsHermitian) :
    G.det = (G.det.re : ℂ) := by
  apply Complex.ext
  · simp
  · simpa using determinant_im_eq_zero hG

theorem determinantReal_pos {G : Matrix ι ι ℂ} (hG : G.PosDef) : 0 < G.det.re := by
  exact (RCLike.pos_iff.mp hG.det_pos).1

theorem determinantNorm_pos {G : Matrix ι ι ℂ} (hG : G.PosDef) :
    0 < determinantNorm G :=
  Real.sqrt_pos.mpr (determinantReal_pos hG)

theorem determinantNorm_ne_zero {G : Matrix ι ι ℂ} (hG : G.PosDef) :
    determinantNorm G ≠ 0 := (determinantNorm_pos hG).ne'

theorem determinantNorm_sq {G : Matrix ι ι ℂ} (hG : G.PosDef) :
    determinantNorm G ^ 2 = G.det.re :=
  Real.sq_sqrt (determinantReal_pos hG).le

theorem determinantLogNorm_eq_half_log_det {G : Matrix ι ι ℂ} (hG : G.PosDef) :
    determinantLogNorm G = (1 / 2 : ℝ) * Real.log G.det.re := by
  rw [determinantLogNorm, determinantNorm_eq_sqrt,
    Real.log_sqrt (determinantReal_pos hG).le]
  ring

/-- Determinants of actual matrix congruences carry the square of the determinant norm. -/
theorem determinant_basisCongruence (G U : Matrix ι ι ℂ) :
    (basisCongruence G U).det = ((‖U.det‖ ^ 2 : ℝ) : ℂ) * G.det := by
  simp only [basisCongruence, Matrix.det_mul, Matrix.det_conjTranspose]
  rw [show star U.det * G.det * U.det = (star U.det * U.det) * G.det by ring]
  change ((starRingEnd ℂ) U.det * U.det) * G.det = _
  rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]

theorem determinantReal_congruence (G U : Matrix ι ι ℂ) :
    (basisCongruence G U).det.re = ‖U.det‖ ^ 2 * G.det.re := by
  rw [determinant_basisCongruence]
  simp [-Complex.ofReal_pow]

/-- Taking the square root gives the norm transformation, rather than its square. -/
theorem determinantNorm_congruence (G U : Matrix ι ι ℂ) :
    determinantNorm (basisCongruence G U) = ‖U.det‖ * determinantNorm G := by
  simp only [determinantNorm_eq_sqrt]
  rw [determinantReal_congruence, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

theorem basisCongruence_posDef {G : Matrix ι ι ℂ} (hG : G.PosDef)
    (U : Matrix ι ι ℂ) (hU : U.det ≠ 0) : (basisCongruence G U).PosDef := by
  apply hG.conjTranspose_mul_mul_same
  exact Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det U).mpr (isUnit_iff_ne_zero.mpr hU))

theorem basisCongruence_posDef_iff (G U : Matrix ι ι ℂ) (hU : U.det ≠ 0) :
    (basisCongruence G U).PosDef ↔ G.PosDef := by
  exact Matrix.IsUnit.posDef_star_left_conjugate_iff
    ((Matrix.isUnit_iff_isUnit_det U).mpr (isUnit_iff_ne_zero.mpr hU))

/-- For an invertible frame change, logarithmic norms change by `log ‖det U‖`. -/
theorem determinantLogNorm_congruence {G : Matrix ι ι ℂ} (hG : G.PosDef)
    (U : Matrix ι ι ℂ) (hU : U.det ≠ 0) :
    determinantLogNorm (basisCongruence G U) =
      Real.log ‖U.det‖ + determinantLogNorm G := by
  unfold determinantLogNorm
  rw [determinantNorm_congruence,
    Real.log_mul (norm_ne_zero_iff.mpr hU) (determinantNorm_ne_zero hG)]

/-- The determinant of a zero-dimensional Gram matrix is the empty product. -/
@[simp] theorem determinantNorm_isEmpty [IsEmpty ι] (G : Matrix ι ι ℂ) :
    determinantNorm G = 1 := by
  simp [determinantNorm_eq_sqrt, Matrix.det_isEmpty]

@[simp] theorem determinantLogNorm_isEmpty [IsEmpty ι] (G : Matrix ι ι ℂ) :
    determinantLogNorm G = 0 := by simp [determinantLogNorm]

omit [Fintype ι] in
theorem posDef_isEmpty [IsEmpty ι] (G : Matrix ι ι ℂ) : G.PosDef := by
  have hG : G = 1 := Subsingleton.elim _ _
  rw [hG]
  exact Matrix.PosDef.one

example (G : Matrix (Fin 0) (Fin 0) ℂ) : determinantNorm G = 1 := by simp
example (G : Matrix (Fin 0) (Fin 0) ℂ) : determinantLogNorm G = 0 := by simp

end ArithCoh.Parshin.PrymGramMetricAdapter
