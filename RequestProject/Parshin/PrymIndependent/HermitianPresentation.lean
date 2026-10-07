module
public import RequestProject.Parshin.Envelope.Archimedean
public import RequestProject.Parshin.Envelope.Finite
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Tactic

set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped BigOperators ComplexConjugate ComplexOrder

namespace ArithCoh.Parshin.PrymIndependent

/-! Matrix statements about the metric dependence of the archimedean envelope.
No identification with a geometric Hodge metric is assumed or asserted.
The source cometric below is the inverse matrix of a source Hermitian metric;
it is therefore transported contravariantly when source coordinates change. -/

/-- The Gram matrix formed using an explicitly supplied source cometric. -/
def sourceCometricGram {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℂ)
    (K : Matrix (Fin m) (Fin m) ℂ) : Matrix (Fin r) (Fin r) ℂ :=
  A * K * A.conjTranspose

/-- In orthonormal source coordinates the supplied cometric is the identity. -/
theorem sourceCometricGram_one {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℂ) :
    sourceCometricGram A 1 = A * A.conjTranspose := by
  simp [sourceCometricGram]

/-- A Hermitian source cometric gives a Hermitian target Gram matrix. -/
theorem sourceCometricGram_hermitian {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℂ)
    (K : Matrix (Fin m) (Fin m) ℂ) (hK : K.IsHermitian) :
    (sourceCometricGram A K).IsHermitian :=
  Matrix.isHermitian_mul_mul_conjTranspose A hK

/-- A positive source cometric gives a positive Gram matrix when the row map is injective. -/
theorem sourceCometricGram_posDef {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℂ)
    (K : Matrix (Fin m) (Fin m) ℂ) (hK : K.PosDef)
    (hA : Function.Injective A.vecMul) : (sourceCometricGram A K).PosDef :=
  hK.mul_mul_conjTranspose_same hA

/-- With these explicit positivity and rank hypotheses the determinant has positive real part. -/
theorem sourceCometricGram_det_re_pos {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℂ)
    (K : Matrix (Fin m) (Fin m) ℂ) (hK : K.PosDef)
    (hA : Function.Injective A.vecMul) : 0 < (sourceCometricGram A K).det.re := by
  exact (RCLike.pos_iff.mp (sourceCometricGram_posDef A K hK hA).det_pos).1

/-- Right-unitary source changes preserve the entire Gram matrix. -/
theorem gram_right_unitary {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℂ)
    (U : Matrix (Fin m) (Fin m) ℂ) (hU : U * U.conjTranspose = 1) :
    (A * U) * (A * U).conjTranspose = A * A.conjTranspose := by
  rw [Matrix.conjTranspose_mul]
  calc
    (A * U) * (U.conjTranspose * A.conjTranspose) =
        A * (U * U.conjTranspose) * A.conjTranspose := by
      simp only [Matrix.mul_assoc]
    _ = A * A.conjTranspose := by rw [hU, Matrix.mul_one]

/-- Cauchy--Binet turns Gram invariance into invariance of the full minor mass. -/
theorem minorMass_right_unitary {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℂ)
    (U : Matrix (Fin m) (Fin m) ℂ) (hU : U * U.conjTranspose = 1) :
    Envelope.minorMass (A * U) = Envelope.minorMass A := by
  rw [← Envelope.real_gram_determinant, ← Envelope.real_gram_determinant,
    gram_right_unitary A U hU]

/-- The logarithmic envelope is invariant under an orthonormal source change. -/
theorem logEnvelope_right_unitary {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℂ)
    (U : Matrix (Fin m) (Fin m) ℂ) (hU : U * U.conjTranspose = 1) :
    Envelope.logEnvelope (A * U) = Envelope.logEnvelope A := by
  simp only [Envelope.logEnvelope, minorMass_right_unitary A U hU]

/-- General source-coordinate covariance, with the cometric transported too.
`P * Q = 1` supplies the inverse coordinate transformation used here. -/
theorem sourceCometricGram_transport {r m : ℕ}
    (A : Matrix (Fin r) (Fin m) ℂ) (K P Q : Matrix (Fin m) (Fin m) ℂ)
    (hPQ : P * Q = 1) :
    sourceCometricGram (A * P) (Q * K * Q.conjTranspose) =
      sourceCometricGram A K := by
  have hstar : Q.conjTranspose * P.conjTranspose = 1 := by
    rw [← Matrix.conjTranspose_mul, hPQ, Matrix.conjTranspose_one]
  unfold sourceCometricGram
  rw [Matrix.conjTranspose_mul]
  calc
    A * P * (Q * K * Q.conjTranspose) * (P.conjTranspose * A.conjTranspose) =
        A * (P * Q) * K * (Q.conjTranspose * P.conjTranspose) *
          A.conjTranspose := by simp only [Matrix.mul_assoc]
    _ = A * K * A.conjTranspose := by rw [hPQ, hstar]; simp

/-- Transport preserves Hermitian symmetry of the source cometric. -/
theorem sourceCometric_transport_hermitian {m : ℕ}
    (K Q : Matrix (Fin m) (Fin m) ℂ) (hK : K.IsHermitian) :
    (Q * K * Q.conjTranspose).IsHermitian :=
  Matrix.isHermitian_mul_mul_conjTranspose Q hK

/-- With an invertible coordinate change, a positive source cometric stays positive. -/
theorem sourceCometric_transport_posDef {m : ℕ}
    (K Q : Matrix (Fin m) (Fin m) ℂ) (hK : K.PosDef) (hQ : IsUnit Q) :
    (Q * K * Q.conjTranspose).PosDef := by
  simpa only [Matrix.star_eq_conjTranspose] using
    (Matrix.IsUnit.posDef_star_right_conjugate_iff hQ).mpr hK

/-- The weighted determinant is unchanged when both coordinates and the metric move. -/
theorem sourceCometric_determinant_transport {r m : ℕ}
    (A : Matrix (Fin r) (Fin m) ℂ) (K P Q : Matrix (Fin m) (Fin m) ℂ)
    (hPQ : P * Q = 1) :
    (sourceCometricGram (A * P) (Q * K * Q.conjTranspose)).det =
      (sourceCometricGram A K).det := by
  rw [sourceCometricGram_transport A K P Q hPQ]

/-- Logarithmic determinant cost for the explicitly supplied source cometric. -/
def sourceCometricLogEnvelope {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℂ)
    (K : Matrix (Fin m) (Fin m) ℂ) : ℝ :=
  -(1 / 2) * Real.log (sourceCometricGram A K).det.re

theorem sourceCometricLogEnvelope_one {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℂ) :
    sourceCometricLogEnvelope A 1 = Envelope.logEnvelope A := by
  simp only [sourceCometricLogEnvelope, sourceCometricGram_one,
    Envelope.real_gram_determinant, Envelope.logEnvelope]

/-- General covariance also preserves the logarithmic cost; positivity is available
from `sourceCometricGram_det_re_pos` when the stated metric and rank hypotheses hold. -/
theorem sourceCometricLogEnvelope_transport {r m : ℕ}
    (A : Matrix (Fin r) (Fin m) ℂ) (K P Q : Matrix (Fin m) (Fin m) ℂ)
    (hPQ : P * Q = 1) :
    sourceCometricLogEnvelope (A * P) (Q * K * Q.conjTranspose) =
      sourceCometricLogEnvelope A K := by
  simp only [sourceCometricLogEnvelope, sourceCometricGram_transport A K P Q hPQ]

/-- The one-column integral presentation of the rank-one target. -/
def singletonPresentationZ : Matrix (Fin 1) (Fin 1) ℤ := fun _ _ => 1

/-- A redundant integral presentation of the same rank-one target. -/
def redundantPresentationZ : Matrix (Fin 1) (Fin 2) ℤ := fun _ _ => 1

/-- The corresponding one-column matrix in standard complex Hermitian coordinates. -/
def singletonPresentationC : Matrix (Fin 1) (Fin 1) ℂ := fun _ _ => 1

/-- The redundant matrix in its own standard complex Hermitian coordinates. -/
def redundantPresentationC : Matrix (Fin 1) (Fin 2) ℂ := fun _ _ => 1

theorem singletonPresentation_complex_cast :
    singletonPresentationZ.map (Int.castRingHom ℂ) = singletonPresentationC := by
  ext i j
  simp [singletonPresentationZ, singletonPresentationC, Matrix.map]

theorem redundantPresentation_complex_cast :
    redundantPresentationZ.map (Int.castRingHom ℂ) = redundantPresentationC := by
  ext i j
  simp [redundantPresentationZ, redundantPresentationC, Matrix.map]

theorem singletonPresentationZ_surjective :
    Function.Surjective singletonPresentationZ.mulVecLin := by
  intro v
  refine ⟨fun _ => v 0, ?_⟩
  ext i
  fin_cases i
  simp [singletonPresentationZ, Matrix.mulVecLin, Matrix.mulVec, dotProduct]

theorem redundantPresentationZ_surjective :
    Function.Surjective redundantPresentationZ.mulVecLin := by
  intro v
  refine ⟨![v 0, 0], ?_⟩
  ext i
  fin_cases i
  simp [redundantPresentationZ, Matrix.mulVecLin, Matrix.mulVec, dotProduct,
    Fin.sum_univ_succ]

/-- The two integer presentations have exactly the same integral image. -/
theorem presentations_same_integral_image :
    LinearMap.range singletonPresentationZ.mulVecLin =
      LinearMap.range redundantPresentationZ.mulVecLin := by
  rw [LinearMap.range_eq_top.mpr singletonPresentationZ_surjective,
    LinearMap.range_eq_top.mpr redundantPresentationZ_surjective]

theorem singletonPresentationZ_minorIdeal :
    Envelope.minorIdeal singletonPresentationZ = ⊤ := by
  apply (Ideal.eq_top_iff_one _).mpr
  apply Ideal.subset_span
  refine ⟨fun _ => 0, ?_⟩
  simp [singletonPresentationZ, Matrix.det_unique]

theorem redundantPresentationZ_minorIdeal :
    Envelope.minorIdeal redundantPresentationZ = ⊤ := by
  apply (Ideal.eq_top_iff_one _).mpr
  apply Ideal.subset_span
  refine ⟨fun _ => 0, ?_⟩
  simp [redundantPresentationZ, Matrix.det_unique]

/-- Their complete maximal-minor ideals coincide as well. -/
theorem presentations_same_minorIdeal :
    Envelope.minorIdeal singletonPresentationZ =
      Envelope.minorIdeal redundantPresentationZ := by
  rw [singletonPresentationZ_minorIdeal, redundantPresentationZ_minorIdeal]

theorem singletonPresentationC_minorMass :
    Envelope.minorMass singletonPresentationC = 1 := by
  rw [← Envelope.real_gram_determinant]
  simp [singletonPresentationC, Matrix.det_unique, Matrix.mul_apply,
    Matrix.conjTranspose_apply]

theorem redundantPresentationC_minorMass :
    Envelope.minorMass redundantPresentationC = 2 := by
  rw [← Envelope.real_gram_determinant]
  simp [redundantPresentationC, Matrix.det_unique, Matrix.mul_apply,
    Matrix.conjTranspose_apply]

/-- The redundant standard Hermitian presentation has a strictly smaller logarithmic cost. -/
theorem redundantPresentation_logEnvelope_lt :
    Envelope.logEnvelope redundantPresentationC <
      Envelope.logEnvelope singletonPresentationC := by
  have hlog : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  simp only [Envelope.logEnvelope, singletonPresentationC_minorMass,
    redundantPresentationC_minorMass, Real.log_one]
  linarith

/-- Equal integral image and equal determinant ideal do not determine standard minor mass. -/
theorem same_integral_image_different_minorMass :
    LinearMap.range singletonPresentationZ.mulVecLin =
        LinearMap.range redundantPresentationZ.mulVecLin ∧
      Envelope.minorIdeal singletonPresentationZ =
        Envelope.minorIdeal redundantPresentationZ ∧
      Envelope.minorMass singletonPresentationC ≠
        Envelope.minorMass redundantPresentationC := by
  refine ⟨presentations_same_integral_image, presentations_same_minorIdeal, ?_⟩
  rw [singletonPresentationC_minorMass, redundantPresentationC_minorMass]
  norm_num

end ArithCoh.Parshin.PrymIndependent
