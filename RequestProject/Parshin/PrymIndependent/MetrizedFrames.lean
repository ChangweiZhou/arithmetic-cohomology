module
public import RequestProject.Parshin.PrymIndependent.HermitianPresentation

set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped ComplexConjugate ComplexOrder

namespace ArithCoh.Parshin.PrymIndependent

/-! The quotient metric in a target frame and the scalar exterior norm are
different quantities. If `G = A * K * Aᴴ`, its inverse is the quotient metric
matrix in that frame. The full squared exterior norm also uses the target
metric `H`, and is `Re (det H * det G)`. Here `K` is a supplied source
cometric and `H` a supplied target metric. No geometric metric is constructed. -/

/-- The Gram matrix is covariant under a change of target coordinates. -/
theorem sourceCometricGram_target_transport {r m : ℕ}
    (A : Matrix (Fin r) (Fin m) ℂ) (K : Matrix (Fin m) (Fin m) ℂ)
    (Q : Matrix (Fin r) (Fin r) ℂ) :
    sourceCometricGram (Q * A) K =
      Q * sourceCometricGram A K * Q.conjTranspose := by
  simp only [sourceCometricGram, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- The quotient metric matrix in the chosen target frame.
Its interpretation as a positive quotient metric requires the positive
source cometric and full row rank hypotheses established in the previous module. -/
def targetFrameQuotientMetric {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℂ)
    (K : Matrix (Fin m) (Fin m) ℂ) : Matrix (Fin r) (Fin r) ℂ :=
  (sourceCometricGram A K)⁻¹

/-- The quotient metric changes covariantly as a target-frame matrix.
This is not an assertion that its determinant in every frame is the same scalar. -/
theorem targetFrameQuotientMetric_transport {r m : ℕ}
    (A : Matrix (Fin r) (Fin m) ℂ) (K : Matrix (Fin m) (Fin m) ℂ)
    (P Q : Matrix (Fin r) (Fin r) ℂ) (hPQ : P * Q = 1) :
    targetFrameQuotientMetric (Q * A) K =
      P.conjTranspose * targetFrameQuotientMetric A K * P := by
  simp only [targetFrameQuotientMetric, sourceCometricGram_target_transport,
    Matrix.mul_inv_rev, ← Matrix.conjTranspose_nonsing_inv,
    Matrix.inv_eq_left_inv hPQ, Matrix.mul_assoc]

theorem targetFrameQuotientMetric_posDef {r m : ℕ}
    (A : Matrix (Fin r) (Fin m) ℂ) (K : Matrix (Fin m) (Fin m) ℂ)
    (hK : K.PosDef) (hA : Function.Injective A.vecMul) :
    (targetFrameQuotientMetric A K).PosDef :=
  (sourceCometricGram_posDef A K hK hA).inv

/-- The squared exterior norm includes the determinant of the target metric.
It becomes the ordinary minor mass only in orthonormal source and target frames. -/
def metricMinorMass {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℂ)
    (K : Matrix (Fin m) (Fin m) ℂ) (H : Matrix (Fin r) (Fin r) ℂ) : ℝ :=
  (H.det * (sourceCometricGram A K).det).re

theorem metricMinorMass_orthonormal {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℂ) :
    metricMinorMass A 1 1 = Envelope.minorMass A := by
  simp only [metricMinorMass, Matrix.det_one, one_mul, sourceCometricGram_one,
    Envelope.real_gram_determinant]

/-- Full scalar exterior mass is invariant when source coordinates and cometric move together. -/
theorem metricMinorMass_source_transport {r m : ℕ}
    (A : Matrix (Fin r) (Fin m) ℂ) (K P Q : Matrix (Fin m) (Fin m) ℂ)
    (H : Matrix (Fin r) (Fin r) ℂ) (hPQ : P * Q = 1) :
    metricMinorMass (A * P) (Q * K * Q.conjTranspose) H =
      metricMinorMass A K H := by
  simp only [metricMinorMass, sourceCometricGram_transport A K P Q hPQ]

/-- The target metric has the usual Hermitian basis-change rule. -/
theorem targetMetric_transport_hermitian {r : ℕ}
    (H P : Matrix (Fin r) (Fin r) ℂ) (hH : H.IsHermitian) :
    (P.conjTranspose * H * P).IsHermitian :=
  Matrix.isHermitian_conjTranspose_mul_mul P hH

theorem targetMetric_transport_posDef {r : ℕ}
    (H P : Matrix (Fin r) (Fin r) ℂ) (hH : H.PosDef) (hP : IsUnit P) :
    (P.conjTranspose * H * P).PosDef := by
  simpa only [Matrix.star_eq_conjTranspose] using
    (Matrix.IsUnit.posDef_star_left_conjugate_iff hP).mpr hH

/-- Target Gram and metric determinant factors cancel under inverse frame changes. -/
theorem metric_determinant_target_transport {r m : ℕ}
    (A : Matrix (Fin r) (Fin m) ℂ) (K : Matrix (Fin m) (Fin m) ℂ)
    (H P Q : Matrix (Fin r) (Fin r) ℂ)
    (hPQ : P * Q = 1) (hQP : Q * P = 1) :
    (P.conjTranspose * H * P).det * (sourceCometricGram (Q * A) K).det =
      H.det * (sourceCometricGram A K).det := by
  have hDetPQ : P.det * Q.det = 1 := by
    rw [← Matrix.det_mul, hPQ, Matrix.det_one]
  have hStar : P.conjTranspose * Q.conjTranspose = 1 := by
    rw [← Matrix.conjTranspose_mul, hQP, Matrix.conjTranspose_one]
  have hDetStar : P.conjTranspose.det * Q.conjTranspose.det = 1 := by
    rw [← Matrix.det_mul, hStar, Matrix.det_one]
  rw [sourceCometricGram_target_transport]
  calc
    (P.conjTranspose * H * P).det *
        (Q * sourceCometricGram A K * Q.conjTranspose).det =
      (P.det * Q.det) * (P.conjTranspose.det * Q.conjTranspose.det) *
        (H.det * (sourceCometricGram A K).det) := by
          simp only [Matrix.det_mul]
          ring
    _ = H.det * (sourceCometricGram A K).det := by rw [hDetPQ, hDetStar]; simp

/-- Unlike the target-frame determinant alone, full exterior mass is a scalar
invariant under simultaneous target coordinate and target metric transport. -/
theorem metricMinorMass_target_transport {r m : ℕ}
    (A : Matrix (Fin r) (Fin m) ℂ) (K : Matrix (Fin m) (Fin m) ℂ)
    (H P Q : Matrix (Fin r) (Fin r) ℂ)
    (hPQ : P * Q = 1) (hQP : Q * P = 1) :
    metricMinorMass (Q * A) K (P.conjTranspose * H * P) =
      metricMinorMass A K H := by
  simp only [metricMinorMass, metric_determinant_target_transport A K H P Q hPQ hQP]

/-- Actual positivity requires positive source and target metrics and full row rank. -/
theorem metricMinorMass_pos {r m : ℕ}
    (A : Matrix (Fin r) (Fin m) ℂ) (K : Matrix (Fin m) (Fin m) ℂ)
    (H : Matrix (Fin r) (Fin r) ℂ) (hK : K.PosDef) (hH : H.PosDef)
    (hA : Function.Injective A.vecMul) : 0 < metricMinorMass A K H := by
  exact (RCLike.pos_iff.mp
    (mul_pos hH.det_pos (sourceCometricGram_posDef A K hK hA).det_pos)).1

/-- Logarithmic cost of the full metrized exterior norm. -/
def metricLogEnvelope {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℂ)
    (K : Matrix (Fin m) (Fin m) ℂ) (H : Matrix (Fin r) (Fin r) ℂ) : ℝ :=
  -(1 / 2) * Real.log (metricMinorMass A K H)

theorem metricLogEnvelope_orthonormal {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℂ) :
    metricLogEnvelope A 1 1 = Envelope.logEnvelope A := by
  simp only [metricLogEnvelope, metricMinorMass_orthonormal, Envelope.logEnvelope]

theorem metricLogEnvelope_source_transport {r m : ℕ}
    (A : Matrix (Fin r) (Fin m) ℂ) (K P Q : Matrix (Fin m) (Fin m) ℂ)
    (H : Matrix (Fin r) (Fin r) ℂ) (hPQ : P * Q = 1) :
    metricLogEnvelope (A * P) (Q * K * Q.conjTranspose) H =
      metricLogEnvelope A K H := by
  simp only [metricLogEnvelope, metricMinorMass_source_transport A K P Q H hPQ]

theorem metricLogEnvelope_target_transport {r m : ℕ}
    (A : Matrix (Fin r) (Fin m) ℂ) (K : Matrix (Fin m) (Fin m) ℂ)
    (H P Q : Matrix (Fin r) (Fin r) ℂ)
    (hPQ : P * Q = 1) (hQP : Q * P = 1) :
    metricLogEnvelope (Q * A) K (P.conjTranspose * H * P) =
      metricLogEnvelope A K H := by
  simp only [metricLogEnvelope, metricMinorMass_target_transport A K H P Q hPQ hQP]

end ArithCoh.Parshin.PrymIndependent
