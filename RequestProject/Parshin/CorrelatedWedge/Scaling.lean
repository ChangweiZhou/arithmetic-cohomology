import RequestProject.Parshin.CompactPlucker.NonCollapse
import RequestProject.Parshin.Petri_branch.Plucker

set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.CorrelatedWedge
open CompactPlucker

/-- Full increasing-subset norm, not the factorial-weighted ordered packet. -/
theorem packet_mass_mul {m r : ℕ} (A : Matrix (Fin m) (Fin r) ℂ)
    (M : Matrix (Fin r) (Fin r) ℂ) :
    packetMass (A*M)=‖M.det‖^2*packetMass A := by
  unfold packetMass Envelope.minorMass
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  have h : ((A*M).transpose.submatrix id (Envelope.selection s)).det=
      (A.transpose.submatrix id (Envelope.selection s)).det*M.det := by
    have ht : (A*M).transpose.submatrix id (Envelope.selection s)=
        (A.submatrix (Envelope.selection s) id*M).transpose := by
      ext i j
      simp [Matrix.mul_apply,Matrix.submatrix_apply,Matrix.transpose_apply,mul_comm]
    rw [ht,Matrix.det_transpose,Matrix.det_mul]
    rw [←Matrix.det_transpose (A.submatrix (Envelope.selection s) id)]
    rfl
  rw [h,norm_mul,mul_pow]
  ring

theorem packet_norm_mul {m r : ℕ} (A : Matrix (Fin m) (Fin r) ℂ)
    (M : Matrix (Fin r) (Fin r) ℂ) :
    packetNorm (A*M)=‖M.det‖*packetNorm A := by
  unfold packetNorm
  rw [packet_mass_mul,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs,
    abs_of_nonneg (norm_nonneg _)]

def canonicalScale (l : ℂ) : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![1,1,l]
def quadraticScale (l : ℂ) : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.diagonal ![1,1,1,l,l,l^2]
lemma canonical_scale_det (l : ℂ) : (canonicalScale l).det=l := by
  simp [canonicalScale,Matrix.det_diagonal,Fin.prod_univ_succ]
lemma quadratic_scale_det (l : ℂ) : (quadraticScale l).det=l^4 := by
  simp [quadraticScale,Matrix.det_diagonal,Fin.prod_univ_succ]
  ring

def correlatedCost {m : ℕ} (A : Matrix (Fin m) (Fin 3) ℂ)
    (B : Matrix (Fin m) (Fin 6) ℂ) : ℝ := packetNorm B/(packetNorm A)^4

/-- Cancellation is exact even when each individual packet collapses. -/
theorem correlated_scale_cancel {m : ℕ} (A : Matrix (Fin m) (Fin 3) ℂ)
    (B : Matrix (Fin m) (Fin 6) ℂ) (l : ℂ) (hl : l ≠ 0) :
    correlatedCost (A*canonicalScale l) (B*quadraticScale l)=correlatedCost A B := by
  unfold correlatedCost
  rw [packet_norm_mul,packet_norm_mul,canonical_scale_det,quadratic_scale_det,norm_pow,mul_pow]
  have h : ‖l‖^4 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hl)
  exact mul_div_mul_left _ _ h

/-- The squared exterior norm is the actual Hermitian Gram determinant. -/
theorem packet_gram {m r : ℕ} (A : Matrix (Fin m) (Fin r) ℂ) :
    (A.conjTranspose*A).det.re=packetMass A := by
  have h : A.transpose*A.transpose.conjTranspose=(A.conjTranspose*A).transpose := by
    ext i j
    simp [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.transpose_apply]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [packetMass,←Envelope.real_gram_determinant,h,Matrix.det_transpose]
end ArithCoh.Parshin.CorrelatedWedge
