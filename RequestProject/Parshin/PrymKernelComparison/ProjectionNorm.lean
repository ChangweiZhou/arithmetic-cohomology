import RequestProject.Parshin.PrymKernelComparison.Positivity

set_option autoImplicit false
noncomputable section
open scoped ComplexOrder
namespace ArithCoh.Parshin.PrymKernelComparison

/-- Gram determinant formula for the determinant norm of the identity
projection from graph coordinates to complement coordinates. -/
def projectionDetNorm {r s : ℕ} (HP : Matrix (Fin r) (Fin r) ℂ)
    (HW : Matrix (Fin s) (Fin s) ℂ) (T : Matrix (Fin r) (Fin s) ℂ) : ℝ :=
  Real.sqrt (HW.det.re / (graphGram HP HW T).det.re)

theorem projectionDetNorm_pos {r s : ℕ}
    (HP : Matrix (Fin r) (Fin r) ℂ) (HW : Matrix (Fin s) (Fin s) ℂ)
    (T : Matrix (Fin r) (Fin s) ℂ) (hP : HP.PosDef) (hW : HW.PosDef) :
    0 < projectionDetNorm HP HW T := by
  exact Real.sqrt_pos.mpr (div_pos (RCLike.pos_iff.mp hW.det_pos).1
    (RCLike.pos_iff.mp (graphGram_posDef HP HW T hP hW).det_pos).1)

theorem projectionDetNorm_le_one {r s : ℕ}
    (HP : Matrix (Fin r) (Fin r) ℂ) (HW : Matrix (Fin s) (Fin s) ℂ)
    (T : Matrix (Fin r) (Fin s) ℂ) (hP : HP.PosDef) (hW : HW.PosDef) :
    projectionDetNorm HP HW T ≤ 1 := by
  have hp : 0 < (graphGram HP HW T).det.re :=
    (RCLike.pos_iff.mp (graphGram_posDef HP HW T hP hW).det_pos).1
  have hd := det_le_det_add_posSemidef HW (T.conjTranspose*HP*T) hW
    (hP.posSemidef.conjTranspose_mul_mul_same T)
  have hh : HW.det.re ≤ (graphGram HP HW T).det.re := (RCLike.le_iff_re_im.mp hd).1
  apply Real.sqrt_le_one.mpr
  exact (div_le_iff₀ hp).mpr (by simpa using hh)

theorem gain_eq_negative_log_projection {r s : ℕ}
    (HP : Matrix (Fin r) (Fin r) ℂ) (HW : Matrix (Fin s) (Fin s) ℂ)
    (T : Matrix (Fin r) (Fin s) ℂ) (hP : HP.PosDef) (hW : HW.PosDef) :
    kernelGain HP HW T = -Real.log (projectionDetNorm HP HW T) := by
  have hp : 0 < (graphGram HP HW T).det.re :=
    (RCLike.pos_iff.mp (graphGram_posDef HP HW T hP hW).det_pos).1
  have hw : 0 < HW.det.re := (RCLike.pos_iff.mp hW.det_pos).1
  rw [kernelGain,projectionDetNorm,Real.log_sqrt (le_of_lt (div_pos hw hp)),
    Real.log_div (ne_of_gt hp) (ne_of_gt hw),Real.log_div (ne_of_gt hw) (ne_of_gt hp)]
  ring

/-- The real ratio of cometric determinants is the same kernel ratio. -/
theorem real_cometric_kernel_det_ratio {r s : ℕ}
    (B HP : Matrix (Fin r) (Fin r) ℂ) (C : Matrix (Fin r) (Fin s) ℂ)
    (HW : Matrix (Fin s) (Fin s) ℂ)
    (hB : IsUnit B) (hP : HP.PosDef) (hW : HW.PosDef) :
    (packetCometric B HP C HW).det.re / (detectorCometric B HP).det.re =
      (graphGram HP HW (B⁻¹*C)).det.re / HW.det.re := by
  have hb := RCLike.pos_iff.mp (detectorCometric_posDef B HP hB hP).det_pos
  have hw := RCLike.pos_iff.mp hW.det_pos
  have hm := RCLike.pos_iff.mp (packetCometric_posDef B HP C HW hB hP hW).det_pos
  have hk := RCLike.pos_iff.mp (graphGram_posDef HP HW (B⁻¹*C) hP hW).det_pos
  change 0 < (detectorCometric B HP).det.re ∧ (detectorCometric B HP).det.im = 0 at hb
  change 0 < HW.det.re ∧ HW.det.im = 0 at hw
  change 0 < (packetCometric B HP C HW).det.re ∧ (packetCometric B HP C HW).det.im = 0 at hm
  change 0 < (graphGram HP HW (B⁻¹*C)).det.re ∧ (graphGram HP HW (B⁻¹*C)).det.im = 0 at hk
  have h := congrArg Complex.re
    (cometric_kernel_det_cross_identity B HP C HW hB hP.isUnit hW.isUnit)
  simp only [Complex.mul_re,hw.2,hb.2,mul_zero,zero_mul,sub_zero] at h
  apply (div_eq_div_iff (ne_of_gt hb.1) (ne_of_gt hw.1)).mpr
  simpa only [mul_comm] using h

/-- The log determinant quotient-metric saving equals the negative log norm
of the determinant of the kernel projection. -/
theorem log_cometric_gain_eq_projection {r s : ℕ}
    (B HP : Matrix (Fin r) (Fin r) ℂ) (C : Matrix (Fin r) (Fin s) ℂ)
    (HW : Matrix (Fin s) (Fin s) ℂ)
    (hB : IsUnit B) (hP : HP.PosDef) (hW : HW.PosDef) :
    Real.log ((packetCometric B HP C HW).det.re /
      (detectorCometric B HP).det.re)/2 =
        -Real.log (projectionDetNorm HP HW (B⁻¹*C)) := by
  rw [real_cometric_kernel_det_ratio B HP C HW hB hP hW]
  exact gain_eq_negative_log_projection HP HW (B⁻¹*C) hP hW

/-- An arbitrary change of kernel frame pulls back the same prescribed
source metric; it does not prescribe a different kernel metric. -/
theorem kernel_frame_pullback {r s : ℕ}
    (HP : Matrix (Fin r) (Fin r) ℂ) (HW : Matrix (Fin s) (Fin s) ℂ)
    (T : Matrix (Fin r) (Fin s) ℂ) (S : Matrix (Fin s) (Fin s) ℂ) :
    (Matrix.fromRows (-T*S) S).conjTranspose * Matrix.fromBlocks HP 0 0 HW *
      Matrix.fromRows (-T*S) S = S.conjTranspose * graphGram HP HW T * S := by
  simp [Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
    Matrix.fromCols_mul_fromBlocks,Matrix.fromCols_mul_fromRows,graphGram,
    Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc]
  exact add_comm _ _

end ArithCoh.Parshin.PrymKernelComparison
