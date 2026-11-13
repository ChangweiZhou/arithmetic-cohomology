import FaltingsRRActualDualRowDeterminant

/-! SOURCE ONLY / UNCOMPILED. The particular cochain block calculation
for the EXISTING negative-transpose Serre determinant. The matrix equation
below is the literal chain adjoint equation, not a determinant or norm
compatibility premise. No replacement duality or cohomology model is defined. -/
noncomputable section
open scoped Classical
namespace ArithCoh.Faltings.RiemannRochConstruction

/-- Original cochain evaluation blocks cancel the paired image blocks.
The negative transpose contributes (-1)^r BEFORE its norm is taken. -/
theorem originalSerrePairedBlock_cancel
    {a b r : ℕ}
    (P0 : Matrix (Fin a) (Fin a) ℂ) (P1 : Matrix (Fin b) (Fin b) ℂ)
    (Z0 Z1 dD dP : Matrix (Fin r) (Fin r) ℂ)
    (X0 : Matrix (Fin a) (Fin r) ℂ) (X1 : Matrix (Fin r) (Fin b) ℂ)
    (hP1 : P1.det ≠ 0) (hZ1 : Z1.det ≠ 0) (hdP : dP.det ≠ 0)
    (hchain : dD.transpose * Z0 = -(Z1 * dP)) :
    ‖(Matrix.fromBlocks P0 X0 0 Z0).det‖ /
        ‖(Matrix.fromBlocks P1 0 X1 Z1).det‖ *
      ‖dD.det‖ / ‖dP.det‖ = ‖P0.det‖ / ‖P1.det‖ := by
  have hdet := congrArg Matrix.det hchain
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_neg, Matrix.det_mul] at hdet
  have hnorm := congrArg (fun z : ℂ => ‖z‖) hdet
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] at hnorm
  rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₁₂,
    norm_mul, norm_mul]
  have hnP : ‖P1.det‖ ≠ 0 := norm_ne_zero_iff.mpr hP1
  have hnZ : ‖Z1.det‖ ≠ 0 := norm_ne_zero_iff.mpr hZ1
  have hnd : ‖dP.det‖ ≠ 0 := norm_ne_zero_iff.mpr hdP
  field_simp [hnP, hnZ, hnd]
  have h := congrArg (fun x : ℝ => ‖P0.det‖ * x) hnorm
  convert h using 1 <;> ring

end ArithCoh.Faltings.RiemannRochConstruction
