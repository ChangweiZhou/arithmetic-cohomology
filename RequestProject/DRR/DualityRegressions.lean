module

public import RequestProject.DRR.ProjectAdapter
public import RequestProject.DRR.StExamples
public import RequestProject.Arith.ReversedDual
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Regressions for the ordinary reversed dual

The matrix-coordinate and integer computations inspect the differential itself. They would
fail if its minus sign were removed, although the differential-independent class tests would
still pass. The accepted codifferent-duality sources are unchanged.
-/

@[expose] public section

namespace ArithCoh.DRR

section Sign

variable {P0 P1 : Type*} [AddCommGroup P0] [AddCommGroup P1]

/-- The ordinary integral differential is exactly the accepted integral reversed differential. -/
theorem dualD_int_eq_zRevD (d : P0 →ₗ[ℤ] P1) : dualD d = ArithCoh.zRevD d := rfl

/-- Rank-one evaluation directly checks the negative transpose. -/
theorem dualD_rankOne_sign (a x : ℤ) :
    dualD (a • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) LinearMap.id x = -(a * x) := by
  simp

/-- This check distinguishes the negative from the positive transpose over the integers. -/
theorem dualD_rankOne_nonzero :
    dualD (2 • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) LinearMap.id 3 = -6 := by
  norm_num [dualD_apply_apply]

end Sign

/-- On coordinate forms and basis vectors, ordinary duality is the negative transpose matrix. -/
theorem dualD_matrix_entry {R : Type*} [CommRing R]
    {m n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix m n R) (i : m) (j : n) :
    dualD M.mulVecLin (LinearMap.proj i) (Pi.single j 1) = -M i j := by
  simp [Matrix.mulVecLin_apply, Matrix.mulVec_single_one]

/-- A non-diagonal matrix fixture over `ℤ`. -/
def regressionMatrix : Matrix (Fin 2) (Fin 2) ℤ := !![2, 3; 5, 7]

theorem dualD_matrix_offDiagonal :
    dualD regressionMatrix.mulVecLin (LinearMap.proj 0) (Pi.single 1 1) = -3 ∧
    dualD regressionMatrix.mulVecLin (LinearMap.proj 1) (Pi.single 0 1) = -5 := by
  constructor <;> rw [dualD_matrix_entry] <;> rfl

theorem lambdaClass_zero_dual {R K P0 P1 : Type*} [CommRing R] [IsDomain R]
    [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    [AddCommGroup P0] [Module R P0] [Module.Finite R P0] [Module.Projective R P0]
    [AddCommGroup P1] [Module R P1] [Module.Finite R P1] [Module.Projective R P1] :
    lambdaClass K (dualD (0 : P0 →ₗ[R] P1)) = lambdaClass K (0 : P0 →ₗ[R] P1) :=
  lambdaClass_dual 0

theorem lambdaClass_rankOne_dual (d : ℤ →ₗ[ℤ] ℤ) :
    lambdaClass ℚ (dualD d) = 1 := by
  rw [lambdaClass_dual]
  simp [lambdaClass, stClass_of_free]

theorem lambdaClass_matrix_dual :
    lambdaClass ℚ (dualD regressionMatrix.mulVecLin) =
      lambdaClass ℚ regressionMatrix.mulVecLin := lambdaClass_dual _

/-- The conditional endpoint works on an actual chain identity, not on assumed elementwise data. -/
theorem duality_identity_qiso {R K P0 P1 : Type*} [CommRing R] [IsDomain R]
    [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    [AddCommGroup P0] [Module R P0] [Module.Finite R P0] [Module.Projective R P0]
    [AddCommGroup P1] [Module R P1] [Module.Finite R P1] [Module.Projective R P1]
    (d : P0 →ₗ[R] P1) : lambdaClass K (dualD d) = lambdaClass K d :=
  lambdaClass_eq_of_duality_qiso (TwoTermHom.id (dualD d)) (isQuasiIso_id _)

end ArithCoh.DRR
