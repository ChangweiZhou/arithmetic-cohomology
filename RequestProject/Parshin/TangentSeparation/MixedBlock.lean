module
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic
set_option autoImplicit false
@[expose] public section
namespace ArithCoh.Parshin.TangentSeparation

/-- Explicit point-motion and endpoint-signal columns. This definition is not
an identification with the derivative of a geometric Abel–Jacobi map. -/
def mixedBlock {K : Type*} [Field K] (p q uP uQ : K) : Matrix (Fin 3) (Fin 3) K :=
  !![-1/(2*uP), 1/(2*uQ), 0;
     -p/(2*uP), q/(2*uQ), 0;
     -p^2/(2*uP), q^2/(2*uQ), (q-p)/2]

theorem mixedBlock_determinant {K : Type*} [Field K] [CharZero K]
    (p q uP uQ : K) (hP : uP ≠ 0) (hQ : uQ ≠ 0) :
    Matrix.det (mixedBlock p q uP uQ) = -(q-p)^2/(8*uP*uQ) := by
  rw [Matrix.det_fin_three]
  simp [mixedBlock]
  field_simp
  <;> ring

theorem mixedBlock_determinant_ne_zero {K : Type*} [Field K] [CharZero K]
    (p q uP uQ : K) (hP : uP ≠ 0) (hQ : uQ ≠ 0) (hpq : p ≠ q) :
    Matrix.det (mixedBlock p q uP uQ) ≠ 0 := by
  rw [mixedBlock_determinant p q uP uQ hP hQ]
  exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 (sub_ne_zero.mpr hpq.symm)))
    (mul_ne_zero (mul_ne_zero (by norm_num) hP) hQ)

/-- Hodge frame changes preserve the determinant obstruction. -/
theorem mixedBlock_frame_change {K : Type*} [Field K] [CharZero K]
    (p q uP uQ : K) (hP : uP ≠ 0) (hQ : uQ ≠ 0) (hpq : p ≠ q)
    (B : Matrix (Fin 3) (Fin 3) K) (hB : Matrix.det B ≠ 0) :
    Matrix.det (B * mixedBlock p q uP uQ) ≠ 0 := by
  rw [Matrix.det_mul]
  exact mul_ne_zero hB (mixedBlock_determinant_ne_zero p q uP uQ hP hQ hpq)

/-- The residue denominator is stationary under the displayed first-order
coordinate relations. Fz is its central evaluated partial derivative. -/
theorem residue_first_order {K : Type*} [Field K] [CharZero K]
    (u Fz udot zdot : K) (hu : u ≠ 0)
    (hz : zdot = u) (hf : 2*u*udot = Fz*zdot) :
    udot = Fz/2 ∧ 2*udot-Fz = 0 := by
  rw [hz] at hf
  have hh : udot = Fz/2 := by
    apply (eq_div_iff (by norm_num : (2:K) ≠ 0)).mpr
    apply mul_right_cancel₀ hu
    linear_combination hf
  constructor
  · exact hh
  · rw [hh]; field_simp; ring

/-- Variation of the third residue coefficient after denominator cancellation. -/
theorem residue_endpoint_coefficient {K : Type*} [Field K] [CharZero K]
    (u : K) (hu : u ≠ 0) : u/(2*u) = 1/2 := by field_simp

end ArithCoh.Parshin.TangentSeparation
