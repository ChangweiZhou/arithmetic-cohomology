module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! The determinant of the explicit coordinate-ratio Jacobian.
The old denominator coordinate is inserted in the slot of the new denominator.
This fixes the ordering before the later signed ambient-volume comparison. -/

@[expose] public noncomputable section

namespace ArithCoh.Projective

variable {A ι : Type*} [CommRing A] [Fintype ι] [DecidableEq ι]

/-- The explicit coefficient matrix for inversion of the selected coordinate
and division of all other coordinates by it. -/
def projectiveRatioJacobian (u : Aˣ) (x : ι → A) (j : ι) : Matrix ι ι A :=
  (↑(u⁻¹) : A) • Matrix.updateCol 1 j
    (fun k => if k = j then -(↑(u⁻¹) : A) else -(x k * (↑(u⁻¹) : A)))

theorem projectiveRatioJacobian_apply (u : Aˣ) (x : ι → A) (j a b : ι) :
    projectiveRatioJacobian u x j a b = (↑(u⁻¹) : A) *
      (if b = j then (if a = j then -(↑(u⁻¹) : A) else -(x a * (↑(u⁻¹) : A)))
        else if a = b then 1 else 0) := by
  simp only [projectiveRatioJacobian, Matrix.smul_apply, smul_eq_mul,
    Matrix.updateCol_apply, Matrix.one_apply]

/-- Multilinearity gives the literal determinant, including its sign and
the extra inverse factor from the inverted coordinate. -/
theorem projectiveRatioJacobian_det (u : Aˣ) (x : ι → A) (j : ι) :
    (projectiveRatioJacobian u x j).det =
      -((↑(u⁻¹) : A) ^ (Fintype.card ι + 1)) := by
  let v : ι → A := fun k => if k = j then -(↑(u⁻¹) : A)
    else -(x k * (↑(u⁻¹) : A))
  have hd : (Matrix.updateCol (1 : Matrix ι ι A) j v).det = v j := by
    simpa [Matrix.one_apply, smul_eq_mul] using
      (Matrix.det_updateCol_sum (1 : Matrix ι ι A) j v)
  change (((↑(u⁻¹) : A) • Matrix.updateCol (1 : Matrix ι ι A) j v)).det = _
  rw [Matrix.det_smul, hd]
  simp only [v, if_pos rfl, mul_neg, pow_succ]

end ArithCoh.Projective
