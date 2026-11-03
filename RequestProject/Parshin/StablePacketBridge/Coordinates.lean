import RequestProject.Parshin.StablePacketBridge.Frames

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.StablePacketBridge
variable {R : Type*} [CommRing R]

/-- The quotient relation actually forces the z² coordinate formula. -/
theorem square_coordinate (r b s z w : R) (hr : r^2-r+1=0)
    (hq : r*z^2+z-b^2=s*w) :
    z^2=(1-r)*b^2-(1-r)*z+s*(1-r)*w := by
  linear_combination z^2*hr + (1-r)*hq

/-- Consequently the z³ formula is forced, not postulated as a frame identity. -/
theorem cube_coordinate (r b s z w : R) (hr : r^2-r+1=0)
    (hq : r*z^2+z-b^2=s*w) :
    z^3=b^2*r+(b^2*(1-r)-r)*z+s*r*w+s*(1-r)*(z*w) := by
  linear_combination (z^3-z^2)*hr + ((1-r)*z+r)*hq

/-- The quadratic relation supplies the last column of the Petri adapter. -/
theorem bicanonical_coordinate (r s t u v w : R) (hr : r^2-r+1=0)
    (hq : t*v+r*v^2-u^2=s*w) :
    v^2=(1-r)*u^2-(1-r)*(t*v)+s*(1-r)*w := by
  linear_combination v^2*hr + (1-r)*hq

/-- Factorization by a fixed invertible matrix exhibits the two s directions. -/
theorem algebra_diagonal_factor (r b s : R) :
    algebraFrame r b s = Matrix.diagonal ![1,1,s,s]*algebraFrame r b 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [algebraFrame,Matrix.diagonal_mul]

lemma algebra_unit_frame (r b : R) (hr : r^2-r+1=0) :
    IsUnit (algebraFrame r b 1).det := by
  rw [algebra_frame_det _ _ _ hr]
  simpa only [one_pow,mul_one] using (show IsUnit (-r) from (UnitCentre.rootUnit r hr).isUnit.neg)

/-- Removing the unit rho factor makes the principal defect ideal exactly (s). -/
theorem plane_content_principal {m : ℕ} (E : Matrix (Fin m) (Fin 6) R)
    (r s : R) (hr : r^2-r+1=0) (hE : Petri_branch.rowMinorIdeal E=⊤) :
    Petri_branch.rowMinorIdeal (E*quadraticFrame r s)=Ideal.span {s} := by
  rw [plane_content E r s hE]
  apply Ideal.span_singleton_mul_right_unit
  have h : (↑(UnitCentre.rootUnit r hr)⁻¹ : R)=1-r := rfl
  rw [←h]
  exact (UnitCentre.rootUnit r hr)⁻¹.isUnit

/-- Exact norm-product certificates for the two corrected quadratic discriminants. -/
theorem discriminant_norms (r : R) (hr : r^2-r+1=0) :
    (1+4*r)*(5-4*r)=21 := by
  linear_combination -16*hr

/-- The two resultant values have the same absolute arithmetic norm, prime to five. -/
theorem resultant_norms (r : R) (hr : r^2-r+1=0) :
    (3*(9*r-10))*(-3*(9*r+1))=819 := by
  linear_combination -729*hr

end ArithCoh.Parshin.StablePacketBridge
