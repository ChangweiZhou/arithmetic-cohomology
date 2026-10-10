import RequestProject.Parshin.PicardXLB2.Syzygies

set_option autoImplicit false
namespace ArithCoh.Parshin.PicardXLC
variable {R : Type*} [CommRing R]

/-- Regular coefficient expressions invert C and E only, never u,v or s. -/
def regularCoefficients (u v : R) (C E : Rˣ) : Fin 3→R :=
  ![3*(C:R)*v*(↑(E⁻¹):R),
    3*u^2*(↑(C⁻¹):R)*(↑(E⁻¹):R),3*u*(↑(E⁻¹):R)]

lemma coefficient_numerator_identities (z y u v s : R) (C : Rˣ)
    (hz : z*(C:R)^2=u^3) (hy : y*(C:R)=u^2) (hs : u*v=s) :
    y^2*v=s*z ∧ u^2*y^2=z^2*(C:R)^2 ∧ u*y=z*(C:R) := by
  constructor
  · apply (C^2).isUnit.mul_right_cancel
    change y^2*v*(C:R)^2=s*z*(C:R)^2
    linear_combination v*(y*(C:R)+u^2)*hy-s*hz+u^3*hs
  constructor
  · apply (C^2).isUnit.mul_right_cancel
    change u^2*y^2*(C:R)^2=z^2*(C:R)^2*(C:R)^2
    linear_combination u^2*(y*(C:R)+u^2)*hy-(u^3+z*(C:R)^2)*hz
  · apply C.isUnit.mul_right_cancel
    linear_combination u*hy-hz

/-- Exact cleared-denominator coefficient identities on the node equations.
The relative-dualizing generator and its geometric identification are not
assumed to have been constructed by this ring calculation. -/
theorem regular_coefficient_identities (z y u v s : R) (C E : Rˣ)
    (hz : z*(C:R)^2=u^3) (hy : y*(C:R)=u^2) (hs : u*v=s) :
    regularCoefficients u v C E 0*(E:R)*y^2=3*s*z*(C:R) ∧
    regularCoefficients u v C E 1*(C:R)*(E:R)*y^2=3*z^2*(C:R)^2 ∧
    regularCoefficients u v C E 2*(E:R)*y=3*z*(C:R) := by
  obtain ⟨h1,h2,h3⟩ := coefficient_numerator_identities z y u v s C hz hy hs
  have hE : (↑(E⁻¹):R)*(E:R)=1 := E.inv_val
  have hC : (↑(C⁻¹):R)*(C:R)=1 := C.inv_val
  change (3*(C:R)*v*(↑(E⁻¹):R))*(E:R)*y^2=3*s*z*(C:R) ∧
    (3*u^2*(↑(C⁻¹):R)*(↑(E⁻¹):R))*(C:R)*(E:R)*y^2=3*z^2*(C:R)^2 ∧
    (3*u*(↑(E⁻¹):R))*(E:R)*y=3*z*(C:R)
  constructor
  · linear_combination 3*(C:R)*h1+3*(C:R)*v*y^2*hE
  constructor
  · linear_combination 3*h2+3*u^2*y^2*hC+
      3*u^2*(↑(C⁻¹):R)*(C:R)*y^2*hE
  · linear_combination 3*h3+3*u*y*hE

/-- Restrictions to u=0 and v=0 are derived from the actual formulas. -/
theorem coefficient_component_restrictions (u v : R) (C E : Rˣ) :
    regularCoefficients (0:R) v C E 1=0 ∧
    regularCoefficients (0:R) v C E 2=0 ∧
    regularCoefficients u (0:R) C E 0=0 := by
  simp [regularCoefficients]

end ArithCoh.Parshin.PicardXLC
