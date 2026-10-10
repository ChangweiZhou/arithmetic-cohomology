import RequestProject.Parshin.PicardXLC.DifferentialCoefficients

set_option autoImplicit false
namespace ArithCoh.Parshin.PicardXLH
variable {R : Type*} [CommRing R]

def dividedMixed (u : R) (C E : Rˣ) : Fin 2→R :=
  ![9*u*(↑(E⁻¹):R)^2,9*(C:R)*(↑(E⁻¹):R)^2]

/-- The quotients are produced from the existing coefficients and invert only
C,E. No module-level divisibility or target bicanonical basis is assumed. -/
theorem mixed_product_divisibility (u v s : R) (C E : Rˣ) (hs : u*v=s) :
    PicardXLC.regularCoefficients u v C E 0*PicardXLC.regularCoefficients u v C E 1=
      s*dividedMixed u C E 0 ∧
    PicardXLC.regularCoefficients u v C E 0*PicardXLC.regularCoefficients u v C E 2=
      s*dividedMixed u C E 1 := by
  have hC : (C:R)*(↑(C⁻¹):R)=1 := C.val_inv
  change (3*(C:R)*v*(↑(E⁻¹):R))*(3*u^2*(↑(C⁻¹):R)*(↑(E⁻¹):R))=
    s*(9*u*(↑(E⁻¹):R)^2) ∧
    (3*(C:R)*v*(↑(E⁻¹):R))*(3*u*(↑(E⁻¹):R))=
    s*(9*(C:R)*(↑(E⁻¹):R)^2)
  constructor
  · linear_combination 9*u*(↑(E⁻¹):R)^2*hs+
      9*u^2*v*(↑(E⁻¹):R)^2*hC
  · linear_combination 9*(C:R)*(↑(E⁻¹):R)^2*hs

/-- Shared double-pole numerator at the node is computed, without asserting
an actual Laurent differential or normalization-sequence gluing. -/
theorem divided_node_value (beta : Rˣ) :
    dividedMixed (0:R) beta beta 0=0 ∧
    dividedMixed (0:R) beta beta 1=9*(↑(beta⁻¹):R) := by
  have hb : (beta:R)*(↑(beta⁻¹):R)=1 := beta.val_inv
  constructor
  · simp [dividedMixed]
  · change 9*(beta:R)*(↑(beta⁻¹):R)^2=9*(↑(beta⁻¹):R)
    linear_combination 9*(↑(beta⁻¹):R)*hb

end ArithCoh.Parshin.PicardXLH
