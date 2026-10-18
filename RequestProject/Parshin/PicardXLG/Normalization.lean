import RequestProject.Parshin.PicardXLE.Frame
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardXLG
variable {K : Type*} [Field K]

def primitiveCoefficient (D : K) : K := (3:K)⁻¹^18*D^2

def homogeneousChange (l a : K) : Matrix (Fin 3) (Fin 3) K :=
  !![l^3,0,-1;-l^3,l^4,a;0,0,1]

theorem homogeneous_change_det (l a : K) : (homogeneousChange l a).det=l^7 := by
  simp [homogeneousChange,Matrix.det_fin_three,Matrix.cons_val_two]
  ring

/-- Residue-frame scalar and published primitive-discriminant coefficient
combine to the actual normalized scalar; no global section is assumed built. -/
theorem residue_normalization (D : K) (h3 : (3:K)≠0) :
    3^9*D^2*((3:K)⁻¹^3)^9=primitiveCoefficient D := by
  unfold primitiveCoefficient
  field_simp [h3] <;> ring

/-- The existing, computed wild transition matrix removes the vertical scalar. -/
theorem wild_primitive_coefficient (D l a : K) (h3 : (3:K)≠0) (hl : l^8=3) :
    primitiveCoefficient D*(PicardXLE.frameMatrix l a).det^9=D^2 := by
  rw [PicardXLE.frame_determinant_nine l a hl]
  unfold primitiveCoefficient
  field_simp [h3] <;> ring

/-- Squared normalization avoids asserting descent of a weight-nine root. -/
theorem wild_squared_coefficient (D l a : K) (h3 : (3:K)≠0) (hl : l^8=3) :
    (primitiveCoefficient D)^2*(PicardXLE.frameMatrix l a).det^18=D^4 := by
  have h := congrArg (fun x : K=>x^2) (wild_primitive_coefficient D l a h3 hl)
  convert h using 1 <;> ring


end ArithCoh.Parshin.PicardXLG
