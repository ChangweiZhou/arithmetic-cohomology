import RequestProject.Parshin.PicardXLE.Coordinates
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardXLE
variable {R : Type*} [CommRing R]

def wildAffine (l a b : R) : MvPolynomial (Fin 2) R :=
  wildHomogeneous (MvPolynomial.C l) (MvPolynomial.C a) (MvPolynomial.C b)
    (MvPolynomial.X 0) (MvPolynomial.X 1) 1

/-- Actual polynomial derivative, not an assumed adjunction identification. -/
theorem wild_partial_W (l a b X W : R) (hl : l^8=3) :
    MvPolynomial.eval ![X,W] (MvPolynomial.pderiv 1 (wildAffine l a b))=
      (oldY l a X W)^2 := by
  have h2 : MvPolynomial.pderiv (1:Fin 2) (2:MvPolynomial (Fin 2) R)=0 := by
    change MvPolynomial.pderiv (1:Fin 2) (MvPolynomial.C (2:R))=0
    simp
  simp [h2,wildAffine,wildHomogeneous,oldY,MvPolynomial.pderiv_mul,
    MvPolynomial.pderiv_pow,MvPolynomial.pderiv_X]
  linear_combination -W^2*hl

def frameMatrix (l a : R) : Matrix (Fin 3) (Fin 3) R :=
  !![l^3,0,0;-l^3,l^6,0;a*l^3,-l^6,l^7]

theorem frame_determinant (l a : R) : (frameMatrix l a).det=l^16 := by
  simp [frameMatrix,Matrix.det_fin_three,Matrix.cons_val_two]
  ring

theorem frame_determinant_nine (l a : R) (hl : l^8=3) :
    (frameMatrix l a).det=9 := by
  rw [frame_determinant]
  calc l^16=(l^8)^2 := by ring
       _=9 := by rw [hl];ring

/-- The affine coordinate functions generate exactly the displayed coefficient
transition. This is coefficient algebra, not a constructed Hodge lattice. -/
theorem frame_coefficients (l a X W : R) :
    oldX l X*l^3=-l^3+l^6*X ∧
    oldY l a X W*l^3=a*l^3-l^6*X+l^7*W := by
  unfold oldX oldY
  constructor <;> ring

end ArithCoh.Parshin.PicardXLE
