module
public import RequestProject.Parshin.K4Pencil.Polynomials
set_option autoImplicit false
@[expose] public section
namespace ArithCoh.Parshin.K4Pencil
variable {R : Type*} [CommRing R]

def centralPoints : Fin 6 → Fin 3 → ℤ :=
  ![![0,0,1],![0,1,0],![0,1,-1],![1,0,0],![1,0,-1],![1,-1,0]]
def infinityPartialX (x y z : R) := y*z*(2*x+y+z)
def infinityPartialY (x y z : R) := x*z*(x+2*y+z)
def infinityPartialZ (x y z : R) := x*y*(x+y+2*z)

theorem central_singular (i : Fin 6) :
    infinityForm (centralPoints i 0) (centralPoints i 1) (centralPoints i 2) = 0 ∧
    infinityPartialX (centralPoints i 0) (centralPoints i 1) (centralPoints i 2) = 0 ∧
    infinityPartialY (centralPoints i 0) (centralPoints i 1) (centralPoints i 2) = 0 ∧
    infinityPartialZ (centralPoints i 0) (centralPoints i 1) (centralPoints i 2) = 0 := by
  fin_cases i <;> decide

theorem central_projective_nonzero (i : Fin 6) : centralPoints i ≠ 0 := by
  fin_cases i <;> decide

theorem central_affine_charts (x y : R) :
    infinityForm x y 1 = x*y*(x+y+1) ∧
    infinityForm x 1 y = x*y*(x+y+1) ∧
    infinityForm 1 x y = x*y*(x+y+1) := by
  unfold infinityForm
  constructor
  · ring
  constructor <;> ring

def centralHessian (x y : R) := 4*x*y-(2*x+2*y+1)^2

theorem central_hessian_values :
    centralHessian (0:R) 0 = -1 ∧ centralHessian (0:R) (-1) = -1 ∧
    centralHessian (-1:R) 0 = -1 := by
  norm_num [centralHessian]
end ArithCoh.Parshin.K4Pencil
