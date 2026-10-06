module
public import RequestProject.Parshin.ModuliChart.Algebra
public import RequestProject.Parshin.ModuliChart.Arithmetic
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false
@[expose] public section
noncomputable section
open MvPolynomial Matrix
open scoped BigOperators
namespace ArithCoh.Parshin.ModuliChart

def coefficientMinor : Matrix (Fin 7) (Fin 7) ℤ :=
  !![0,0,0,0,1,0,0; 0,0,1,0,1,0,1; 1,0,0,0,2,0,0;
     0,1,0,0,1,1,0; 0,0,1,0,0,0,0; 0,1,1,1,0,0,0; 0,1,0,0,0,0,0]

theorem coefficient_minor_action (a : Fin 7 → ℤ) : coefficientMinor.mulVec a = selectedInt a := by
  ext i; fin_cases i <;> simp [coefficientMinor,selectedInt,Matrix.mulVec,dotProduct,
    Fin.sum_univ_succ,Matrix.cons_val_two] <;> ring

/-- The explicit integral recovery proves saturation over every residue field,
without any large determinant certificate. -/
theorem coefficient_minor_recovery (a : Fin 7 → ℤ) : recover (coefficientMinor.mulVec a) = a := by
  rw [coefficient_minor_action,recover_selected]

def affineValue (F : Poly) (x y : ℚ) := eval ![x,y,1] F
def affineDerivative (F : Poly) (x y : ℚ) (i : Fin 2) :=
  eval ![x,y,1] (pderiv (Fin.castLE (by decide) i) F)
def quotientDerivative (F G : Poly) (x y : ℚ) (i : Fin 2) :=
  (affineDerivative F x y i*affineValue G x y-affineValue F x y*affineDerivative G x y i)/(affineValue G x y)^2
def ratioJacobian (F G H K : Poly) (x y : ℚ) :=
  Matrix.det (fun (i j : Fin 2) => quotientDerivative (![F,H] i) (![G,K] i) x y j)

theorem torus_ratios (x y : ℚ) (hx : x ≠ 0) (hy : y ≠ 0) (hs : x+y+1 ≠ 0) :
    affineValue (perturbation 0) x y/affineValue (perturbation 3) x y = 1/x^2 ∧
    affineValue (perturbation 0) x y/affineValue (perturbation 1) x y = 1/y^2 := by
  simp [affineValue,perturbation,Matrix.cons_val_two]
  constructor <;> field_simp <;> ring

theorem torus_ratio_jacobian (x y : ℚ) (hx : x ≠ 0) (hy : y ≠ 0) (hs : x+y+1 ≠ 0) :
    ratioJacobian (perturbation 0) (perturbation 3) (perturbation 0) (perturbation 1) x y = 4/(x^3*y^3) := by
  change ratioJacobian ((X 2*(X 0+X 1+X 2))^2) ((X 0*(X 0+X 1+X 2))^2) ((X 2*(X 0+X 1+X 2))^2) ((X 1*(X 0+X 1+X 2))^2) x y = _
  norm_num [ratioJacobian,quotientDerivative,affineDerivative,affineValue,perturbation,
    pderiv_mul,pderiv_pow,Pi.single_apply,Matrix.det_fin_two,Matrix.cons_val_two,Matrix.cons_val_succ,Matrix.cons_val_zero,Matrix.cons_val_fin_one,Fin.castLE,Fin.ext_iff]
  field_simp [hx,hy,hs]
  ring

theorem line_ratio_jacobian (y : ℚ) (hy : y ≠ 0) (hs : y+1 ≠ 0) :
    ratioJacobian central (perturbation 2) (perturbation 0) (perturbation 1) 0 y = -2*(y+1)/y^4 := by
  norm_num [ratioJacobian,quotientDerivative,affineDerivative,affineValue,perturbation,central,
    pderiv_mul,pderiv_pow,Pi.single_apply,Matrix.det_fin_two,Matrix.cons_val_two,Matrix.cons_val_succ,Matrix.cons_val_zero,Matrix.cons_val_fin_one,Fin.castLE,Fin.ext_iff]
  field_simp [hy,hs]
  ring

theorem torus_jacobian_nonzero (x y : ℚ) (hx : x ≠ 0) (hy : y ≠ 0) (hs : x+y+1 ≠ 0) :
    ratioJacobian (perturbation 0) (perturbation 3) (perturbation 0) (perturbation 1) x y ≠ 0 := by
  rw [torus_ratio_jacobian x y hx hy hs]; exact div_ne_zero (by norm_num) (mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ hy))

theorem line_jacobian_nonzero (y : ℚ) (hy : y ≠ 0) (hs : y+1 ≠ 0) :
    ratioJacobian central (perturbation 2) (perturbation 0) (perturbation 1) 0 y ≠ 0 := by
  rw [line_ratio_jacobian y hy hs]; exact div_ne_zero (mul_ne_zero (by norm_num) hs) (pow_ne_zero _ hy)

def firstJet (x y : ℚ) : Matrix (Fin 3) (Fin 7) ℚ := fun i j =>
  let F := if j = 0 then central else perturbation (⟨j.val-1,by omega⟩ : Fin 6)
  match i.val with
  | 0 => affineValue F x y
  | 1 => affineDerivative F x y 0
  | _ => affineDerivative F x y 1

theorem first_jet_at_unit : firstJet 1 1 =
    !![3,9,9,1,9,1,1; 4,6,6,0,24,2,2; 4,6,24,2,6,0,2] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [firstJet,affineValue,affineDerivative,central,perturbation,pderiv_mul,pderiv_pow,
      Pi.single_apply,Matrix.cons_val_two,Matrix.cons_val_succ,Fin.castLE,Fin.ext_iff]

theorem first_jet_minor :
    ((firstJet 1 1).submatrix id ![0,1,2]).det = -324 := by
  rw [first_jet_at_unit]
  norm_num [Matrix.det_fin_three,Matrix.submatrix_apply,Matrix.cons_val_two]

def swapXY (F : Poly) : Poly := eval₂ C ![X 1,X 0,X 2] F
def swapYZ (F : Poly) : Poly := eval₂ C ![X 0,X 2,X 1] F
def swapOuter (F : Poly) : Poly := eval₂ C ![-X 0-X 1-X 2,X 1,X 2] F

theorem line_symmetries_central : swapXY central = central ∧ swapYZ central = central ∧ swapOuter central = central := by
  simp [swapXY,swapYZ,swapOuter,central,Matrix.cons_val_two]
  constructor
  · ring
  · constructor <;> ring

theorem line_symmetry_XY (e : Fin 6) : swapXY (perturbation e) = perturbation (![0,3,4,1,2,5] e) := by
  fin_cases e <;> simp [swapXY,perturbation,Matrix.cons_val_two] <;> ring

theorem line_symmetry_YZ (e : Fin 6) : swapYZ (perturbation e) = perturbation (![1,0,2,3,5,4] e) := by
  fin_cases e <;> simp [swapYZ,perturbation,Matrix.cons_val_two] <;> ring

theorem line_symmetry_outer (e : Fin 6) : swapOuter (perturbation e) = perturbation (![4,5,2,3,0,1] e) := by
  fin_cases e <;> simp [swapOuter,perturbation,Matrix.cons_val_two] <;> ring
end ArithCoh.Parshin.ModuliChart
