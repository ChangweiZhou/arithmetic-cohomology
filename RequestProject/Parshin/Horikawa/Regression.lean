module
public import RequestProject.Parshin.ModuliChart.Algebra
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
set_option autoImplicit false
@[expose] public section
noncomputable section
open MvPolynomial Matrix
namespace ArithCoh.Parshin.Horikawa

def conic (X Y Z : ℚ) := X*Z-Y^2
def doubleConic (s X Y Z : ℚ) := (conic X Y Z)^2-s^2*(X^4+Z^4)

theorem weighted_elimination (s X Y Z W : ℚ) :
    doubleConic s X Y Z = (conic X Y Z-s*W)*(conic X Y Z+s*W)+s^2*(W^2-X^4-Z^4) := by
  unfold doubleConic conic; ring

theorem conic_parametrization (u v : ℚ) : conic (u^2) (u*v) (v^2) = 0 ∧
    (u^2)^4+(v^2)^4 = u^8+v^8 := by unfold conic; constructor <;> ring

/-- Bezout certificate for the octic and its derivative; applies in any
field where 8 is nonzero, hence in every odd residue characteristic. -/
theorem octic_bezout {K : Type*} [Field K] (x : K) (h8 : (8:K) ≠ 0) :
    (x^8+1)-(x/8)*(8*x^7) = 1 := by field_simp; ring

theorem octic_simple_roots {K : Type*} [Field K] (x : K) (h8 : (8:K) ≠ 0)
    (hroot : x^8+1 = 0) : 8*x^7 ≠ 0 := by
  intro hd
  have h := octic_bezout x h8
  rw [hroot,hd,mul_zero,sub_zero] at h
  exact zero_ne_one h

/-- Actual polynomial differentiation of the two complete-intersection
relations and the eliminated plane equation, before restriction to the curve. -/
def affinePlane (s : ℚ) : MvPolynomial (Fin 3) ℚ :=
  (X 0-X 1^2)^2-C (s^2)*(X 0^4+1)
def firstRelation (s : ℚ) : MvPolynomial (Fin 3) ℚ := X 0-X 1^2-C s*X 2
def secondRelation : MvPolynomial (Fin 3) ℚ := X 2^2-X 0^4-1

theorem residue_jacobian (s x y W : ℚ) (h : x-y^2 = s*W) :
    eval ![x,y,W] (pderiv 1 (affinePlane s)) = s*
      Matrix.det (fun (i j : Fin 2) => eval ![x,y,W] (pderiv (![1,2] j) (![firstRelation s,secondRelation] i))) := by
  norm_num [affinePlane,firstRelation,secondRelation,pderiv_mul,pderiv_pow,pderiv_C,
    Pi.single_apply,Matrix.det_fin_two,Matrix.cons_val_two,Fin.ext_iff]
  rw [h]
  ring

def cianiMatrix (s : ℚ) : Matrix (Fin 3) (Fin 3) ℚ :=
  !![1-2*s^2,-1-6*s^2,-1; -1-6*s^2,1-2*s^2,1; -1,1,1]

theorem ciani_substitution (s U V W : ℚ) :
    doubleConic s (U+V) W (U-V) =
      (1-2*s^2)*U^4+(1-2*s^2)*V^4+W^4+
        2*((-1-6*s^2)*U^2*V^2-U^2*W^2+V^2*W^2) := by
  unfold doubleConic conic; ring

theorem ciani_determinant (s : ℚ) : (cianiMatrix s).det = -32*s^4 := by
  simp [cianiMatrix,Matrix.det_fin_three]; ring

def cianiCofactors (s : ℚ) : Fin 3 → ℚ :=
  fun i => ((cianiMatrix s).submatrix i.succAbove i.succAbove).det

theorem ciani_cofactors (s : ℚ) : cianiCofactors s = ![-2*s^2,-2*s^2,-16*s^2*(2*s^2+1)] := by
  ext i; fin_cases i <;> simp [cianiCofactors,cianiMatrix,Matrix.det_fin_two,
    Matrix.submatrix_apply,Fin.succAbove,Matrix.cons_val_two] <;> ring

def cianiDiscriminant (s : ℚ) : ℚ :=
  2^40*(1-2*s^2)^2*(cianiCofactors s 0*cianiCofactors s 1*cianiCofactors s 2)^2*(cianiMatrix s).det^4

def explicitDiscriminant {R : Type*} [CommRing R] (s : R) : R := 2^36*s^28*(1-4*s^4)^2

theorem ciani_discriminant_substitution (s : ℚ) :
    cianiDiscriminant s = 2^36*explicitDiscriminant s := by
  simp [cianiDiscriminant,explicitDiscriminant,ciani_cofactors,ciani_determinant,Matrix.cons_val_two]
  ring

theorem auxiliary_coordinate_determinant : ( !![1,1,0; 0,0,1; 1,-1,0] : Matrix (Fin 3) (Fin 3) ℚ).det = 2 := by
  norm_num [Matrix.det_fin_three,Matrix.cons_val_two]
end ArithCoh.Parshin.Horikawa
