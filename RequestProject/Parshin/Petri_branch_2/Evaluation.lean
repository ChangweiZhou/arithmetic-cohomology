import RequestProject.Parshin.Petri_branch_2.FibreAlgebras
import RequestProject.Parshin.Petri_branch.Plucker
import Mathlib.LinearAlgebra.Matrix.Block

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.Petri_branch_2
variable {R : Type*} [CommRing R] [Nontrivial R]

/-- These are evaluations of the affine monomials 1,x,y in the quotient. -/
def canonicalValues (a b : R) (l : Rˣ) : Fin 3 → Fibre a b l :=
  ![1,algebraMap R (Fibre a b l) b,AdjoinRoot.root (fibrePolynomial a b l)]

def quadraticValues (a b : R) (l : Rˣ) : Fin 6 → Fibre a b l :=
  ![1,algebraMap R (Fibre a b l) b,algebraMap R (Fibre a b l) (b^2),
    AdjoinRoot.root (fibrePolynomial a b l),
    algebraMap R (Fibre a b l) b*AdjoinRoot.root (fibrePolynomial a b l),
    AdjoinRoot.root (fibrePolynomial a b l)^2]

def canonicalBlock (b : R) : Matrix (Fin 4) (Fin 3) R :=
  !![1,b,0;0,0,1;0,0,0;0,0,0]
def quadraticBlock (b : R) : Matrix (Fin 4) (Fin 6) R :=
  !![1,b,b^2,0,0,0;0,0,0,1,b,0;0,0,0,0,0,1;0,0,0,0,0,0]

lemma basis_zero (a b : R) (l : Rˣ) : fibreBasis a b l 0=1 := by
  rw [fibreBasis_apply]; simp
lemma basis_one (a b : R) (l : Rˣ) :
    fibreBasis a b l 1=AdjoinRoot.root (fibrePolynomial a b l) := by
  rw [fibreBasis_apply]; simp
lemma basis_two (a b : R) (l : Rˣ) :
    fibreBasis a b l 2=AdjoinRoot.root (fibrePolynomial a b l)^2 := by
  rw [fibreBasis_apply]; rfl

/-- The explicit block is the coordinate matrix of actual quotient evaluation. -/
theorem canonical_coordinates (a b : R) (l : Rˣ) (i : Fin 4) (j : Fin 3) :
    (fibreBasis a b l).repr (canonicalValues a b l j) i=canonicalBlock b i j := by
  have h0 := basis_zero a b l
  have h1 := basis_one a b l
  have hb : algebraMap R (Fibre a b l) b=b • fibreBasis a b l 0 := by
    rw [h0,Algebra.smul_def,mul_one]
  fin_cases j <;> simp only [canonicalValues,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_fin_one]
  · rw [←h0]; fin_cases i <;> simp [canonicalBlock]
  · rw [hb]; fin_cases i <;> simp [canonicalBlock]
  · rw [←h1]; fin_cases i <;> simp [canonicalBlock]

theorem quadratic_coordinates (a b : R) (l : Rˣ) (i : Fin 4) (j : Fin 6) :
    (fibreBasis a b l).repr (quadraticValues a b l j) i=quadraticBlock b i j := by
  have h0 := basis_zero a b l
  have h1 := basis_one a b l
  have h2 := basis_two a b l
  have hb : algebraMap R (Fibre a b l) b=b • fibreBasis a b l 0 := by
    rw [h0,Algebra.smul_def,mul_one]
  have hb2 : algebraMap R (Fibre a b l) (b^2)=b^2 • fibreBasis a b l 0 := by
    rw [h0,Algebra.smul_def,mul_one]
  have hby : algebraMap R (Fibre a b l) b*AdjoinRoot.root (fibrePolynomial a b l)=
      b • fibreBasis a b l 1 := by rw [h1,Algebra.smul_def]
  fin_cases j <;> simp only [quadraticValues,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_four,Matrix.cons_val,
    Matrix.cons_val_fin_one]
  · rw [←h0]; fin_cases i <;> simp [quadraticBlock]
  · rw [hb]; fin_cases i <;> simp [quadraticBlock]
  · rw [hb2]; fin_cases i <;> simp [quadraticBlock]
  · rw [←h1]; fin_cases i <;> simp [quadraticBlock]
  · rw [hby]; fin_cases i <;> simp [quadraticBlock]
  · rw [←h2]; fin_cases i <;> simp [quadraticBlock]

/-- Selected rows from three distinct base fibres. -/
def canonicalMinor (b c : R) : Matrix (Fin 3) (Fin 3) R :=
  !![1,b,0;1,c,0;0,0,1]
def quadraticMinor (b c d : R) : Matrix (Fin 6) (Fin 6) R :=
  Matrix.fromBlocks (Matrix.vandermonde ![b,c,d]) 0 0
    ( !![1,b,0;1,c,0;0,0,1] : Matrix (Fin 3) (Fin 3) R) |>.submatrix
    (finSumFinEquiv (m:=3) (n:=3)).symm (finSumFinEquiv (m:=3) (n:=3)).symm

theorem canonicalMinor_det (b c : R) : (canonicalMinor b c).det=c-b := by
  simp [canonicalMinor,Matrix.det_fin_three]

theorem quadraticMinor_det (b c d : R) :
    (quadraticMinor b c d).det=(c-b)^2*(d-b)*(d-c) := by
  rw [quadraticMinor,Matrix.det_submatrix_equiv_self,Matrix.det_fromBlocks_zero₂₁]
  have hv : (Matrix.vandermonde ![b,c,d]).det=(c-b)*(d-b)*(d-c) := by
    simp [Matrix.vandermonde,Matrix.det_fin_three]; ring
  rw [hv]
  change (c-b)*(d-b)*(d-c)*(canonicalMinor b c).det=_
  rw [canonicalMinor_det]; ring

theorem canonical_selected_det : (canonicalMinor (0:R) 2).det=2 := by
  rw [canonicalMinor_det]; ring

theorem quadratic_selected_det : (quadraticMinor (0:R) 2 3).det=12 := by
  rw [quadraticMinor_det]; ring

end ArithCoh.Parshin.Petri_branch_2
