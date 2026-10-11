import RequestProject.Parshin.PetriTraceDuality.Evaluation

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PetriTraceDuality
variable {R : Type*} [CommRing R] [Nontrivial R]

def baseValues : Fin 3 → R := ![0,1,2]

def canonicalEvaluation (a : R) (l : Rˣ) : Matrix (Fin 12) (Fin 3) R := fun row j =>
  let b := baseValues (R:=R) ⟨row.val/4,by omega⟩
  (fibreBasis a b l).repr (canonicalValues a b l j) ⟨row.val%4,Nat.mod_lt _ (by decide)⟩

def quadraticEvaluation (a : R) (l : Rˣ) : Matrix (Fin 12) (Fin 6) R := fun row j =>
  let b := baseValues (R:=R) ⟨row.val/4,by omega⟩
  (fibreBasis a b l).repr (quadraticValues a b l j) ⟨row.val%4,Nat.mod_lt _ (by decide)⟩

def canonicalRows : Fin 3 → Fin 12 := ![0,4,1]
def quadraticRows : Fin 6 → Fin 12 := ![0,4,8,1,5,2]

theorem canonical_submatrix (a : R) (l : Rˣ) :
    (canonicalEvaluation a l).submatrix canonicalRows id=canonicalMinor (0:R) 1 := by
  ext i j
  simp only [canonicalEvaluation,Matrix.submatrix_apply,canonical_coordinates]
  fin_cases i <;> fin_cases j <;> norm_num [canonicalRows,baseValues,canonicalBlock,canonicalMinor]

theorem quadratic_submatrix (a : R) (l : Rˣ) :
    (quadraticEvaluation a l).submatrix quadraticRows id=quadraticMinor (0:R) 1 2 := by
  ext i j
  simp only [quadraticEvaluation,Matrix.submatrix_apply,quadratic_coordinates]
  fin_cases i <;> fin_cases j <;>
    norm_num [quadraticRows,baseValues,quadraticBlock,quadraticMinor,
      Matrix.fromBlocks,Matrix.vandermonde,finSumFinEquiv,Fin.addCases,Fin.castLT]

theorem canonical_full_content (a : R) (l : Rˣ)  :
    Petri_branch.rowMinorIdeal (canonicalEvaluation a l)=⊤ := by
  apply Petri_branch.row_minor_ideal_top _ canonicalRows
  simpa only [Petri_branch.rowMinor,canonical_submatrix,canonical_selected_det] using (isUnit_one : IsUnit (1:R))

theorem quadratic_full_content (a : R) (l : Rˣ) (h : IsUnit (2:R)) :
    Petri_branch.rowMinorIdeal (quadraticEvaluation a l)=⊤ := by
  apply Petri_branch.row_minor_ideal_top _ quadraticRows
  simpa only [Petri_branch.rowMinor,quadratic_submatrix,quadratic_selected_det] using h

/-- Petri composition retains every maximal minor of evaluation, under the
characteristic hypothesis `IsUnit (12 : R)`. -/
theorem composite_full_content (a : R) (l : Rˣ) (M : Matrix (Fin 6) (Fin 6) R)
    (h : IsUnit (2:R)) :
    Petri_branch.rowMinorIdeal (quadraticEvaluation a l*M)=Ideal.span {M.det} := by
  rw [Petri_branch.row_minor_ideal_mul,quadratic_full_content a l h,Ideal.mul_top]

end ArithCoh.Parshin.PetriTraceDuality
