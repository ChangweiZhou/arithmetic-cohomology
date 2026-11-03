import RequestProject.Parshin.UnitCentre.Evaluation
import RequestProject.Parshin.PetriTraceDuality.PluckerPacket
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.UnitCentre
variable {R : Type*} [CommRing R] [Nontrivial R]

lemma canonical_coordinates (A r b : R) (i : Fin 4) (j : Fin 3) :
    (fibreBasis A r 1 b).equivFun (eval3 A r b (Pi.single j 1)) i=
      PetriTraceDuality.canonicalBlock b i j := by
  rw [eval3_coordinates]
  fin_cases i <;> fin_cases j <;> simp [coordinates3,PetriTraceDuality.canonicalBlock]

lemma quadratic_coordinates (A r b : R) (i : Fin 4) (j : Fin 6) :
    (fibreBasis A r 1 b).equivFun (eval6 A r b (Pi.single j 1)) i=
      PetriTraceDuality.quadraticBlock b i j := by
  rw [eval6_coordinates]
  fin_cases i <;> fin_cases j <;> simp [coordinates6,PetriTraceDuality.quadraticBlock]

def baseValues (r : R) : Fin 3→R := ![0,1,r]
def canonicalEvaluation (A r : R) : Matrix (Fin 12) (Fin 3) R := fun row j =>
  let b := baseValues r ⟨row.val/4,by omega⟩
  (fibreBasis A r 1 b).equivFun (eval3 A r b (Pi.single j 1))
    ⟨row.val%4,Nat.mod_lt _ (by decide)⟩
def quadraticEvaluation (A r : R) : Matrix (Fin 12) (Fin 6) R := fun row j =>
  let b := baseValues r ⟨row.val/4,by omega⟩
  (fibreBasis A r 1 b).equivFun (eval6 A r b (Pi.single j 1))
    ⟨row.val%4,Nat.mod_lt _ (by decide)⟩

theorem canonical_submatrix (A r : R) :
    (canonicalEvaluation A r).submatrix PetriTraceDuality.canonicalRows id=PetriTraceDuality.canonicalMinor (0:R) 1 := by
  ext i j
  simp only [canonicalEvaluation,Matrix.submatrix_apply,canonical_coordinates]
  fin_cases i <;> fin_cases j <;> norm_num [PetriTraceDuality.canonicalRows,baseValues,PetriTraceDuality.canonicalBlock,PetriTraceDuality.canonicalMinor]

theorem quadratic_submatrix (A r : R) :
    (quadraticEvaluation A r).submatrix PetriTraceDuality.quadraticRows id=PetriTraceDuality.quadraticMinor (0:R) 1 r := by
  ext i j
  simp only [quadraticEvaluation,Matrix.submatrix_apply,quadratic_coordinates]
  fin_cases i <;> fin_cases j <;>
    norm_num [PetriTraceDuality.quadraticRows,baseValues,PetriTraceDuality.quadraticBlock,PetriTraceDuality.quadraticMinor,
      Matrix.fromBlocks,Matrix.vandermonde,finSumFinEquiv,Fin.addCases,Fin.castLT]

theorem canonical_full_content (A r : R)  :
    Petri_branch.rowMinorIdeal (canonicalEvaluation A r)=⊤ := by
  apply Petri_branch.row_minor_ideal_top _ PetriTraceDuality.canonicalRows
  simpa only [Petri_branch.rowMinor,canonical_submatrix,selected_minor3] using (isUnit_one : IsUnit (1:R))

theorem quadratic_full_content (A r : R) (hr : r^2-r+1=0) :
    Petri_branch.rowMinorIdeal (quadraticEvaluation A r)=⊤ := by
  apply Petri_branch.row_minor_ideal_top _ PetriTraceDuality.quadraticRows
  simpa only [Petri_branch.rowMinor,quadratic_submatrix,selected_minor6 r hr] using (isUnit_neg_one : IsUnit (-1:R))

/-- Every maximal minor of a composed coordinate map is retained. The map M
must still be identified with the geometric plane/stable comparison. -/
theorem composite_content (A r : R) (hr : r^2-r+1=0) (M : Matrix (Fin 6) (Fin 6) R) :
    Petri_branch.rowMinorIdeal (quadraticEvaluation A r*M)=Ideal.span {M.det} := by
  rw [Petri_branch.row_minor_ideal_mul,quadratic_full_content A r hr,Ideal.mul_top]
end ArithCoh.Parshin.UnitCentre
