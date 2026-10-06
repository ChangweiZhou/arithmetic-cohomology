module
public import RequestProject.Parshin.Ramification.K4
public import Mathlib.Tactic
set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.Envelope
open ArithCoh.Parshin.Ramification

/-- Ground the vertex numbered zero. Edges retain the existing K4 orientation. -/
def groundedIncidence {R : Type*} [CommRing R] : Matrix (Fin 3) (Fin 6) R :=
  (incidenceMatrix : Matrix (Fin 4) (Fin 6) R).submatrix Fin.succ id

def groundedLaplacian {R : Type*} [CommRing R] (c : Fin 6 → R) : Matrix (Fin 3) (Fin 3) R :=
  groundedIncidence * Matrix.diagonal c * groundedIncidence.transpose

/-- The cycle determinant and the grounded vertex determinant use reciprocal
weights. Lengths are resistances, while the vertex Laplacian uses conductances. -/
theorem K4_cycle_cut_duality {K : Type*} [Field K] (l : Fin 6 → K)
    (hl : ∀ e, l e ≠ 0) :
    ((cycleMatrix : Matrix (Fin 6) (Fin 3) K).transpose * Matrix.diagonal l * cycleMatrix).det =
      (∏ e, l e) * (groundedLaplacian (fun e => (l e)⁻¹)).det := by
  rw [K4_gram_polynomial]
  simp [groundedLaplacian,groundedIncidence,incidenceMatrix,Matrix.submatrix_apply,
    Matrix.mul_apply,Matrix.transpose_apply,Matrix.diagonal_apply,
    Matrix.det_fin_three,Fin.sum_univ_succ,Fin.prod_univ_succ,psi]
  field_simp [hl 0,hl 1,hl 2,hl 3,hl 4,hl 5]
  <;> ring
end ArithCoh.Parshin.Envelope
