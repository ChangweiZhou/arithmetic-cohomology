import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Tactic
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PetriContactNormalForm
variable {R : Type*} [CommRing R]

/-- Vanishing in the whole Cartier quotient constructs entrywise division;
vanishing only at a closed point is not an input of this theorem. -/
theorem matrix_division_of_boundary_zero {ι κ : Type*} (s : R)
    (M : Matrix ι κ R)
    (h : ∀ i j, Ideal.Quotient.mk (Ideal.span {s}) (M i j)=0) :
    ∃ L : Matrix ι κ R, M=s • L := by
  have hd : ∀ i j, s ∣ M i j := by
    intro i j
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp (h i j))
  choose L hL using hd
  refine ⟨L, ?_⟩
  ext i j
  exact hL i j

/-- A genuine general 4+2 block matrix, with arbitrary lower-left block.
The divided Schur matrix is produced from quotient vanishing. -/
theorem petri_schur_factorization (s : R)
    (O : Matrix (Fin 4) (Fin 4) R) [Invertible O]
    (B : Matrix (Fin 4) (Fin 2) R) (C : Matrix (Fin 2) (Fin 4) R)
    (D : Matrix (Fin 2) (Fin 2) R)
    (h : ∀ i j, Ideal.Quotient.mk (Ideal.span {s}) ((D-C*⅟O*B) i j)=0) :
    ∃ L : Matrix (Fin 2) (Fin 2) R,
      D-C*⅟O*B=s • L ∧
      (Matrix.fromBlocks O B C D).det=O.det*s^2*L.det := by
  obtain ⟨L,hL⟩ := matrix_division_of_boundary_zero s (D-C*⅟O*B) h
  refine ⟨L,hL,?_⟩
  rw [Matrix.det_fromBlocks₁₁, hL, Matrix.det_smul]
  simp [mul_assoc]
end ArithCoh.Parshin.PetriContactNormalForm
