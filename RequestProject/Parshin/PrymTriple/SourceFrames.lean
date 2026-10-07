module
public import RequestProject.Parshin.PrymTriple.Charts
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace ArithCoh.Parshin.PrymTriple
open PrymPair
variable {R : Type*} [CommRing R]

def pairHodgeFrame (r : R) (C I : Label) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.diagonal ![if hit C I=0 then r else 1,1]

def fourHodgeFrame (r : R) (C S : Label) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.diagonal ![if hit C S=0 then r else 1,if hit C S=3 then r else 1]

/-- The quadratic-multiple ordering is (u²,uv,v²). -/
theorem pair_symmetric_weights (r : R) (C I : Label) :
    Matrix.diagonal (fun j => r^(pairWeight C I j))=
      pairSymmetricFrame (if hit C I=0 then r else 1) (1:R) := by
  by_cases h : hit C I=0 <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pairWeight,pairSymmetricFrame,h]

/-- The four-partition ordering is (u²,v²,uv). This derives both changed
cases, including the complementary factor, from the rank-two Hodge change. -/
theorem four_symmetric_weights (r : R) (C S : Label) :
    Matrix.diagonal (fun j => r^(fourWeight C S j))=
      fourSymmetricFrame (if hit C S=0 then r else 1)
        (if hit C S=3 then r else 1) := by
  by_cases h0 : hit C S=0
  · have h3 : hit C S≠3 := by omega
    ext i j; fin_cases i <;> fin_cases j <;> simp [fourWeight,fourSymmetricFrame,h0,h3]
  · by_cases h3 : hit C S=3 <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [fourWeight,fourSymmetricFrame,h0,h3]

theorem pair_hodge_determinant (r : R) (C I : Label) :
    (pairHodgeFrame r C I).det=if hit C I=0 then r else 1 := by
  simp [pairHodgeFrame,Matrix.det_diagonal,Fin.prod_univ_succ]

theorem four_hodge_determinant (r : R) (C S : Label) :
    (fourHodgeFrame r C S).det=if hit C S=0 ∨ hit C S=3 then r else 1 := by
  by_cases h0 : hit C S=0
  · have h3 : hit C S≠3 := by omega
    simp [fourHodgeFrame,Matrix.det_diagonal,Fin.prod_univ_succ,h0,h3]
  · by_cases h3 : hit C S=3 <;>
      simp [fourHodgeFrame,Matrix.det_diagonal,Fin.prod_univ_succ,h0,h3]

end ArithCoh.Parshin.PrymTriple
