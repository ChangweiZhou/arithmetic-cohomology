module
public import RequestProject.Parshin.PrymBoundary
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
@[expose] public section
noncomputable section
namespace ArithCoh.Parshin.PrymMixed
open PrymPair PrymBoundary
variable {R : Type*} [CommRing R]

def quadratic (c d : R) : Fin 5 → R := ![c*d,-(c+d),1,0,0]
def shiftedQuadratic (c d : R) : Fin 5 → R := ![0,c*d,-(c+d),1,0]
def F₁ (a : Fin 8 → R) := quartic (a 0) (rootsCubic (a 2) (a 3) (a 4))
def G₁ (a : Fin 8 → R) := quartic (a 1) (rootsCubic (a 5) (a 6) (a 7))
def F₂ (a : Fin 8 → R) := quartic (a 2) (rootsCubic (a 1) (a 3) (a 4))
def G₂ (a : Fin 8 → R) := quartic (a 5) (rootsCubic (a 0) (a 6) (a 7))

def coprimeSelection : Fin 6 → Fin 6 ⊕ Fin 6 :=
  ![Sum.inl 0,Sum.inl 1,Sum.inl 2,Sum.inr 0,Sum.inr 1,Sum.inl 5]
def mixedSelection (j : Fin 6 ⊕ Fin 6) : Fin 6 → Fin 6 ⊕ Fin 6 :=
  ![Sum.inl 0,Sum.inl 1,Sum.inl 2,Sum.inr 0,j,Sum.inl 5]

theorem mixed_matrix (a : Fin 8 → R) (j : Fin 6 ⊕ Fin 6) (G : Fin 5 → R)
    (hj : ∀ i, fourPacket a i j=extended G i) :
    (fourPacket a).submatrix id (mixedSelection j)=
      jointMatrix (a 0) (a 1) (quadratic (a 2) (a 5)) G := by
  ext i k
  by_cases hk : k=4
  · subst k
    have hh := hj i
    fin_cases i <;> simpa [mixedSelection,jointMatrix,extended,Matrix.submatrix_apply] using hh
  · fin_cases k <;> fin_cases i <;>
      simp [mixedSelection,fourPacket,Matrix.fromCols,branchMatrix,repairMatrix,repairLabels,
        jointMatrix,quadratic,Matrix.submatrix_apply] at hk ⊢

theorem coprime_matrix (a : Fin 8 → R) :
    (fourPacket a).submatrix id coprimeSelection=
      jointMatrix (a 0) (a 1) (quadratic (a 2) (a 5)) (shiftedQuadratic (a 2) (a 5)) := by
  ext i k
  fin_cases k <;> fin_cases i <;>
    simp [coprimeSelection,fourPacket,Matrix.fromCols,branchMatrix,repairMatrix,repairLabels,
      Function.comp_def,jointMatrix,quadratic,shiftedQuadratic,Matrix.submatrix_apply]

theorem coprime_determinant (a b c d : R) :
    (jointMatrix a b (quadratic c d) (shiftedQuadratic c d)).det=
      (a-c)*(a-d)*(b-c)*(b-d) := by
  rw [joint_determinant,universal_remainder_determinant]
  simp [remainder0,remainder1,quadratic,shiftedQuadratic]
  ring

/-- A universal identity, including coincident anchors. -/
theorem evaluation_determinant (a b : R) (F G : Fin 5 → R) :
    (b-a)*(jointMatrix a b F G).det=
      evaluate a (extended F)*evaluate b (extended G)-
        evaluate b (extended F)*evaluate a (extended G) := by
  rw [joint_determinant,universal_remainder_determinant]
  simp [evaluate,extended,remainder0,remainder1]
  ring

theorem quartic_columns (a : Fin 8 → R) (i : Fin 6) :
    fourPacket a i (Sum.inl 3)=extended (F₁ a) i ∧
    fourPacket a i (Sum.inl 4)=extended (G₁ a) i ∧
    fourPacket a i (Sum.inr 3)=extended (F₂ a) i ∧
    fourPacket a i (Sum.inr 4)=extended (G₂ a) i := by
  fin_cases i <;> simp [fourPacket,Matrix.fromCols,branchMatrix,repairMatrix,repairLabels,
    Function.comp_def,jointMatrix,extended,F₁,G₁,F₂,G₂,quartic,rootsCubic] <;> ring

/-- The paper's two-collision mixed minor: no localization assumptions. -/
theorem two_collision_mixed_determinant (a : Fin 8 → R) :
    ((fourPacket a).submatrix id (mixedSelection (Sum.inr 4))).det=
      (a 0-a 2)*(a 0-a 5)*(a 1-a 5)*(a 1-a 6)*(a 1-a 7) := by
  rw [mixed_matrix a _ (G₂ a) (fun i => (quartic_columns a i).2.2.2),
    joint_determinant,universal_remainder_determinant]
  simp [G₂,quartic,rootsCubic,quadratic,remainder0,remainder1]
  ring
theorem common_first_root_determinant (a b d : R) (G : Fin 5 → R) :
    (jointMatrix a b (quadratic a d) G).det = -(b-d)*evaluate a (extended G) := by
  rw [joint_determinant,universal_remainder_determinant]
  simp [quadratic,remainder0,remainder1,evaluate,extended]
  ring

theorem common_second_root_determinant (a b d : R) (G : Fin 5 → R) :
    (jointMatrix a b (quadratic b d) G).det = -(a-d)*evaluate b (extended G) := by
  rw [joint_determinant,universal_remainder_determinant]
  simp [quadratic,remainder0,remainder1,evaluate,extended]
  ring

theorem quadratic_swap (c d : R) : quadratic c d=quadratic d c := by
  ext i; fin_cases i <;> simp [quadratic] <;> ring
end ArithCoh.Parshin.PrymMixed
