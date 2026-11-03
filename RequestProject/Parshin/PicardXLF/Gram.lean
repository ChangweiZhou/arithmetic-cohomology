import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

set_option autoImplicit false
namespace ArithCoh.Parshin.PicardXLF

/-- Two unitary diagonal actions with separating joint characters force
orthogonality. Invariance of the actual curve's integral pairing is separate. -/
theorem joint_character_orthogonality {n : ℕ} (G : Matrix (Fin n) (Fin n) ℂ)
    (c d : Fin n→ℂ)
    (hc : ∀ j, c j*star (c j)=1) (hd : ∀ j, d j*star (d j)=1)
    (hGc : ∀ i j, G i j=c i*star (c j)*G i j)
    (hGd : ∀ i j, G i j=d i*star (d j)*G i j)
    (hsep : ∀ i j, i≠j → c i≠c j ∨ d i≠d j) :
    ∀ i j, i≠j → G i j=0 := by
  have character_eq : ∀ (a : Fin n→ℂ), (∀ j, a j*star (a j)=1) →
      (∀ i j, G i j=a i*star (a j)*G i j) →
      ∀ i j, G i j≠0 → a i=a j := by
    intro a ha hG i j hg
    have hm : a i*star (a j)=1 := by
      apply mul_right_cancel₀ hg
      simpa only [one_mul] using (hG i j).symm
    calc a i=a i*(a j*star (a j)) := by rw [ha,mul_one]
         _=(a i*star (a j))*a j := by ring
         _=a j := by rw [hm,one_mul]
  intro i j hij
  by_contra hg
  rcases hsep i j hij with h | h
  · exact h (character_eq c hc hGc i j hg)
  · exact h (character_eq d hd hGd i j hg)

theorem gram_is_diagonal {n : ℕ} (G : Matrix (Fin n) (Fin n) ℂ)
    (h : ∀ i j, i≠j → G i j=0) : G=Matrix.diagonal (fun i=>G i i) := by
  ext i j
  by_cases hij : i=j
  · subst j;simp
  · simp [Matrix.diagonal,hij,h i j hij]

def rotationCharacter : Fin 3→ℂ := ![Complex.I,-1,Complex.I]
def deckCharacter (z : ℂ) : Fin 3→ℂ := ![z,z,z^2]

/-- The concrete Picard characters separate all three displayed differentials. -/
theorem picard_gram_diagonal (z : ℂ) (hz : z≠z^2) (hu : z*star z=1)
    (G : Matrix (Fin 3) (Fin 3) ℂ)
    (hrot : ∀ i j, G i j=rotationCharacter i*star (rotationCharacter j)*G i j)
    (hdeck : ∀ i j, G i j=deckCharacter z i*star (deckCharacter z j)*G i j) :
    G=Matrix.diagonal (fun i=>G i i) := by
  apply gram_is_diagonal
  refine joint_character_orthogonality G rotationCharacter (deckCharacter z) ?_ ?_ hrot hdeck ?_
  · intro j
    fin_cases j <;> norm_num [rotationCharacter,Matrix.cons_val_two]
  · intro j
    fin_cases j
    all_goals simp only [deckCharacter,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
    · exact hu
    · exact hu
    · change z^2*star (z^2)=1
      rw [star_pow,← mul_pow,hu,one_pow]
  · have hi : Complex.I≠(-1:ℂ) := by
      intro h
      have hh := congrArg Complex.im h
      norm_num at hh
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals try {norm_num at hij}
    all_goals simp [rotationCharacter,deckCharacter,Matrix.cons_val_two,hi,hi.symm,hz,hz.symm]

end ArithCoh.Parshin.PicardXLF
