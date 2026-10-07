module
public import RequestProject.Parshin.PrymUniversal.Raw
public import Mathlib.LinearAlgebra.Matrix.Block
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
@[expose] public section
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.PrymUniversal
open Polynomial
variable {R : Type*} [CommRing R] {N : ℕ}

def pairOfNe (i j : Fin N) (h : i≠j) : PairIndex N :=
  if hij : i < j then ⟨(i,j),hij⟩ else ⟨(j,i),lt_of_le_of_ne (le_of_not_gt hij) h.symm⟩

theorem pairOfNe_q (a : Fin N → R) (i j : Fin N) (h : i≠j) :
    q (a (pairOfNe i j h).val.1) (a (pairOfNe i j h).val.2)=q (a i) (a j) := by
  unfold pairOfNe
  split_ifs <;> simp [q_swap]

def degreeRowEquiv (n : ℕ) : Fin 3 ⊕ Fin n ≃ Fin (n+3) :=
  finSumFinEquiv.trans (finCongr (by omega))

theorem degreeRowEquiv_inl (n : ℕ) (i : Fin 3) : (degreeRowEquiv n (Sum.inl i)).val=i.val := rfl
theorem degreeRowEquiv_inr (n : ℕ) (i : Fin n) : (degreeRowEquiv n (Sum.inr i)).val=i.val+3 := by
  simp [degreeRowEquiv,Nat.add_comm]

def triangleSelection (n : ℕ) (i j k : Fin N)
    (hij : i≠j) (hik : i≠k) (hjk : j≠k) : Fin 3 ⊕ Fin n → RawIndex N n
  | Sum.inl l => if l=0 then (pairOfNe i j hij,0)
    else if l=1 then (pairOfNe i k hik,0) else (pairOfNe j k hjk,0)
  | Sum.inr l => (pairOfNe i j hij,⟨l.val+1,by omega⟩)

def triangleSquare (a : Fin N → R) (n : ℕ) (i j k : Fin N)
    (hij : i≠j) (hik : i≠k) (hjk : j≠k) : Matrix (Fin 3 ⊕ Fin n) (Fin 3 ⊕ Fin n) R :=
  (rawMatrix a n).submatrix (degreeRowEquiv n) (triangleSelection n i j k hij hik hjk)

def triangle3 (a b c : R) : Matrix (Fin 3) (Fin 3) R :=
  !![a*b,a*c,b*c; -(a+b),-(a+c),-(b+c); 1,1,1]

theorem triangle3_det (a b c : R) : (triangle3 a b c).det=(b-a)*(c-a)*(c-b) := by
  simp [triangle3,Matrix.det_fin_three]
  ring

def tailMatrix (a b : R) (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  fun i j => (q a b*X^(j.val+1)).coeff (i.val+3)

theorem tailMatrix_det (a b : R) (n : ℕ) : (tailMatrix a b n).det=1 := by
  nontriviality R
  have ht : (tailMatrix a b n).BlockTriangular id := by
    intro i j hij
    apply coeff_eq_zero_of_degree_lt
    calc (q a b*X^(j.val+1)).degree ≤ (q a b).degree+(X^(j.val+1)).degree := degree_mul_le _ _
      _ ≤ 2+↑(j.val+1) := add_le_add (by rw [q_degree]) (degree_X_pow_le _)
      _ < ↑(i.val+3) := by norm_cast; have h : j.val < i.val := hij; omega
  rw [Matrix.det_of_upperTriangular ht]
  apply Finset.prod_eq_one
  intro i _
  change (q a b*X^(i.val+1)).coeff (i.val+3)=1
  rw [show i.val+3=2+(i.val+1) by omega,coeff_mul_X_pow]
  simp [q_coeff]

theorem triangleSquare_blocks (a : Fin N → R) (n : ℕ) (i j k : Fin N)
    (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    triangleSquare a n i j k hij hik hjk=
      Matrix.fromBlocks (triangle3 (a i) (a j) (a k))
        (fun r s => (q (a i) (a j)*X^(s.val+1)).coeff r.val)
        0 (tailMatrix (a i) (a j) n) := by
  ext r s
  rcases r with r | r <;> rcases s with s | s
  · fin_cases r <;> fin_cases s <;>
      simp [triangleSquare,rawMatrix,rawColumn,triangleSelection,degreeRowEquiv,
        pairOfNe_q,triangle3,q_coeff]
  · simp [triangleSquare,rawMatrix,rawColumn,triangleSelection,degreeRowEquiv,pairOfNe_q]
  · have hz (x y : R) : (q x y).coeff (r.val+3)=0 := by
      nontriviality R
      apply coeff_eq_zero_of_degree_lt
      rw [q_degree]; norm_cast; omega
    fin_cases s <;> simp [triangleSquare,rawMatrix,rawColumn,triangleSelection,
      degreeRowEquiv,pairOfNe_q,hz]
  · simp [triangleSquare,rawMatrix,rawColumn,triangleSelection,degreeRowEquiv,
      pairOfNe_q,tailMatrix]

theorem triangleSquare_det (a : Fin N → R) (n : ℕ) (i j k : Fin N)
    (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    (triangleSquare a n i j k hij hik hjk).det=(a j-a i)*(a k-a i)*(a k-a j) := by
  rw [triangleSquare_blocks,Matrix.det_fromBlocks_zero₂₁,tailMatrix_det,mul_one,triangle3_det]

/-- An actual maximal minor, with all remaining polynomial degrees filled
by a monic triangular block. No determinant realization is assumed. -/
theorem triangle_minor_mem (a : Fin N → R) (n : ℕ) (i j k : Fin N)
    (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    (a j-a i)*(a k-a i)*(a k-a j) ∈ Envelope.minorIdeal (rawFinMatrix a n) := by
  let s : Fin (n+3) → Fin (Fintype.card (RawIndex N n)) :=
    (Fintype.equivFin (RawIndex N n)) ∘ triangleSelection n i j k hij hik hjk ∘ (degreeRowEquiv n).symm
  have he : ((rawFinMatrix a n).submatrix id s).submatrix (degreeRowEquiv n) (degreeRowEquiv n)=
      triangleSquare a n i j k hij hik hjk := by
    ext r t
    simp [rawFinMatrix,Matrix.submatrix_apply,s,triangleSquare]
  have hd := Matrix.det_submatrix_equiv_self (degreeRowEquiv n) ((rawFinMatrix a n).submatrix id s)
  rw [he,triangleSquare_det] at hd
  rw [hd]
  exact Ideal.subset_span (Set.mem_range.mpr ⟨s,rfl⟩)

end ArithCoh.Parshin.PrymUniversal
