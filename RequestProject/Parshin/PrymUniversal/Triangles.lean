module
public import RequestProject.Parshin.PrymUniversal.Raw
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
@[expose] public section
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.PrymUniversal

variable {S : Type*} [CommSemiring S] {N : ℕ}

def distinct3 (i j k : Fin N) : Prop := i≠j ∧ i≠k ∧ j≠k
instance (i j k : Fin N) : Decidable (distinct3 i j k) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

theorem other_count (i j : Fin N) (hij : i≠j) :
    (Finset.univ.filter (fun k : Fin N => i≠k ∧ j≠k)).card=N-2 := by
  have he : Finset.univ.filter (fun k : Fin N => i≠k ∧ j≠k)=
      (Finset.univ.erase i).erase j := by ext k; simp [ne_comm,and_comm]
  rw [he,Finset.card_erase_of_mem (by simp [hij.symm]),Finset.card_erase_of_mem (Finset.mem_univ _)]
  simp
  omega

theorem triangle_first_sum (w : Fin N → Fin N → S) :
    (∑ i, ∑ j, ∑ k, if distinct3 i j k then w i j else 0)=
      (N-2 : ℕ)*∑ i, ∑ j, if i≠j then w i j else 0 := by
  classical
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : i=j
  · subst j; simp [distinct3]
  · have he : (∑ k, if distinct3 i j k then w i j else 0)=
        ∑ k ∈ Finset.univ.filter (fun k => i≠k ∧ j≠k), w i j := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro k _
      simp [distinct3,hij]
    rw [he,Finset.sum_const,other_count i j hij,nsmul_eq_mul]
    simp [hij]

theorem triangle_cost_sum (w : Fin N → Fin N → S) :
    (∑ i, ∑ j, ∑ k, if distinct3 i j k then w i j+w i k+w j k else 0)=
      3*(N-2 : ℕ)*(∑ i, ∑ j, if i≠j then w i j else 0) := by
  classical
  have hsplit : (∑ i, ∑ j, ∑ k, if distinct3 i j k then w i j+w i k+w j k else 0)=
      (∑ i, ∑ j, ∑ k, if distinct3 i j k then w i j else 0)+
      (∑ i, ∑ j, ∑ k, if distinct3 i j k then w i k else 0)+
      (∑ i, ∑ j, ∑ k, if distinct3 i j k then w j k else 0) := by
    have he (i j k : Fin N) :
        (if distinct3 i j k then w i j+w i k+w j k else 0)=
        (if distinct3 i j k then w i j else 0)+
        (if distinct3 i j k then w i k else 0)+
        (if distinct3 i j k then w j k else 0) := by split_ifs <;> simp
    simp_rw [he,Finset.sum_add_distrib]
  have hsecond : (∑ i, ∑ j, ∑ k, if distinct3 i j k then w i k else 0)=
      ∑ i, ∑ j, ∑ k, if distinct3 i j k then w i j else 0 := by
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    have he : distinct3 i k j ↔ distinct3 i j k := by simp [distinct3,ne_comm]; tauto
    simp only [he]
  have hthird : (∑ i, ∑ j, ∑ k, if distinct3 i j k then w j k else 0)=
      ∑ i, ∑ j, ∑ k, if distinct3 i j k then w i j else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    have he : distinct3 k i j ↔ distinct3 i j k := by simp [distinct3,ne_comm]; tauto
    simp only [he]
  rw [hsplit,hsecond,hthird,triangle_first_sum]
  ring

theorem triangle_count_sum (u : S) :
    (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, if distinct3 i j k then u else 0)=
      (N : ℕ)*(N-1 : ℕ)*(N-2 : ℕ)*u := by
  rw [triangle_first_sum (fun _ _ => u)]
  have hi (i : Fin N) : (∑ j, if i≠j then u else 0)=(N-1 : ℕ)*u := by
    have hf : Finset.univ.filter (fun j : Fin N => i≠j)=Finset.univ.erase i := by
      ext j; simp [ne_comm]
    have he : (∑ j, if i≠j then u else 0)=∑ j ∈ Finset.univ.erase i, u := by
      rw [←hf,Finset.sum_filter]
    rw [he,Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  simp only [hi,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

/-- Balanced triangle averaging, including infinite edge orders. The
determinant-to-triangle inequality must be proved by the caller. -/
theorem triangle_average_bound (hN : 3≤N) (u : ℕ∞) (w : Fin N → Fin N → ℕ∞)
    (h : ∀ i j k, distinct3 i j k → u≤w i j+w i k+w j k) :
    (N : ℕ∞)*(N-1 : ℕ)*u ≤ 3*(∑ i, ∑ j, if i≠j then w i j else 0) := by
  have hh := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) =>
      Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) =>
        show (if distinct3 i j k then u else 0)≤
          (if distinct3 i j k then w i j+w i k+w j k else 0) from
          by split_ifs with hd; exact h i j k hd; rfl)))
  rw [triangle_count_sum,triangle_cost_sum] at hh
  have he1 : (N : ℕ∞)*(N-1 : ℕ)*(N-2 : ℕ)*u=
      (N-2 : ℕ)*((N : ℕ∞)*(N-1 : ℕ)*u) := by ring
  have he2 : (3 : ℕ∞)*(N-2 : ℕ)*(∑ i, ∑ j, if i≠j then w i j else 0)=
      (N-2 : ℕ)*(3*(∑ i, ∑ j, if i≠j then w i j else 0)) := by ring
  rw [he1,he2] at hh
  exact (ENat.mul_le_mul_left_iff (by exact_mod_cast (show N-2≠0 by omega)) (by simp)).mp hh

end ArithCoh.Parshin.PrymUniversal
