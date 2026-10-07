module
public import RequestProject.Parshin.PrymUniversal.Polynomial
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
@[expose] public section
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.PrymUniversal
open Polynomial
variable {R : Type*} [CommRing R] {N : ℕ}

abbrev PairIndex (N : ℕ) := {ij : Fin N × Fin N // ij.1 < ij.2}
abbrev RawIndex (N n : ℕ) := PairIndex N × Fin (n+1)

def rawEven (a : Fin N → R) (n : ℕ) : Submodule R R[X] :=
  Submodule.span R (Set.range (fun z : RawIndex N n =>
    q (a z.1.val.1) (a z.1.val.2)*X^z.2.val))

theorem q_swap (a b : R) : q a b=q b a := by unfold q; ring

theorem raw_q_mem (a : Fin N → R) (n : ℕ) (i j : Fin N) (hij : i≠j)
    (k : ℕ) (hk : k≤n) : q (a i) (a j)*X^k ∈ rawEven a n := by
  by_cases h : i < j
  · exact Submodule.subset_span (Set.mem_range.mpr ⟨(⟨(i,j),h⟩,⟨k,by omega⟩),rfl⟩)
  · rw [q_swap]
    exact Submodule.subset_span (Set.mem_range.mpr
      ⟨(⟨(j,i),lt_of_le_of_ne (le_of_not_gt h) hij.symm⟩,⟨k,by omega⟩),rfl⟩)

theorem raw_multiples_le (a : Fin N → R) (n : ℕ) (i j : Fin N) (hij : i≠j) :
    multiples (q (a i) (a j)) n ≤ rawEven a n := by
  apply Submodule.span_le.mpr
  rintro _ ⟨k,rfl⟩
  exact raw_q_mem a n i j hij k (by omega)

theorem rawEven_degree (a : Fin N → R) (n : ℕ) :
    rawEven a n ≤ degreeLT R (n+3) := by
  nontriviality R
  apply Submodule.span_le.mpr
  rintro _ ⟨z,rfl⟩
  have hm := multiples_le_degreeLT (q (a z.1.val.1) (a z.1.val.2)) n 2
    (by rw [q_degree]; norm_num) (multiple_mem _ n z.2 (by omega))
  simpa [Nat.add_assoc] using hm

def rawColumn (a : Fin N → R) (n : ℕ) (z : RawIndex N n) : degreeLT R (n+3) :=
  ⟨q (a z.1.val.1) (a z.1.val.2)*X^z.2.val,
    rawEven_degree a n (Submodule.subset_span (Set.mem_range.mpr ⟨z,rfl⟩))⟩

def rawMatrix (a : Fin N → R) (n : ℕ) : Matrix (Fin (n+3)) (RawIndex N n) R :=
  fun i z => (rawColumn a n z).val.coeff i

def rawFinMatrix (a : Fin N → R) (n : ℕ) :
    Matrix (Fin (n+3)) (Fin (Fintype.card (RawIndex N n))) R :=
  (rawMatrix a n).submatrix id (Fintype.equivFin (RawIndex N n)).symm

def evaluationIdeal (a : Fin N → R) (x : R) : Ideal R :=
  Ideal.span (Set.range (fun z : PairIndex N => (x-a z.val.1)*(x-a z.val.2)))

theorem eval_generator_mem (a : Fin N → R) (x : R) (i j : Fin N) (hij : i≠j) :
    (x-a i)*(x-a j) ∈ evaluationIdeal a x := by
  by_cases h : i < j
  · exact Ideal.subset_span (Set.mem_range.mpr ⟨⟨(i,j),h⟩,rfl⟩)
  · rw [mul_comm]
    exact Ideal.subset_span (Set.mem_range.mpr
      ⟨⟨(j,i),lt_of_le_of_ne (le_of_not_gt h) hij.symm⟩,rfl⟩)

theorem raw_eval_mem (a : Fin N → R) (n : ℕ) (x : R) (p : R[X])
    (hp : p ∈ rawEven a n) : p.eval x ∈ evaluationIdeal a x := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨z,rfl⟩ := hp
    rw [eval_mul,q_eval]
    exact (evaluationIdeal a x).mul_mem_right _ (eval_generator_mem a x _ _ (ne_of_lt z.1.property))
  | zero => simp
  | add p h hp hh ip ih => simpa using (evaluationIdeal a x).add_mem ip ih
  | smul c p hp ip =>
    simpa [smul_eq_C_mul] using (evaluationIdeal a x).mul_mem_left c ip

theorem anchor_difference_mem (a : Fin N → R) (r s i : Fin N)
    (hab : IsUnit (a s-a r)) (his : i≠s) : a r-a i ∈ evaluationIdeal a (a r) := by
  have hu : IsUnit (a r-a s) := by convert hab.neg using 1 <;> ring
  obtain ⟨U,hU⟩ := hu
  have hm := (evaluationIdeal a (a r)).mul_mem_left (↑U⁻¹ : R)
    (eval_generator_mem a (a r) s i his.symm)
  rw [←hU,←mul_assoc] at hm
  simpa using hm

theorem raw_anchor_kernel (a : Fin N → R) (n : ℕ) (r s : Fin N) (hrs : r≠s)
    (hab : IsUnit (a s-a r)) (p : R[X]) (hp : p ∈ degreeLT R (n+3))
    (hr : p.eval (a r)=0) (hs : p.eval (a s)=0) : p ∈ rawEven a n := by
  obtain ⟨v,h,hv,hh,he⟩ := quadratic_division (a r) (a s) n p hp
  have hvr : v.eval (a r)=0 := by simpa [he,q_eval] using hr
  have hvs : v.eval (a s)=0 := by simpa [he,q_eval] using hs
  rw [linear_eval v hv] at hvr hvs
  have hmul : (a s-a r)*v.coeff 1=0 := by linear_combination hvs-hvr
  have h1 : v.coeff 1=0 := hab.mul_left_cancel (by simpa using hmul)
  have h0 : v.coeff 0=0 := by simpa [h1] using hvr
  have hz : v=0 := by rw [linear_polynomial v hv,h0,h1]; simp
  rw [he,hz,zero_add]
  exact raw_multiples_le a n r s hrs (mul_mem_multiples _ _ n hh)

end ArithCoh.Parshin.PrymUniversal
