module
public import RequestProject.Parshin.PrymMixed
public import Mathlib.RingTheory.Polynomial.DegreeLT
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
@[expose] public section
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.PrymUniversal
open Polynomial
variable {R : Type*} [CommRing R]

def q (a b : R) : R[X] := (X-C a)*(X-C b)

theorem q_monic (a b : R) : (q a b).Monic :=
  (monic_X_sub_C a).mul (monic_X_sub_C b)

theorem q_degree [Nontrivial R] (a b : R) : (q a b).degree=2 := by
  rw [q,(monic_X_sub_C b).degree_mul]
  simp; norm_num

theorem q_natDegree [Nontrivial R] (a b : R) : (q a b).natDegree=2 := by
  rw [q,(monic_X_sub_C a).natDegree_mul (monic_X_sub_C b)]
  simp

theorem q_eval (a b x : R) : (q a b).eval x=(x-a)*(x-b) := by simp [q]

theorem q_coeff (a b : R) :
    q a b=C (a*b)+C (-(a+b))*X+X^2 := by
  simp only [q,map_mul,map_neg,map_add]; ring

/-- Bounded-degree span of genuine polynomial products; no rank input. -/
def multiples (f : R[X]) (n : ℕ) : Submodule R R[X] :=
  Submodule.span R (Set.range (fun k : Fin (n+1) => f*X^k.val))

theorem multiple_mem (f : R[X]) (n k : ℕ) (hk : k≤n) :
    f*X^k ∈ multiples f n :=
  Submodule.subset_span (Set.mem_range.mpr ⟨⟨k,by omega⟩,rfl⟩)

theorem mul_mem_multiples (f h : R[X]) (n : ℕ) (hh : h ∈ degreeLT R (n+1)) :
    f*h ∈ multiples f n := by
  classical
  let h' : degreeLT R (n+1) := ⟨h,hh⟩
  have he := congrArg (fun p : degreeLT R (n+1) => (p : R[X]))
    ((degreeLT.basis R (n+1)).sum_repr h')
  simp only [Submodule.coe_sum,Submodule.coe_smul,degreeLT.basis_val] at he
  change (∑ x, ((degreeLT.basis R (n+1)).repr h') x • X^x.val)=h at he
  rw [←he,Finset.mul_sum]
  apply Submodule.sum_mem
  intro k _
  have hm := (multiples f n).smul_mem (h.coeff k) (multiple_mem f n k (by omega))
  convert hm using 1
  simp only [degreeLT.basis_repr,smul_eq_C_mul]
  ring

theorem multiples_le_degreeLT (f : R[X]) (n d : ℕ) (hf : f.degree≤d) :
    multiples f n ≤ degreeLT R (n+d+1) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨k,rfl⟩
  apply mem_degreeLT.mpr
  change (f*X^k.val).degree < ↑(n+d+1)
  calc (f*X^k.val).degree ≤ f.degree+(X^k.val).degree := degree_mul_le _ _
    _ ≤ (d : WithBot ℕ)+k.val := add_le_add hf (degree_X_pow_le _)
    _ < ↑(n+d+1) := by norm_cast; omega

/-- Monic quadratic division keeps the multiplier within the advertised
degree cutoff. This is the geometric-free kernel calculation. -/
theorem quadratic_division (a b : R) (n : ℕ) (p : R[X])
    (hp : p ∈ degreeLT R (n+3)) :
    ∃ r h : R[X], r ∈ degreeLT R 2 ∧ h ∈ degreeLT R (n+1) ∧
      p=r+q a b*h := by
  nontriviality R
  refine ⟨p %ₘ q a b,p /ₘ q a b,?_,?_,(modByMonic_add_div p (q_monic a b)).symm⟩
  · rw [mem_degreeLT]
    simpa only [q_degree] using degree_modByMonic_lt p (q_monic a b)
  · rw [mem_degreeLT]
    by_cases hd : p.degree < (q a b).degree
    · rw [(divByMonic_eq_zero_iff (q_monic a b)).mpr hd]; simp
    · have he := degree_add_divByMonic (q_monic a b) (le_of_not_gt hd)
      rw [q_degree] at he
      have hp' := mem_degreeLT.mp hp
      have hnz : p /ₘ q a b ≠ 0 :=
        mt (divByMonic_eq_zero_iff (q_monic a b)).mp (not_lt.mpr (le_of_not_gt hd))
      rw [degree_eq_natDegree hnz] at he ⊢
      rw [←he] at hp'
      norm_cast at hp' ⊢
      omega

theorem linear_polynomial (r : R[X]) (hr : r ∈ degreeLT R 2) :
    r=C (r.coeff 0)+C (r.coeff 1)*X := by
  have he := (degreeLT.basis R 2).sum_repr (⟨r,hr⟩ : degreeLT R 2)
  have h := congrArg (fun p : degreeLT R 2 => (p : R[X])) he
  simpa [Fin.sum_univ_succ,degreeLT.basis_val,smul_eq_C_mul] using h.symm

theorem linear_eval (r : R[X]) (hr : r ∈ degreeLT R 2) (a : R) :
    r.eval a=r.coeff 0+r.coeff 1*a := by rw [linear_polynomial r hr]; simp

theorem nsmul_one_degree (n : ℕ) : n • (1 : WithBot ℕ)=(n : WithBot ℕ) := by
  induction n with
  | zero => simp
  | succ n ih => simp [succ_nsmul,ih,Nat.cast_add]

end ArithCoh.Parshin.PrymUniversal
