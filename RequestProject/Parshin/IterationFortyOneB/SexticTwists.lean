import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.IterationFortyOneB

/-- An actual finite set of residual twists, with every exponent below six. -/
def residualTwists (S : Finset ℕ) : Finset ℕ :=
  Finset.univ.image (fun f : S→Fin 6 => ∏p : S, (p:ℕ)^(f p).val)

/-- Prime factorization constructs the sixth-power factor and a member of a
fixed finite twist set. The decomposition is a conclusion, not an input. -/
theorem sextic_decomposition {N : ℕ} (hN : N≠0) (S : Finset ℕ)
    (houtside : ∀p∉S, 6∣N.factorization p) :
    ∃m∈residualTwists S, ∃z : ℕ, N=m*z^6 ∧ m≠0 ∧ z≠0 := by
  let m := ∏p∈S, p^(N.factorization p%6)
  let z := ∏p∈N.factorization.support, p^(N.factorization p/6)
  have hm : m∈residualTwists S := by
    refine Finset.mem_image.mpr ⟨(fun p : S=>⟨N.factorization p%6,Nat.mod_lt _ (by decide)⟩),
      Finset.mem_univ _,?_⟩
    change (∏p : S, (p:ℕ)^(N.factorization p%6))=m
    rw [Finset.prod_coe_sort_eq_attach]
    exact Finset.prod_attach S (fun p : ℕ=>p^(N.factorization p%6))
  have hleft : (∏p∈N.factorization.support, p^(N.factorization p%6))=
      ∏p∈N.factorization.support∪S, p^(N.factorization p%6) := by
    apply Finset.prod_subset Finset.subset_union_left
    intro p hp hnp
    have hz : N.factorization p=0 := Finsupp.notMem_support_iff.mp hnp
    simp [hz]
  have hright : m=∏p∈N.factorization.support∪S, p^(N.factorization p%6) := by
    apply Finset.prod_subset Finset.subset_union_right
    intro p hp hnp
    simp [Nat.mod_eq_zero_of_dvd (houtside p hnp)]
  have he : N=m*z^6 := by
    have hn := Nat.factorization_prod_pow_eq_self hN
    unfold Finsupp.prod at hn
    calc
      N=(∏p∈N.factorization.support, p^N.factorization p) := hn.symm
      _=(∏p∈N.factorization.support, p^(N.factorization p%6))*z^6 := by
        dsimp only [z]
        rw [←Finset.prod_pow,←Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro p hp
        rw [←pow_mul,←pow_add]
        congr 1
        omega
      _=m*z^6 := by rw [hleft.trans hright.symm]
  refine ⟨m,hm,z,he,?_,?_⟩
  · intro h;apply hN;rw [he,h,zero_mul]
  · intro h;apply hN;rw [he,h,zero_pow (by decide),mul_zero]

/-- Finiteness transfer after a genuine finiteness theorem for each sextic
curve fiber has been supplied. No genus-four model or Faltings theorem is
constructed by this elementary finite-union argument. -/
theorem finite_parameters_from_twists (parameter : ℕ→ℕ) (S : Finset ℕ) {A : Set ℕ}
    (hne : ∀t∈A, parameter t≠0)
    (houtside : ∀t∈A, ∀p∉S, 6∣(parameter t).factorization p)
    (hfinite : ∀m∈residualTwists S, {t : ℕ | ∃z : ℕ, parameter t=m*z^6}.Finite) :
    A.Finite := by
  have hu : (⋃m∈(residualTwists S:Set ℕ), {t : ℕ | ∃z : ℕ, parameter t=m*z^6}).Finite :=
    (residualTwists S).finite_toSet.biUnion (fun m hm=>hfinite m hm)
  apply hu.subset
  intro t ht
  obtain ⟨m,hm,z,he,hmp,hzp⟩ := sextic_decomposition (hne t ht) S (houtside t ht)
  exact Set.mem_iUnion.mpr ⟨m,Set.mem_iUnion.mpr ⟨hm,⟨z,he⟩⟩⟩
end ArithCoh.Parshin.IterationFortyOneB
