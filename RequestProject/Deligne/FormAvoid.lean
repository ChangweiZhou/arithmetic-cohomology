import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.CharP.Algebra

/-!
# A06 M13: integer linear forms avoiding finitely many primes

* `exists_avoid`: `Σⱼ nʲ uᵢⱼ` avoids finitely many primes (char-0 quotients) for some `n ∈ ℕ`;
* `exists_cover`: with dimension one (`V(a)` finite off the minimal primes), there are `c, d ∈ ℤᴺ⁺¹`
  with `(Σ cⱼ uᵢⱼ, Σ dⱼ uᵢⱼ) = (1)` in every `Rᵢ`.
-/

noncomputable section
open Polynomial
universe u
namespace ArithCoh.Deligne.A06.AV

variable {ι : Type*} [Finite ι] {R : ι → Type u} [∀ i, CommRing (R i)] {N : ℕ} (u : ∀ i, Fin (N + 1) → R i)

/-- The form `Σⱼ cⱼ uᵢⱼ`. -/
def form (c : Fin (N + 1) → ℤ) (i : ι) : R i := ∑ j, (c j : R i) * u i j

/-- **Avoidance**: finitely many primes, at each of which some `uᵢⱼ` is nonzero, are avoided by
`Σⱼ nʲ uᵢⱼ` for some `n` (a nonzero polynomial in `n` has finitely many roots in a domain of
characteristic zero). -/
theorem exists_avoid (k : Type u) [Field k] [CharZero k] [∀ i, Algebra k (R i)] (T : ∀ i, Set (Ideal (R i))) (hT : ∀ i, (T i).Finite)
    (hprime : ∀ i, ∀ p ∈ T i, p.IsPrime) (hu : ∀ i, ∀ p ∈ T i, ∃ j, u i j ∉ p) :
    ∃ c : Fin (N + 1) → ℤ, ∀ i, ∀ p ∈ T i, form u c i ∉ p := by
  classical
  let P : ∀ i, (p : Ideal (R i)) → (R i ⧸ p)[X] := fun i p =>
    ∑ j, Polynomial.C (Ideal.Quotient.mk p (u i j)) * X ^ (j : ℕ)
  have hbad : ∀ i, ∀ p ∈ T i, {n : ℕ | (P i p).eval (n : R i ⧸ p) = 0}.Finite := by
    intro i p hp
    haveI := hprime i p hp
    haveI : CharZero (R i ⧸ p) := charZero_of_injective_algebraMap (algebraMap k (R i ⧸ p)).injective
    obtain ⟨j0, hj0⟩ := hu i p hp
    have hP : P i p ≠ 0 := by
      intro h
      have := congrArg (Polynomial.coeff · (j0 : ℕ)) h
      simp only [P, finset_sum_coeff, coeff_C_mul_X_pow, coeff_zero] at this
      rw [Finset.sum_eq_single j0 (fun j _ hj => if_neg (fun e => hj (Fin.ext e.symm)))
        (by simp)] at this
      simp only [if_true] at this
      exact hj0 (Ideal.Quotient.eq_zero_iff_mem.mp this)
    refine ((P i p).roots.toFinset.finite_toSet.preimage Nat.cast_injective.injOn).subset ?_
    intro n hn
    simp only [Set.mem_preimage, Finset.mem_coe, Multiset.mem_toFinset]
    exact (mem_roots hP).mpr hn
  have hB : (⋃ i, ⋃ p ∈ T i, {n : ℕ | (P i p).eval (n : R i ⧸ p) = 0}).Finite :=
    Set.finite_iUnion fun i => (hT i).biUnion fun p hp => hbad i p hp
  obtain ⟨n, hn⟩ := hB.infinite_compl.nonempty
  refine ⟨fun j => (n : ℤ) ^ (j : ℕ), fun i p hp hmem => hn ?_⟩
  simp only [Set.mem_iUnion, Set.mem_setOf_eq]
  refine ⟨i, p, hp, ?_⟩
  have := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  simp only [form, map_sum, map_mul, map_pow, Int.cast_pow, Int.cast_natCast] at this
  simp only [P, eval_finset_sum, eval_mul, eval_C, eval_pow, eval_X]
  rw [← this]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- **Two forms with no common zero**: if `V(a)` is finite whenever `a` avoids the minimal primes
(dimension one) and each `uᵢ` has a coordinate equal to `1`, there are `c, d` with
`(Σ cⱼ uᵢⱼ, Σ dⱼ uᵢⱼ) = (1)` in every `Rᵢ`. -/
theorem exists_cover (k : Type u) [Field k] [CharZero k] [∀ i, Algebra k (R i)]
    [∀ i, IsNoetherianRing (R i)] (hu1 : ∀ i, ∃ j, u i j = 1)
    (hfin : ∀ i (a : R i), (∀ p ∈ minimalPrimes (R i), a ∉ p) →
      {p : Ideal (R i) | p.IsPrime ∧ a ∈ p}.Finite) :
    ∃ c d : Fin (N + 1) → ℤ, ∀ i, Ideal.span {form u c i, form u d i} = ⊤ := by
  have hone : ∀ i (p : Ideal (R i)), p.IsPrime → ∃ j, u i j ∉ p := fun i p hp => by
    obtain ⟨j, hj⟩ := hu1 i
    exact ⟨j, hj ▸ fun h => hp.ne_top ((Ideal.eq_top_iff_one _).mpr h)⟩
  obtain ⟨c, hc⟩ := exists_avoid u k (fun i => minimalPrimes (R i))
    (fun i => minimalPrimes.finite_of_isNoetherianRing (R i)) (fun i p hp => hp.1.1)
    (fun i p hp => hone i p hp.1.1)
  obtain ⟨d, hd⟩ := exists_avoid u k (fun i => {p : Ideal (R i) | p.IsPrime ∧ form u c i ∈ p})
    (fun i => hfin i _ (hc i)) (fun i p hp => hp.1) (fun i p hp => hone i p hp.1)
  refine ⟨c, d, fun i => ?_⟩
  by_contra h
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ h
  have ha : form u c i ∈ M := hle (Ideal.subset_span (by simp))
  have hb : form u d i ∈ M := hle (Ideal.subset_span (by simp))
  exact hd i M ⟨hM.isPrime, ha⟩ hb

end ArithCoh.Deligne.A06.AV
