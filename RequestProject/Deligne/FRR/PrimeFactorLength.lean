import RequestProject.Deligne.FRR.HeightOneUFD
import RequestProject.Deligne.FRR.PrimeQuotLength


/-! # FRR M5b, R3 (worker wF2): length additivity at a point of a factorial surface

`O` a Noetherian UFD (in the application `O = 𝒪_{X,x}`, a UFD by `HeightOneUFD`), `P` a prime
(`I_p`), `ord_Q = Ring.ord (O_Q)` for a height-one prime `Q`.
* `ring_ord_atPrime_eq_count`: `ord_Q(g)` = number of prime factors of `g` generating `Q`;
* **`length_quot_sup_span_eq_sum_ord`**: for `g ≠ 0`, `g ∉ P`,
  `ℓ_O(O/(P + (g))) = Σ_{Q ∈ S} ord_Q(g) · ℓ_O(O/(P + Q))` for every finite set `S` of height-one
  primes containing all height-one primes through `g`.
-/

set_option autoImplicit false
open UniqueFactorizationMonoid

namespace ArithCoh.Deligne.FRR
variable {O : Type*} [CommRing O] [IsDomain O] [UniqueFactorizationMonoid O]

omit [IsDomain O] [UniqueFactorizationMonoid O] in
theorem multiset_sum_map_ite_eq_count {α : Type*} [DecidableEq α] (s : Multiset α) (b : α) :
    (s.map fun a => if a = b then (1 : ℕ∞) else 0).sum = (s.count b : ℕ∞) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.count_cons]
    by_cases h : a = b
    · subst h; simp [add_comm]
    · simp [h, Ne.symm h]

/-- **The order at a height-one prime counts the prime factors generating it.** -/
theorem ring_ord_atPrime_eq_count [DecidableEq (Ideal O)] (Q : Ideal O) [Q.IsPrime]
    (hQ : Q.height = 1) {g : O} (hg : g ≠ 0) :
    Ring.ord (Localization.AtPrime Q) (algebraMap O (Localization.AtPrime Q) g) =
      (((factors g).map fun q => Ideal.span {q}).count Q : ℕ∞) := by
  obtain ⟨u, hu⟩ := factors_prod hg
  have hg' : g = (u : O) * (factors g).prod := by rw [mul_comm]; exact hu.symm
  have hinj : Function.Injective (algebraMap O (Localization.AtPrime Q)) :=
    IsLocalization.injective _ Q.primeCompl_le_nonZeroDivisors
  conv_lhs => rw [hg']
  rw [multiset_prod_additive
    (fun x => Ring.ord (Localization.AtPrime Q) (algebraMap O (Localization.AtPrime Q) x))
    (· ≠ 0) (fun a b hb => by
      simp only [map_mul]
      exact Ring.ord_mul _ (mem_nonZeroDivisors_of_ne_zero
        ((map_ne_zero_iff _ hinj).mpr hb)))
    (fun v hv => ring_ord_of_isUnit (hv.map _)) u u.isUnit (factors g)
    (fun q hq => (prime_of_factor q hq).ne_zero)]
  rw [← multiset_sum_map_ite_eq_count, Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro q hq
  have hqp : Prime q := prime_of_factor q hq
  simp only [Function.comp]
  by_cases hqQ : q ∈ Q
  · have h := span_eq_of_prime_mem_height_one Q hQ hqp hqQ
    rw [if_pos h, ring_ord_atPrime_of_span_eq Q h]
  · have h : Ideal.span {q} ≠ Q := fun h => hqQ (h ▸ Ideal.mem_span_singleton_self q)
    rw [if_neg h, ring_ord_atPrime_of_not_mem Q hqQ]


/-- Height-one primes of `O`. -/
abbrev HeightOnePrime (O : Type*) [CommRing O] := {Q : Ideal O // Q.IsPrime ∧ Q.height = 1}

/-- **Length additivity at a point of a factorial surface (R3).** For a prime `P` and `g ∉ P`,
`ℓ_O(O/(P + (g))) = Σ_Q ord_Q(g) · ℓ_O(O/(P + Q))`, the sum over any finite set of height-one
primes containing every height-one prime through `g`; `ord_Q = Ring.ord (O_Q)`. -/
theorem length_quot_sup_span_eq_sum_ord [IsNoetherianRing O] (P : Ideal O) [P.IsPrime] {g : O}
    (hg : g ≠ 0) (hgP : g ∉ P) (S : Finset (HeightOnePrime O))
    (hS : ∀ Q : HeightOnePrime O, g ∈ Q.1 → Q ∈ S) :
    Module.length O (O ⧸ (P ⊔ Ideal.span {g})) =
      ∑ Q ∈ S, (haveI := Q.2.1
        Ring.ord (Localization.AtPrime Q.1) (algebraMap O (Localization.AtPrime Q.1) g)) *
        Module.length O (O ⧸ (P ⊔ Q.1)) := by
  classical
  obtain ⟨u, hu⟩ := factors_prod hg
  have hg' : g = (u : O) * (factors g).prod := by rw [mul_comm]; exact hu.symm
  have hs : ∀ q ∈ factors g, q ∉ P := by
    intro q hq hqP
    obtain ⟨c, hc⟩ := dvd_of_mem_factors hq
    exact hgP (hc ▸ P.mul_mem_right c hqP)
  let L' : Ideal O → ℕ∞ := fun I => Module.length O (O ⧸ (P ⊔ I))
  let M : Multiset (Ideal O) := (factors g).map fun q => Ideal.span {q}
  have hL : Module.length O (O ⧸ (P ⊔ Ideal.span {g})) =
      ∑ I ∈ M.toFinset, M.count I • L' I := by
    conv_lhs => rw [hg']
    rw [length_quot_sup_span_prod P u u.isUnit _ hs, ← Finset.sum_multiset_map_count,
      Multiset.map_map]
    rfl
  have hR : ∀ Q ∈ S, (haveI := Q.2.1
      Ring.ord (Localization.AtPrime Q.1) (algebraMap O (Localization.AtPrime Q.1) g)) *
        Module.length O (O ⧸ (P ⊔ Q.1)) = (M.count Q.1 : ℕ∞) * L' Q.1 := by
    intro Q _
    haveI := Q.2.1
    rw [ring_ord_atPrime_eq_count Q.1 Q.2.2 hg]
  rw [Finset.sum_congr rfl hR, hL]
  refine Eq.trans ?_ (Finset.sum_map S (Function.Embedding.subtype _)
    (fun I => (M.count I : ℕ∞) * L' I))
  simp only [nsmul_eq_mul]
  apply Finset.sum_subset
  · intro I hI
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hI)
    have hqp : Prime q := prime_of_factor q hq
    have hP : (Ideal.span {q}).IsPrime := (Ideal.span_singleton_prime hqp.ne_zero).mpr hqp
    refine Finset.mem_map.mpr ⟨⟨Ideal.span {q}, hP, height_span_prime_eq_one hqp⟩,
      hS _ (Ideal.mem_span_singleton.mpr (dvd_of_mem_factors hq)), rfl⟩
  · intro I _ hI
    rw [Multiset.count_eq_zero.mpr (fun h => hI (Multiset.mem_toFinset.mpr h))]
    simp

end ArithCoh.Deligne.FRR

