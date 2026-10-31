import Mathlib.RingTheory.UniqueFactorizationDomain.Kaplansky
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-! # FRR M5b, R3 (worker wF2): height-one primes principal ⇒ UFD

* `uniqueFactorizationMonoid_of_heightOne_principal`: a Noetherian domain in which every height-one
  prime is principal is a UFD (Kaplansky + Krull's principal ideal theorem). With FRR's
  `local_heightOne_principal_of_regular_dim_le_two` this makes every stalk `𝒪_{X,x}` of the regular
  surface (dimension `≤ 2`) a UFD.
* `span_eq_of_prime_mem_height_one`: a prime element in a height-one prime generates it.
* `height_span_prime_eq_one`: in a Noetherian domain a prime element generates a height-one prime.
-/

set_option autoImplicit false

namespace ArithCoh.Deligne.FRR

variable {O : Type*} [CommRing O] [IsDomain O]

/-- In a domain, a nonzero prime has height `≥ 1`. -/
theorem one_le_height_of_isPrime_ne_bot (Q : Ideal O) [Q.IsPrime] (hQ : Q ≠ ⊥) :
    1 ≤ Q.height := by
  have hlt : (⊥ : Ideal O) < Q := bot_lt_iff_ne_bot.mpr hQ
  have h := Ideal.primeHeight_add_one_le_of_lt hlt
  rw [Ideal.height_eq_primeHeight]
  calc (1 : ℕ∞) = 0 + 1 := (zero_add 1).symm
    _ ≤ (⊥ : Ideal O).primeHeight + 1 := by gcongr; exact zero_le _
    _ ≤ Q.primeHeight := h

/-- **A Noetherian domain whose height-one primes are principal is a UFD** (Kaplansky's
criterion plus Krull's principal ideal theorem). -/
theorem uniqueFactorizationMonoid_of_heightOne_principal [IsNoetherianRing O]
    (h : ∀ Q : Ideal O, Q.IsPrime → Q.height = 1 → Submodule.IsPrincipal Q) :
    UniqueFactorizationMonoid O := by
  refine UniqueFactorizationMonoid.iff_exists_prime_mem_of_isPrime.mpr ?_
  intro P hP hPprime
  obtain ⟨a, haP, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP
  have hle : Ideal.span {a} ≤ P := (Ideal.span_singleton_le_iff_mem P).mpr haP
  obtain ⟨Q, hQmin, hQP⟩ := Ideal.exists_minimalPrimes_le hle
  haveI hQprime : Q.IsPrime := Ideal.minimalPrimes_isPrime hQmin
  have haQ : a ∈ Q := hQmin.1.2 (Ideal.mem_span_singleton_self a)
  have hQne : Q ≠ ⊥ := fun hb => ha0 (by rw [hb] at haQ; exact (Submodule.mem_bot O).mp haQ)
  have hQ1 : Q.height = 1 := le_antisymm
    (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes (Ideal.span {a}) Q hQmin)
    (one_le_height_of_isPrime_ne_bot Q hQne)
  obtain ⟨q, hq⟩ := h Q hQprime hQ1
  have hq' : Q = Ideal.span {q} := by rw [hq]; rfl
  have hq0 : q ≠ 0 := by rintro rfl; apply hQne; rw [hq', Ideal.span_singleton_eq_bot]
  refine ⟨q, hQP (hq' ▸ Ideal.mem_span_singleton_self q), ?_⟩
  exact (Ideal.span_singleton_prime hq0).mp (hq' ▸ hQprime)

/-- A prime element lying in a height-one prime generates it. -/
theorem span_eq_of_prime_mem_height_one (Q : Ideal O) [Q.IsPrime] (hQ : Q.height = 1)
    {q : O} (hq : Prime q) (hqQ : q ∈ Q) : Ideal.span {q} = Q := by
  haveI : (Ideal.span {q}).IsPrime := (Ideal.span_singleton_prime hq.ne_zero).mpr hq
  have hle : Ideal.span {q} ≤ Q := (Ideal.span_singleton_le_iff_mem Q).mpr hqQ
  by_contra hne
  have hlt : Ideal.span {q} < Q := lt_of_le_of_ne hle hne
  have h1 := Ideal.primeHeight_add_one_le_of_lt hlt
  have hbot : (⊥ : Ideal O) < Ideal.span {q} := bot_lt_iff_ne_bot.mpr (by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact hq.ne_zero)
  have h0 := Ideal.primeHeight_add_one_le_of_lt hbot
  rw [Ideal.height_eq_primeHeight] at hQ
  rw [hQ] at h1
  have : (Ideal.span {q}).primeHeight = 0 := by
    have hnt : (Ideal.span {q}).primeHeight ≠ ⊤ := by
      intro ht; rw [ht] at h1; simp at h1
    have := (ENat.add_one_le_iff hnt).mp h1
    exact ENat.lt_one_iff_eq_zero.mp this
  rw [this] at h0
  have h00 : (1 : ℕ∞) ≤ 0 := by simp at h0
  exact absurd h00 (by norm_num)

/-- In a Noetherian domain, a prime element generates a height-one prime. -/
theorem height_span_prime_eq_one [IsNoetherianRing O] {q : O} (hq : Prime q) :
    (Ideal.span {q}).height = 1 := by
  haveI hP : (Ideal.span {q}).IsPrime := (Ideal.span_singleton_prime hq.ne_zero).mpr hq
  refine le_antisymm ?_ (one_le_height_of_isPrime_ne_bot _ (by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact hq.ne_zero))
  refine Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes (Ideal.span {q}) _ ?_
  exact ⟨⟨hP, le_rfl⟩, fun J hJ _ => hJ.2⟩

end ArithCoh.Deligne.FRR
