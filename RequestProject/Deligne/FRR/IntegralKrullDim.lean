import Mathlib

/-! # FRR Z08, part 3: Krull dimension along an injective integral extension

`ringKrullDim_le_of_isIntegral_of_injective`: if `R → S` is injective and integral then
`dim R ≤ dim S`. Chains of primes lift by lying over plus going up
(`exists_ltSeries_lift`, from `Ideal.exists_ideal_over_prime_of_isIntegral`).
-/

set_option autoImplicit false
noncomputable section

namespace ArithCoh.Deligne.FRR

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [Algebra.IsIntegral R S]

/-- **Going up along a chain.** Every chain of primes of `R` starting at `comap Q` lifts to a
chain of the same length in `S` starting at `Q`. -/
theorem exists_ltSeries_lift (p : LTSeries (PrimeSpectrum R)) :
    ∀ Q : PrimeSpectrum S, Q.asIdeal.comap (algebraMap R S) = p.head.asIdeal →
      ∃ q : LTSeries (PrimeSpectrum S), q.head = Q ∧ q.length = p.length := by
  induction p using RelSeries.inductionOn with
  | singleton x =>
    intro Q _
    exact ⟨RelSeries.singleton _ Q, rfl, rfl⟩
  | cons p x hx ih =>
    intro Q hQ
    have hx' : x < p.head := hx
    rw [RelSeries.head_cons] at hQ
    have hle : Q.asIdeal.comap (algebraMap R S) ≤ p.head.asIdeal := by
      rw [hQ]; exact le_of_lt hx'
    obtain ⟨Q', hQQ', hQ'p, hQ'⟩ :=
      Ideal.exists_ideal_over_prime_of_isIntegral p.head.asIdeal Q.asIdeal hle
    obtain ⟨q, hqh, hql⟩ := ih ⟨Q', hQ'p⟩ hQ'
    have hlt : Q < q.head := by
      rw [hqh]
      refine lt_of_le_of_ne hQQ' ?_
      intro h
      apply (ne_of_lt hx')
      apply PrimeSpectrum.ext
      rw [← hQ, ← hQ']
      exact congrArg (fun J => Ideal.comap (algebraMap R S) J) (congrArg PrimeSpectrum.asIdeal h)
    refine ⟨q.cons Q hlt, rfl, ?_⟩
    simp [hql]

/-- **Krull dimension does not drop along an injective integral extension.** -/
theorem ringKrullDim_le_of_isIntegral_of_injective
    (hinj : Function.Injective (algebraMap R S)) : ringKrullDim R ≤ ringKrullDim S := by
  unfold ringKrullDim Order.krullDim
  refine iSup_le fun p => ?_
  have hker : (⊥ : Ideal S).comap (algebraMap R S) ≤ p.head.asIdeal := by
    rw [← RingHom.ker_eq_comap_bot, (RingHom.injective_iff_ker_eq_bot _).mp hinj]
    exact bot_le
  obtain ⟨Q, -, hQp, hQ⟩ := Ideal.exists_ideal_over_prime_of_isIntegral p.head.asIdeal ⊥ hker
  obtain ⟨q, -, hql⟩ := exists_ltSeries_lift p ⟨Q, hQp⟩ hQ
  rw [← hql]
  exact le_iSup (fun q : LTSeries (PrimeSpectrum S) => (q.length : WithBot ℕ∞)) q

end ArithCoh.Deligne.FRR
