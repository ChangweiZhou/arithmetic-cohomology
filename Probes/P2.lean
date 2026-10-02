import Mathlib.RingTheory.Length
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

/-! P2: `length (R ⧸ p ^ e) = e` for a maximal ideal of a Dedekind domain. -/

#check @Ideal.powQuotPowSuccLinearEquivMapMkPowSuccPow
#check @Module.length_eq_add_of_exact

-- NB: the hypothesis `p ≠ ⊥` is necessary: a field is Dedekind and `⊥` is then maximal, while
-- `length (R ⧸ ⊥ ^ 2) = length R = 1 ≠ 2`.
example {R : Type*} [CommRing R] [IsDomain R] [IsDedekindDomain R] (p : Ideal R)
    [p.IsMaximal] (hp : p ≠ ⊥) (e : ℕ) : Module.length R (R ⧸ p ^ e) = e := by
  sorry
