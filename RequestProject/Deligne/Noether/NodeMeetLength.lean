import RequestProject.Deligne.Noether.NodeODPBranches
import Mathlib.RingTheory.HopkinsLevitzki

/-! # Distinct branches meet in finite positive length (N13 / connectedness item 4)

`length_quot_sup_finite_pos`: in a Noetherian local ring of dimension `≤ 2`, distinct height-one
primes `P ≠ Q` give `ℓ(A/(P+Q)) < ∞` and `toNat ≥ 1` — every meeting point of two components of a
regular arithmetic surface contributes a positive local length (the consumer's
`actualRRDistinctPrimeFiniteIntersection` uses `.toNat`).
-/

set_option autoImplicit false
open IsLocalRing

namespace ArithCoh.Deligne.Noether

variable {A : Type*} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]

/-- **Two distinct branches meet in finite positive length.** In a Noetherian local ring of
dimension `≤ 2`, two distinct height-one primes `P ≠ Q` have `P + Q` `𝔪`-primary:
`ℓ(A/(P+Q))` is finite and `≥ 1`. -/
theorem length_quot_sup_finite_pos (hdim : ringKrullDim A ≤ 2) (P Q : Ideal A) [P.IsPrime]
    [Q.IsPrime] (hP : P.height = 1) (hQ : Q.height = 1) (hPQ : P ≠ Q) :
    Module.length A (A ⧸ (P ⊔ Q)) ≠ ⊤ ∧ 1 ≤ (Module.length A (A ⧸ (P ⊔ Q))).toNat := by
  have hle : P ⊔ Q ≤ maximalIdeal A :=
    sup_le (le_maximalIdeal (Ideal.IsPrime.ne_top ‹_›)) (le_maximalIdeal (Ideal.IsPrime.ne_top ‹_›))
  have hne : P ⊔ Q ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal A).ne_top hle
  -- every prime over `P + Q` is `𝔪`
  have hprime : ∀ q : Ideal A, q.IsPrime → P ⊔ Q ≤ q → q = maximalIdeal A := by
    intro q hq hPQq
    have hPq : P < q := by
      refine lt_of_le_of_ne (le_sup_left.trans hPQq) fun h => hPQ ?_
      have hQP : Q ≤ P := h ▸ (le_sup_right.trans hPQq)
      exact (eq_of_le_of_height_eq_one hQP hQ hP).symm
    have h2 : 1 < q.height := hP ▸ Ideal.height_strict_mono_of_is_prime hPq
    by_contra hqm
    have hqm' : q < maximalIdeal A := lt_of_le_of_ne (le_maximalIdeal hq.ne_top) hqm
    have h3 : q.height < (maximalIdeal A).height := Ideal.height_strict_mono_of_is_prime hqm'
    have h4 := Ideal.height_le_ringKrullDim_of_ne_top (maximalIdeal.isMaximal A).ne_top
    have h5 : ((maximalIdeal A).height : WithBot ℕ∞) ≤ 2 := h4.trans hdim
    have h6 : (maximalIdeal A).height ≤ 2 := WithBot.coe_le_coe.mp h5
    have : (2 : ℕ∞) ≤ q.height := Order.add_one_le_of_lt h2
    exact absurd (lt_of_le_of_lt this h3) (not_lt.mpr h6)
  haveI : Nontrivial (A ⧸ (P ⊔ Q)) := Ideal.Quotient.nontrivial_iff.mpr hne
  haveI : Ring.KrullDimLE 0 (A ⧸ (P ⊔ Q)) := by
    refine Ring.KrullDimLE.mk₀ fun J hJ => ?_
    have hc : (J.comap (Ideal.Quotient.mk (P ⊔ Q))).IsPrime := Ideal.comap_isPrime _ J
    have hcm := hprime _ hc (by
      intro a ha; rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr ha]; exact J.zero_mem)
    have : J = (maximalIdeal A).map (Ideal.Quotient.mk (P ⊔ Q)) := by
      rw [← hcm, Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]
    rw [this] at hJ ⊢
    exact (Ideal.map_eq_top_or_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
      (maximalIdeal.isMaximal A)).resolve_left hJ.ne_top
  haveI : IsArtinianRing (A ⧸ (P ⊔ Q)) :=
    isArtinianRing_iff_isNoetherianRing_krullDimLE_zero.mpr ⟨inferInstance, inferInstance⟩
  haveI : IsArtinian A (A ⧸ (P ⊔ Q)) :=
    isArtinian_of_surjective_algebraMap (Ideal.Quotient.mk_surjective (I := P ⊔ Q))
  have hfin : Module.length A (A ⧸ (P ⊔ Q)) ≠ ⊤ := Module.length_ne_top
  have hpos : 0 < Module.length A (A ⧸ (P ⊔ Q)) := Module.length_pos
  refine ⟨hfin, ?_⟩
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hfin
  rw [← hn] at hpos ⊢
  simp only [ENat.toNat_coe]
  exact_mod_cast hpos

end ArithCoh.Deligne.Noether
