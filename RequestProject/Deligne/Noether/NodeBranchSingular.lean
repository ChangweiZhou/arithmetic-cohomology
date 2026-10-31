import RequestProject.Deligne.Noether.NodeODPBranches
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors

/-! # Two branches through a point: the fibre is singular there

* `isDomain_of_regular_dim_le_one`: a regular Noetherian local ring of dimension `≤ 1` is a
  domain.
* **`not_regular_of_two_primes`**: `A` a Noetherian local domain of dimension `≤ 2`,
  `A ↠ R` with kernel `(π)`, `π ≠ 0`, two distinct height-one primes containing `π` ⇒
  `spanFinrank 𝔪_R ≠ dim R`. (Applied to `𝒪_{X,x} ↠ 𝒪_{X_v,x}`: a point on two components of
  the fibre is a singular point of the fibre.)
-/

set_option autoImplicit false
open IsLocalRing

namespace ArithCoh.Deligne.Noether

/-- A Noetherian local ring of dimension `≤ 1` whose maximal ideal needs `dim` generators
(regular) is a domain. -/
theorem isDomain_of_regular_dim_le_one {R : Type*} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] (hreg : ((maximalIdeal R).spanFinrank : WithBot ℕ∞) = ringKrullDim R)
    (hd : ringKrullDim R ≤ 1) : IsDomain R := by
  obtain ⟨s, hs, hspan⟩ :=
    (IsNoetherian.noetherian (maximalIdeal R)).exists_span_set_encard_eq_spanFinrank
  have hle : (maximalIdeal R).spanFinrank ≤ 1 := by
    have h : ((maximalIdeal R).spanFinrank : WithBot ℕ∞) ≤ ((1 : ℕ) : WithBot ℕ∞) := by
      rw [hreg]; exact_mod_cast hd
    exact_mod_cast h
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
  · rw [h0] at hs
    have hs0 : s = ∅ := Set.encard_eq_zero.mp (by exact_mod_cast hs)
    rw [hs0, Submodule.span_empty] at hspan
    have hm : maximalIdeal R = ⊥ := hspan.symm
    haveI : IsField R := (IsLocalRing.isField_iff_maximalIdeal_eq).mpr hm
    letI := this.toField
    infer_instance
  · rw [h1] at hs
    obtain ⟨t, rfl⟩ := Set.encard_eq_one.mp (by exact_mod_cast hs)
    have hd1 : 1 ≤ ringKrullDim R := by
      rw [← hreg, h1]; rfl
    exact (isDomain_of_maximalIdeal_span_singleton t hspan.symm hd1).1

/-- **Two branches through a point make the fibre singular.** `A` a Noetherian local domain of
dimension `≤ 2`, `φ : A ↠ R` with kernel `(π)`, `π ≠ 0`, and two distinct height-one primes
containing `π`: `R` is not regular (`spanFinrank 𝔪_R ≠ dim R`). -/
theorem not_regular_of_two_primes {A : Type*} [CommRing A] [IsNoetherianRing A] [IsDomain A]
    [IsLocalRing A] (hdim : ringKrullDim A ≤ 2) {R : Type*} [CommRing R] [IsLocalRing R]
    (φ : A →+* R) (hφ : Function.Surjective φ) (π : A) (hπ : π ≠ 0)
    (hker : RingHom.ker φ = Ideal.span {π}) (P Q : Ideal A) [P.IsPrime] [Q.IsPrime]
    (hP : P.height = 1) (hQ : Q.height = 1) (hPQ : P ≠ Q) (hπP : π ∈ P) (hπQ : π ∈ Q) :
    ((maximalIdeal R).spanFinrank : WithBot ℕ∞) ≠ ringKrullDim R := by
  intro hreg
  let e : (A ⧸ Ideal.span {π}) ≃+* R :=
    (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hφ)
  haveI : IsNoetherianRing R := isNoetherianRing_of_surjective A R φ hφ
  have hdR : ringKrullDim R ≤ 1 := by
    have h1 := ringKrullDim_quotient_succ_le_of_nonZeroDivisor (R := A)
      (mem_nonZeroDivisors_of_ne_zero hπ)
    rw [ringKrullDim_eq_of_ringEquiv e] at h1
    have h2 : ringKrullDim R + 1 ≤ 2 := h1.trans hdim
    obtain ⟨n, hn⟩ : ∃ n : ℕ∞, ringKrullDim R = n :=
      WithBot.ne_bot_iff_exists.mp (ringKrullDim_ne_bot) |>.imp fun _ h => h.symm
    rw [hn] at h2 ⊢
    have h2' : n + 1 ≤ 2 := by
      have h : ((n + 1 : ℕ∞) : WithBot ℕ∞) ≤ ((2 : ℕ∞) : WithBot ℕ∞) := by
        rw [WithBot.coe_add]; exact h2
      exact WithBot.coe_le_coe.mp h
    have h3 : n ≤ 1 := by
      induction n using ENat.recTopCoe with
      | top => simp at h2'
      | coe m =>
        have : m + 1 ≤ 2 := by exact_mod_cast h2'
        exact_mod_cast (by omega : m ≤ 1)
    exact_mod_cast h3
  haveI : IsDomain R := isDomain_of_regular_dim_le_one hreg hdR
  haveI : IsDomain (A ⧸ Ideal.span {π}) := e.toMulEquiv.isDomain_iff.mpr inferInstance
  have hprime : (Ideal.span {π}).IsPrime := (Ideal.Quotient.isDomain_iff_prime _).mp inferInstance
  have hne : (⊥ : Ideal A) < Ideal.span {π} := by
    rw [bot_lt_iff_ne_bot, Ne, Ideal.span_singleton_eq_bot]; exact hπ
  have hpos : 0 < (Ideal.span {π}).height := by
    have := Ideal.height_strict_mono_of_is_prime hne
    exact lt_of_le_of_lt (zero_le _) this
  have key : ∀ (I : Ideal A) [I.IsPrime], I.height = 1 → π ∈ I → Ideal.span {π} = I := by
    intro I _ hI hπI
    by_contra hne'
    have hlt : Ideal.span {π} < I :=
      lt_of_le_of_ne ((Ideal.span_singleton_le_iff_mem I).mpr hπI) hne'
    have := Ideal.height_strict_mono_of_is_prime hlt
    rw [hI] at this
    have h1 : (1 : ℕ∞) ≤ (Ideal.span {π}).height := Order.one_le_iff_pos.mpr hpos
    exact absurd (lt_of_le_of_lt h1 this) (lt_irrefl _)
  exact hPQ ((key P hP hπP).symm.trans (key Q hQ hπQ))

end ArithCoh.Deligne.Noether
