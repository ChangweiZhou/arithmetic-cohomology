import RequestProject.Deligne.ArtinMonogenicLocal
import Mathlib.RingTheory.Spectrum.Prime.Noetherian
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.Adjoin.Polynomial

/-!
# A06 M9: a finite `k`-algebra with `Ω` locally cyclic is monogenic (`k` algebraically closed)

* `adjoin_pi_eq_top`: in `∏ᵢ k[πᵢ]` (`πᵢ` nilpotent), `θ = (cᵢ + πᵢ)` with distinct `cᵢ` generates
  (CRT idempotents as polynomials in `θ`);
* `exists_adjoin_eq_top`: `R` finite over `k` with `LocCyc k R` has `R = k[θ]`, via
  `R ≅ ∏_𝔭 R_𝔭` (artinian) and `exists_adjoin_eq_top_local` on each factor.
-/

noncomputable section
open Polynomial
universe u
namespace ArithCoh.Deligne.A06.LC
variable {k : Type u} [Field k]

lemma aeval_pi_apply {ι : Type u} {Rι : ι → Type u} [∀ i, CommRing (Rι i)] [∀ i, Algebra k (Rι i)]
    (θ : ∀ i, Rι i) (p : k[X]) (j : ι) : aeval θ p j = aeval (θ j) p := by
  exact (Polynomial.aeval_algHom_apply (Pi.evalAlgHom k Rι j) θ p).symm

/-- **Generators of a finite product of `k[πᵢ]` (πᵢ nilpotent)**: `θ = (cᵢ + πᵢ)` with distinct `cᵢ`. -/
theorem adjoin_pi_eq_top {ι : Type u} [Fintype ι] [DecidableEq ι] {Rι : ι → Type u}
    [∀ i, CommRing (Rι i)] [∀ i, Algebra k (Rι i)] (π : ∀ i, Rι i) (N : ℕ) (hN : ∀ i, π i ^ N = 0)
    (hgen : ∀ i, Algebra.adjoin k {π i} = ⊤) (c : ι → k) (hc : Function.Injective c) :
    Algebra.adjoin k {fun i => algebraMap k (Rι i) (c i) + π i} = ⊤ := by
  set θ : ∀ i, Rι i := fun i => algebraMap k (Rι i) (c i) + π i
  set S := Algebra.adjoin k {θ}
  have hθS : θ ∈ S := Algebra.subset_adjoin (Set.mem_singleton _)
  -- vanishing of `(t - c j)^N * q` at `θ j`
  have hvan : ∀ j (q : k[X]), aeval (θ j) ((X - C (c j)) ^ N * q) = 0 := by
    intro j q
    simp [θ, hN j]
  have he : ∀ i, Pi.single i 1 ∈ S := by
    intro i
    have hcop : IsCoprime ((X - C (c i)) ^ N) (∏ j ∈ Finset.univ.erase i, (X - C (c j)) ^ N) := by
      refine IsCoprime.prod_right fun j hj => IsCoprime.pow ?_
      refine Polynomial.isCoprime_X_sub_C_of_isUnit_sub ?_
      exact (sub_ne_zero.mpr (hc.ne (Finset.ne_of_mem_erase hj).symm)).isUnit
    obtain ⟨a, b, hab⟩ := hcop
    have hmem : aeval θ (b * ∏ j ∈ Finset.univ.erase i, (X - C (c j)) ^ N) ∈ S :=
      Polynomial.aeval_mem_adjoin_singleton k θ
    convert hmem using 1
    funext j
    rw [aeval_pi_apply]
    by_cases hji : j = i
    · subst hji
      have : b * ∏ j' ∈ Finset.univ.erase j, (X - C (c j')) ^ N = 1 - (X - C (c j)) ^ N * a := by
        rw [← hab]; ring
      rw [this, map_sub, hvan, map_one, sub_zero, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hji, ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)]
      rw [show b * ((X - C (c j)) ^ N * ∏ x ∈ (Finset.univ.erase i).erase j, (X - C (c x)) ^ N) =
        (X - C (c j)) ^ N * (b * ∏ x ∈ (Finset.univ.erase i).erase j, (X - C (c x)) ^ N) by ring, hvan]
  refine eq_top_iff.mpr fun x _ => ?_
  rw [← Finset.univ_sum_single x]
  refine Subalgebra.sum_mem _ fun i _ => ?_
  have hx : x i ∈ Algebra.adjoin k {π i} := hgen i ▸ Algebra.mem_top
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hx
  obtain ⟨q, hq⟩ := hx
  have hmem : Pi.single i 1 * aeval (θ - algebraMap k _ (c i)) q ∈ S :=
    Subalgebra.mul_mem _ (he i) (Algebra.adjoin_le (Set.singleton_subset_iff.mpr
      (Subalgebra.sub_mem _ hθS (Subalgebra.algebraMap_mem _ _))) (aeval_mem_adjoin_singleton k _))
  convert hmem using 1
  funext j
  rw [Pi.mul_apply, aeval_pi_apply]
  by_cases hji : j = i
  · subst hji
    simp only [Pi.single_eq_same, one_mul, Pi.sub_apply, Pi.algebraMap_apply, θ, add_sub_cancel_left]
    exact hq.symm
  · simp [Pi.single_eq_of_ne hji]


variable {R : Type u} [CommRing R] [Algebra k R]

/-- In a local artinian `k`-algebra with `LocCyc`, `Ω` is cyclic. -/
lemma cyclic_of_locCyc_local [IsLocalRing R] (h : LocCyc k R) :
    ∃ ω0 : Ω[R⁄k], ∀ ω : Ω[R⁄k], ∃ b : R, ω = b • ω0 := by
  obtain ⟨s, hs, ω0, hω0⟩ := h _ (IsLocalRing.maximalIdeal.isMaximal R).isPrime
  have hu : IsUnit s := by_contra fun H => hs H
  refine ⟨ω0, fun ω => ?_⟩
  obtain ⟨b, n, hb⟩ := hω0 ω
  obtain ⟨v, hv⟩ := (hu.pow n).exists_left_inv
  exact ⟨v * b, by rw [mul_smul, ← hb, smul_smul, hv, one_smul]⟩

lemma isNilpotent_of_mem_maximalIdeal [IsLocalRing R] [IsArtinianRing R] {π : R}
    (hπ : π ∈ IsLocalRing.maximalIdeal R) : ∃ N : ℕ, π ^ N = 0 := by
  obtain ⟨N, hN⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := R)
  have := Ideal.pow_mem_pow ((IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge hπ) N
  exact ⟨N, by rwa [hN, Ideal.zero_eq_bot, Ideal.mem_bot] at this⟩

lemma residue_surjective [IsAlgClosed k] [Module.Finite k R] (Q : Ideal R) [Q.IsMaximal] :
    Function.Surjective (algebraMap k (R ⧸ Q)) := by
  letI := Ideal.Quotient.field Q
  haveI : Algebra.IsIntegral k (R ⧸ Q) := Algebra.IsIntegral.of_finite k _
  exact (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := R ⧸ Q)).2

/-- **A finite `k`-algebra (`k` algebraically closed) with `Ω` locally cyclic is monogenic.** -/
theorem exists_adjoin_eq_top [IsAlgClosed k] [Module.Finite k R] (h : LocCyc k R) :
    ∃ θ : R, Algebra.adjoin k {θ} = ⊤ := by
  classical
  haveI : IsArtinianRing R := IsArtinianRing.of_finite k R
  haveI : Fintype (PrimeSpectrum R) := Fintype.ofFinite _
  have hloc : ∀ p : PrimeSpectrum R, ∃ π ∈ IsLocalRing.maximalIdeal (Localization.AtPrime p.asIdeal),
      Algebra.adjoin k {π} = ⊤ := by
    intro p
    haveI : Module.Finite k (Localization.AtPrime p.asIdeal) :=
      Module.Finite.of_surjective ((IsScalarTower.toAlgHom k R _).toLinearMap)
        (IsArtinianRing.localization_surjective p.asIdeal.primeCompl _)
    obtain ⟨ω0, hω0⟩ := cyclic_of_locCyc_local
      (h.of_isLocalization (B := Localization.AtPrime p.asIdeal) p.asIdeal.primeCompl)
    exact exists_adjoin_eq_top_local (residue_surjective _) ω0 hω0
  choose π hπm hπ using hloc
  choose Np hNp using fun p => isNilpotent_of_mem_maximalIdeal (hπm p)
  let N := ∑ p, Np p
  have hN : ∀ p, π p ^ N = 0 := fun p =>
    pow_eq_zero_of_le (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)) (hNp p)
  let c : PrimeSpectrum R → k := fun p => Infinite.natEmbedding k (Fintype.equivFin _ p : ℕ)
  have hc : Function.Injective c := fun p q hpq =>
    (Fintype.equivFin _).injective (Fin.ext ((Infinite.natEmbedding k).injective hpq))
  have htop := adjoin_pi_eq_top π N hN hπ c hc
  let e : R ≃ₐ[k] PrimeSpectrum.PiLocalization R :=
    AlgEquiv.ofBijective (IsScalarTower.toAlgHom k R _) PrimeSpectrum.toPiLocalization_bijective
  refine ⟨e.symm (fun p => algebraMap k _ (c p) + π p), ?_⟩
  have h2 : Algebra.adjoin k ((e.symm : PrimeSpectrum.PiLocalization R →ₐ[k] R) ''
      {fun p => algebraMap k _ (c p) + π p}) = ⊤ := by
    rw [Algebra.adjoin_image, htop, Algebra.map_top, AlgHom.range_eq_top]
    exact e.symm.surjective
  simpa using h2
