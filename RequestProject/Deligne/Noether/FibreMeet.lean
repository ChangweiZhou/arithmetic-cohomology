import RequestProject.Deligne.Noether.FibreCover

/-! # Localized closure ideals at a meeting point

* `closureIdealAt U x hx p`: the ideal of `closure {p}` on an affine chart `U ∋ x`, localized
  at `x` (verbatim the consumer's `actualRRPrimeIdealAt C p x` for `U = actualRRStalkChart C x`).
* `vanishingIdeal_closure_ideal`: on a chart containing `p`, it is the chart prime of `p`.
* `chart_prime_le_of_specializes`: specialization is inclusion of chart primes.
* **`closureIdealAt_prime_height`**: `p ⤳ x`, `dim 𝒪_{X,p} = 1` ⇒ a prime of height one of
  `𝒪_{X,x}`.
* **`closureIdealAt_ne`**: distinct `p, q ⤳ x` give distinct ideals.
-/

set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField ArithCoh.Curves
  ArithCoh.Geom

namespace ArithCoh.Deligne.Noether

/-- The localization at `x` of the ideal of `closure {p}` on the affine chart `U ∋ x`. -/
def closureIdealAt {X : Scheme} (U : X.affineOpens) (x : X) (hx : x ∈ U.1) (p : X) :
    Ideal (X.presheaf.stalk x) :=
  ((Scheme.IdealSheafData.vanishingIdeal (.closure ({p} : Set X))).ideal U).map
    (X.presheaf.germ U.1 x hx).hom

/-- On an affine chart containing `p`, the ideal of `closure {p}` is the prime of `p`. -/
theorem vanishingIdeal_closure_ideal {X : Scheme} (U : X.affineOpens) (p : X) (hp : p ∈ U.1) :
    (Scheme.IdealSheafData.vanishingIdeal (.closure ({p} : Set X))).ideal U =
      (U.2.primeIdealOf ⟨p, hp⟩).asIdeal := by
  change PrimeSpectrum.vanishingIdeal (U.2.fromSpec ⁻¹' closure {p}) = _
  have heq : U.2.fromSpec ⁻¹' ({p} : Set X) = {U.2.primeIdealOf ⟨p, hp⟩} := by
    ext q
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro hq
      apply U.2.fromSpec.isOpenEmbedding.injective
      exact hq.trans (U.2.fromSpec_primeIdealOf ⟨p, hp⟩).symm
    · intro hq
      exact (congrArg U.2.fromSpec hq).trans (U.2.fromSpec_primeIdealOf ⟨p, hp⟩)
  rw [U.2.fromSpec.isOpenEmbedding.isOpenMap.preimage_closure_eq_closure_preimage
    U.2.fromSpec.continuous, heq, PrimeSpectrum.vanishingIdeal_closure,
    PrimeSpectrum.vanishingIdeal_singleton]

/-- Specialization is the order of chart primes. -/
theorem chart_prime_le_of_specializes {X : Scheme} (U : X.affineOpens) {p x : X} (hp : p ∈ U.1)
    (hx : x ∈ U.1) (hpx : p ⤳ x) :
    (U.2.primeIdealOf ⟨p, hp⟩).asIdeal ≤ (U.2.primeIdealOf ⟨x, hx⟩).asIdeal := by
  apply (PrimeSpectrum.le_iff_specializes _ _).mpr
  apply U.2.fromSpec.isOpenEmbedding.isInducing.specializes_iff.mp
  simpa only [IsAffineOpen.fromSpec_primeIdealOf] using hpx

/-- **Height-one prime of the stalk.** `p ⤳ x`, `dim 𝒪_{X,p} = 1`: the localized closure ideal
of `p` at `x` is a prime of height one. -/
theorem closureIdealAt_prime_height {X : Scheme} (U : X.affineOpens) (x : X) (hx : x ∈ U.1)
    (p : X) (hpx : p ⤳ x) (hp1 : ringKrullDim (X.presheaf.stalk p) = 1) :
    (closureIdealAt U x hx p).IsPrime ∧ (closureIdealAt U x hx p).height = 1 := by
  have hpU : p ∈ U.1 := hpx.mem_open U.1.2 hx
  set P := (U.2.primeIdealOf ⟨p, hpU⟩).asIdeal with hP
  set Q := (U.2.primeIdealOf ⟨x, hx⟩).asIdeal with hQ
  have hPQ : P ≤ Q := chart_prime_le_of_specializes U hpU hx hpx
  letI := X.presheaf.algebra_section_stalk ⟨x, hx⟩
  haveI := U.2.isLocalization_stalk ⟨x, hx⟩
  have he : closureIdealAt U x hx p = P.map (algebraMap Γ(X, U.1) (X.presheaf.stalk x)) := by
    rw [closureIdealAt, vanishingIdeal_closure_ideal U p hpU]
    rfl
  rw [he]
  refine ⟨Ideal.isPrime_map_of_isLocalizationAtPrime Q hPQ, ?_⟩
  have hd : Disjoint (Q.primeCompl : Set Γ(X, U.1)) (P : Set Γ(X, U.1)) := by
    simp [Ideal.primeCompl, ← le_compl_iff_disjoint_left, hPQ]
  rw [IsLocalization.height_map_of_disjoint Q.primeCompl P hd]
  have h := stalk_dim_eq_height U.2 ⟨p, hpU⟩
  rw [hp1] at h
  exact_mod_cast h.symm

/-- Distinct points give distinct localized closure ideals. -/
theorem closureIdealAt_ne {X : Scheme} (U : X.affineOpens) (x : X) (hx : x ∈ U.1) (p q : X)
    (hpx : p ⤳ x) (hqx : q ⤳ x) (hpq : p ≠ q) :
    closureIdealAt U x hx p ≠ closureIdealAt U x hx q := by
  have hpU : p ∈ U.1 := hpx.mem_open U.1.2 hx
  have hqU : q ∈ U.1 := hqx.mem_open U.1.2 hx
  set Q := (U.2.primeIdealOf ⟨x, hx⟩).asIdeal with hQ
  letI := X.presheaf.algebra_section_stalk ⟨x, hx⟩
  haveI := U.2.isLocalization_stalk ⟨x, hx⟩
  have key : ∀ (r : X) (hr : r ∈ U.1), r ⤳ x →
      Ideal.comap (algebraMap Γ(X, U.1) (X.presheaf.stalk x)) (closureIdealAt U x hx r) =
        (U.2.primeIdealOf ⟨r, hr⟩).asIdeal := by
    intro r hr hrx
    have hRQ : (U.2.primeIdealOf ⟨r, hr⟩).asIdeal ≤ Q := chart_prime_le_of_specializes U hr hx hrx
    rw [closureIdealAt, vanishingIdeal_closure_ideal U r hr]
    have hd : Disjoint (Q.primeCompl : Set Γ(X, U.1))
        ((U.2.primeIdealOf ⟨r, hr⟩).asIdeal : Set Γ(X, U.1)) := by
      simp [Ideal.primeCompl, ← le_compl_iff_disjoint_left, hRQ]
    haveI : (U.2.primeIdealOf ⟨r, hr⟩).asIdeal.IsPrime := PrimeSpectrum.isPrime _
    exact IsLocalization.comap_map_of_isPrime_disjoint Q.primeCompl _ this hd
  intro h
  apply hpq
  have h2 := key p hpU hpx
  rw [h, key q hqU hqx] at h2
  have h3 : U.2.primeIdealOf ⟨q, hqU⟩ = U.2.primeIdealOf ⟨p, hpU⟩ := PrimeSpectrum.ext h2
  have h4 := congrArg U.2.fromSpec h3
  rwa [U.2.fromSpec_primeIdealOf, U.2.fromSpec_primeIdealOf, eq_comm] at h4

end ArithCoh.Deligne.Noether
