import RequestProject.Faltings.Calculus.OriginalRegularModelComponentGenerator
import RequestProject.Faltings.Calculus.LocalPrincipalMaximalIdeal
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Kaplansky
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-! # Roadmap M2 (Lane K), local layer: the stalks of the surface are factorial

The local algebra behind "Weil = Cartier" on the regular arithmetic surface.

* `frrCanonical_regularLocal_uniqueFactorization`: a Noetherian regular local domain of
  Krull dimension ≤ 2 is a UFD. Proof: Kaplansky's criterion. A nonzero prime `I` contains a
  nonzero `x`; a minimal prime `P` of `(x)` inside `I` has height one (Krull's principal ideal
  theorem, and `P ≠ ⊥`), so `P = (t)` by `local_heightOne_regularGenerator_of_regular_dim_le_two`,
  and `t` is a prime element in `I`.
* `frrCanonical_span_prime_height`: in a Noetherian domain a prime element spans a height-one
  prime. With the previous item: height-one primes of a stalk are exactly the `(t)`, `t` prime.
* `frrCanonical_stalk_uniqueFactorization`: every stalk of `C.X` is a UFD (regular, dim ≤ 2).
* `frrCanonical_regularLocal_dvr`, `frrCanonical_stalk_dvr`: at a codimension-one point the
  stalk is a DVR (the order `ord_p` of the plan in `M2_PROBE.md` is its valuation).
* `frrCanonical_functionField_factorization`: every nonzero rational function is, in the stalk
  at any point `x`, a unit times a quotient of products of prime elements of `O_{X,x}`.

Hypotheses (status word: built once `lake build` passes): `IsIntegral C.X`, `hregular`, `hdim`,
exactly as in `ArithCoh.Faltings.RR.riemannRoch`. No sorry, no axiom.
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry IsLocalRing NumberField
open ArithCoh.Curves ArithCoh.Faltings.Calculus

namespace ArithCoh.Faltings.CanonicalCartier

section Algebra
variable {A : Type*} [CommRing A] [IsNoetherianRing A] [IsDomain A]

/-- In a Noetherian domain a prime element spans a prime of height exactly one. -/
theorem frrCanonical_span_prime_height {t : A} (ht : Prime t) :
    (Ideal.span {t}).height = 1 := by
  haveI : (Ideal.span {t}).IsPrime := (Ideal.span_singleton_prime ht.ne_zero).mpr ht
  have hmin : Ideal.span {t} ∈ (Ideal.span {t}).minimalPrimes :=
    ⟨⟨inferInstance, le_rfl⟩, fun _ hq _ => hq.2⟩
  have hle : (Ideal.span {t}).height ≤ 1 :=
    Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ hmin
  have hne : (Ideal.span {t}).height ≠ 0 := by
    rw [Ideal.height_eq_primeHeight, Ne, Ideal.primeHeight_eq_zero_iff,
      IsDomain.minimalPrimes_eq_singleton_bot, Set.mem_singleton_iff,
      Ideal.span_singleton_eq_bot]
    exact ht.ne_zero
  have h1 : (1 : ℕ∞) ≤ (Ideal.span {t}).height := ENat.one_le_iff_ne_zero.mpr hne
  exact le_antisymm hle h1

variable [IsLocalRing A]

/-- A nonzero prime of a regular local domain of dimension ≤ 2 contains a prime element. -/
theorem frrCanonical_regularLocal_exists_prime_mem
    (hregular : ((maximalIdeal A).spanFinrank : WithBot ℕ∞) = ringKrullDim A)
    (hdim : ringKrullDim A ≤ 2)
    (I : Ideal A) (hI : I ≠ ⊥) (hIp : I.IsPrime) : ∃ x ∈ I, Prime x := by
  obtain ⟨x, hxI, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  have hspan : Ideal.span {x} ≤ I := (Ideal.span_singleton_le_iff_mem I).mpr hxI
  obtain ⟨P, hPmin, hPI⟩ := Ideal.exists_minimalPrimes_le hspan
  haveI hPp : P.IsPrime := hPmin.1.1
  have hle : P.height ≤ 1 :=
    Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ hPmin
  have hxP : x ∈ P := hPmin.1.2 (Ideal.mem_span_singleton_self x)
  have hne : P.height ≠ 0 := by
    rw [Ideal.height_eq_primeHeight, Ne, Ideal.primeHeight_eq_zero_iff,
      IsDomain.minimalPrimes_eq_singleton_bot, Set.mem_singleton_iff]
    intro hP
    rw [hP] at hxP
    exact hx0 ((Submodule.mem_bot A).mp hxP)
  have hheight : P.height = 1 :=
    le_antisymm hle (ENat.one_le_iff_ne_zero.mpr hne)
  obtain ⟨t, hPt, ht0, -⟩ :=
    local_heightOne_regularGenerator_of_regular_dim_le_two hregular hdim P hheight
  have htprime : Prime t := by
    rw [← Ideal.span_singleton_prime ht0, ← hPt]
    exact hPp
  refine ⟨t, hPI ?_, htprime⟩
  rw [hPt]
  exact Ideal.mem_span_singleton_self t

/-- **A regular local domain of dimension ≤ 2 is factorial** (Kaplansky's criterion). -/
theorem frrCanonical_regularLocal_uniqueFactorization
    (hregular : ((maximalIdeal A).spanFinrank : WithBot ℕ∞) = ringKrullDim A)
    (hdim : ringKrullDim A ≤ 2) : UniqueFactorizationMonoid A :=
  UniqueFactorizationMonoid.iff_exists_prime_mem_of_isPrime.mpr
    (fun I hI hIp => frrCanonical_regularLocal_exists_prime_mem hregular hdim I hI hIp)

/-- In a regular local domain of dimension ≤ 2 the height-one primes are exactly the ideals
spanned by prime elements. -/
theorem frrCanonical_regularLocal_heightOne_iff
    (hregular : ((maximalIdeal A).spanFinrank : WithBot ℕ∞) = ringKrullDim A)
    (hdim : ringKrullDim A ≤ 2) (P : Ideal A) :
    (P.IsPrime ∧ P.height = 1) ↔ ∃ t : A, Prime t ∧ P = Ideal.span {t} := by
  constructor
  · rintro ⟨hPp, hheight⟩
    obtain ⟨t, hPt, ht0, -⟩ :=
      local_heightOne_regularGenerator_of_regular_dim_le_two hregular hdim P hheight
    refine ⟨t, ?_, hPt⟩
    rw [← Ideal.span_singleton_prime ht0, ← hPt]
    exact hPp
  · rintro ⟨t, ht, rfl⟩
    exact ⟨(Ideal.span_singleton_prime ht.ne_zero).mpr ht, frrCanonical_span_prime_height ht⟩

/-- A regular local domain of dimension one is a discrete valuation ring. -/
theorem frrCanonical_regularLocal_dvr
    (hregular : ((maximalIdeal A).spanFinrank : WithBot ℕ∞) = ringKrullDim A)
    (hdim1 : ringKrullDim A = 1) : IsDiscreteValuationRing A := by
  have hh := IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := A)
  rw [hdim1] at hh
  have hheight : (maximalIdeal A).height = 1 := by exact_mod_cast hh
  have hdim : ringKrullDim A ≤ 2 := by rw [hdim1]; exact_mod_cast (by norm_num : (1 : ℕ) ≤ 2)
  have hm : (maximalIdeal A).IsPrincipal :=
    local_heightOne_principal_of_regular_dim_le_two hregular hdim (maximalIdeal A) hheight
  letI : IsPrincipalIdealRing A := local_principalIdealRing_of_maximalIdeal_principal hm
  have hne : maximalIdeal A ≠ ⊥ := by
    intro hbot
    rw [hbot, Ideal.height_bot] at hheight
    exact zero_ne_one hheight
  exact { not_a_field' := hne }

end Algebra

section Surface
variable {K : Type} [Field K] [NumberField K]

/-- **The stalks of the regular arithmetic surface are UFDs.** -/
theorem frrCanonical_stalk_uniqueFactorization
    (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
    (hregular : ∀ y : C.X,
      ((maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
        ringKrullDim (C.X.presheaf.stalk y))
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2) (x : C.X) :
    UniqueFactorizationMonoid (C.X.presheaf.stalk x) := by
  haveI : IsLocallyNoetherian C.X := originalProjectiveCurve_isLocallyNoetherian C
  exact frrCanonical_regularLocal_uniqueFactorization (hregular x) (hdim x)

/-- **The stalk at a codimension-one point is a DVR.** -/
theorem frrCanonical_stalk_dvr
    (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
    (hregular : ∀ y : C.X,
      ((maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
        ringKrullDim (C.X.presheaf.stalk y))
    (x : C.X) (hx : ringKrullDim (C.X.presheaf.stalk x) = 1) :
    IsDiscreteValuationRing (C.X.presheaf.stalk x) := by
  haveI : IsLocallyNoetherian C.X := originalProjectiveCurve_isLocallyNoetherian C
  exact frrCanonical_regularLocal_dvr (hregular x) hx

/-- **Local factorization of a rational function.** At every point `x`, a nonzero element `f`
of the function field satisfies `f · ∏ b = u · ∏ a` with `u` a unit of `O_{X,x}` and `a`, `b`
finite multisets of prime elements of `O_{X,x}`. -/
theorem frrCanonical_functionField_factorization
    (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
    (hregular : ∀ y : C.X,
      ((maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
        ringKrullDim (C.X.presheaf.stalk y))
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2) (x : C.X)
    (f : C.X.functionField) (hf : f ≠ 0) :
    ∃ (u : (C.X.presheaf.stalk x)ˣ) (a b : Multiset (C.X.presheaf.stalk x)),
      (∀ p ∈ a, Prime p) ∧ (∀ p ∈ b, Prime p) ∧
      f * algebraMap (C.X.presheaf.stalk x) C.X.functionField b.prod =
        algebraMap (C.X.presheaf.stalk x) C.X.functionField ((u : C.X.presheaf.stalk x) * a.prod) := by
  haveI := frrCanonical_stalk_uniqueFactorization C hregular hdim x
  obtain ⟨n, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := C.X.presheaf.stalk x) f
  have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hf (by rw [map_zero, zero_div])
  obtain ⟨a, ha, hna⟩ := WfDvdMonoid.exists_factors n hn0
  obtain ⟨b, hb, hdb⟩ := WfDvdMonoid.exists_factors d hd0
  obtain ⟨un, hun⟩ := hna
  obtain ⟨ud, hud⟩ := hdb
  -- `a.prod * un = n` and `b.prod * ud = d`.
  refine ⟨un * ud⁻¹, a, b, fun p hp => UniqueFactorizationMonoid.irreducible_iff_prime.mp (ha p hp),
    fun p hp => UniqueFactorizationMonoid.irreducible_iff_prime.mp (hb p hp), ?_⟩
  have hdK : algebraMap (C.X.presheaf.stalk x) C.X.functionField d ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hd
  have hbprod : b.prod = d * ((ud⁻¹ : (C.X.presheaf.stalk x)ˣ) : C.X.presheaf.stalk x) := by
    rw [← hud, mul_assoc, Units.mul_inv, mul_one]
  rw [hbprod, ← hun, Units.val_mul, map_mul, map_mul, map_mul, map_mul]
  field_simp

end Surface

end ArithCoh.Faltings.CanonicalCartier
