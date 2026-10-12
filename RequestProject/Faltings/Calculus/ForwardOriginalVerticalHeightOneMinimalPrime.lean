import RequestProject.Faltings.Calculus.ForwardOriginalFullVerticalHeightOneByKrull
import RequestProject.Faltings.Calculus.ForwardOriginalWeilGlobalMultiplicityCanonical
import RequestProject.Faltings.Calculus.ForwardOriginalVerticalHeightOneFactors
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-!
# Faltings §2 — height-one vertical prime ⇔ minimal prime over the fibre equation

The genuine special-fibre components can be described in
two LOCAL ways:

1. Forward UFD decomposition:
   height-one prime P in O_(X,x) containing the true
   pulled-back base uniformizer π_x.

2. Scheme-theoretic fibre:
   minimal primes of the principal ideal (π_x).

Both descriptions agree for an integral Noetherian
arithmetic model, and this is a mathematical theorem,
not a choice of a divisor component table.

This file proves the direction missing from the
previous Krull-principal-ideal argument:

If A is a Noetherian domain, π≠0, and P is a
height-one prime with π∈P, then P is MINIMAL
among all prime ideals containing (π).

Proof: if a strictly smaller prime Q lies between
(π) and P, strict monotonicity of prime height
forces ht(Q)=0. In a domain the ONLY minimal
prime is (0). But π≠0 lies in Q, contradiction.

Specializing to the ORIGINAL arithmetic surface
recovers the minimal-prime description for every
true UFD factor of the actual vertical equation
from C.f and the number-field local uniformizer.

This is the ring-theoretic mechanism that will
identify the E-visible height-one points with
a SUBSET of the complete irreducible-component
generic-point set of X_v, once the genuine
scheme-theoretic fibre quotient-to-stalk
minimal-prime correspondence is transported.

No arithmetic pairing, length or Green metric is
an assumption or conclusion here.

Lean SOURCE WIP, intentionally no build.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry NumberField
open ArithCoh.Curves ArithCoh.DRR.Divisor

namespace ArithCoh.Faltings.Calculus

/-- A genuine height-one prime in a Noetherian DOMAIN,
containing a NONZERO element π, is a minimal prime
of the principal ideal (π). This proves that the
vertical UFD factors are exhaustive in the
SCHEME-THEORETIC fibre's support rather than just
prime ideals of the correct height. -/
theorem originalDomain_heightOnePrime_minimalOverNonzeroPrincipal
    (A : Type*) [CommRing A] [IsDomain A]
    [IsNoetherianRing A]
    (π : A) (hπ : π ≠ 0)
    (P : Ideal A) [P.IsPrime]
    (hPheight : P.height = 1)
    (hπMem : π ∈ P) :
    P ∈ (Ideal.span ({π} : Set A)).minimalPrimes := by
  have hIleP : Ideal.span ({π} : Set A) ≤ P :=
    Ideal.span_singleton_le_iff_mem.mpr hπMem
  refine ⟨⟨inferInstance, hIleP⟩, ?_⟩
  intro Q hQ hQle
  haveI : Q.IsPrime := hQ.1
  have hQeqP : Q = P := by
    by_contra hneq
    have hStrict : Q < P := lt_of_le_of_ne hQle hneq
    have hHeightStrict : Q.height < P.height :=
      Ideal.height_strict_mono_of_is_prime hStrict
    rw [hPheight] at hHeightStrict
    have hQheightZero : Q.height = 0 := by
      by_contra hzero
      have hOne : (1 : ℕ∞) ≤ Q.height :=
        (Order.one_le_iff_ne_zero).mpr hzero
      exact (not_lt_of_ge hOne) hHeightStrict
    have hQMin : Q ∈ minimalPrimes A :=
      Ideal.primeHeight_eq_zero_iff.mp
        ((Ideal.height_eq_primeHeight (I := Q)).symm.trans
          hQheightZero)
    have hQbot : Q = ⊥ := by
      rw [IsDomain.minimalPrimes_eq_singleton_bot A] at hQMin
      exact Set.mem_singleton_iff.mp hQMin
    have hπInQ : π ∈ Q :=
      hQ.2 (Ideal.subset_span (Set.mem_singleton π))
    have hπZero : π = 0 := by
      have : π ∈ (⊥ : Ideal A) := hQbot ▸ hπInQ
      exact Ideal.mem_bot.mp this
    exact hπ hπZero
  exact le_of_eq hQeqP.symm

variable {K : Type} [Field K] [NumberField K]

/-- On the ORIGINAL arithmetic surface, every genuine
height-one local prime containing the pulled-back
number-field uniformizer is already a MINIMAL prime
over the actual principal fibre equation. No
additional hMinimal property or selected local
component index is supplied. -/
theorem originalSurface_localVerticalHeightOne_minimalOverBase
    (C : ProjectiveFlatRelativeCurve K)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (x : C.X) (hx : C.f x = originalFiniteBasePrime v)
    [IsDomain (C.X.presheaf.stalk x)]
    (P : PrimeSpectrum (C.X.presheaf.stalk x))
    (hHeight : P.asIdeal.height = 1)
    (hπMem :
      originalSurface_canonicalVerticalEquationAt C v x hx ∈
        P.asIdeal) :
    P.asIdeal ∈
      (Ideal.span
        ({originalSurface_canonicalVerticalEquationAt C v x hx} :
          Set (C.X.presheaf.stalk x))).minimalPrimes := by
  letI : IsNoetherianRing (C.X.presheaf.stalk x) :=
    projectiveCurve_stalk_noetherian C x
  exact originalDomain_heightOnePrime_minimalOverNonzeroPrincipal
    (C.X.presheaf.stalk x)
    (originalSurface_canonicalVerticalEquationAt C v x hx)
    (originalSurface_canonicalVerticalEquationAt_ne_zero C v x hx)
    P.asIdeal hHeight hπMem

/-- In particular, each actual irreducible local
factor of the original vertical uniformizer
corresponds to a minimal prime of its original
scheme-theoretic principal fibre ideal.
The necessary height-one property follows from
the earlier UFD + Krull principal-ideal producer. -/
theorem originalSurface_verticalFactor_minimalPrime
    (C : ProjectiveFlatRelativeCurve K)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (x : C.X) (hx : C.f x = originalFiniteBasePrime v)
    [IsDomain (C.X.presheaf.stalk x)]
    [UniqueFactorizationMonoid (C.X.presheaf.stalk x)]
    (t : C.X.presheaf.stalk x)
    (ht : Irreducible t)
    (htDiv :
      t ∣ originalSurface_canonicalVerticalEquationAt C v x hx) :
    Ideal.span ({t} : Set (C.X.presheaf.stalk x)) ∈
      (Ideal.span
        ({originalSurface_canonicalVerticalEquationAt C v x hx} :
          Set (C.X.presheaf.stalk x))).minimalPrimes := by
  let P : PrimeSpectrum (C.X.presheaf.stalk x) :=
    ⟨Ideal.span {t},
      (Ideal.span_singleton_prime
        (I := (⊥ : Ideal (C.X.presheaf.stalk x))) ht.ne_zero).mpr
        (UniqueFactorizationMonoid.irreducible_iff_prime.mp ht)⟩
  have hHeight : P.asIdeal.height = 1 :=
    originalSurface_irreducibleVerticalFactor_heightOne C x t ht
  have hπMem :
      originalSurface_canonicalVerticalEquationAt C v x hx ∈
        P.asIdeal := by
    obtain ⟨a, ha⟩ := htDiv
    exact Ideal.mem_span_singleton'.mpr ⟨a, ha.symm⟩
  exact originalSurface_localVerticalHeightOne_minimalOverBase
    C v x hx P hHeight hπMem

end ArithCoh.Faltings.Calculus
