import RequestProject.Faltings.Calculus.ForwardOriginalVerticalGeometricFactorization
import RequestProject.Faltings.Calculus.ForwardOriginalVerticalHeightOneFactors
import RequestProject.Faltings.Calculus.ForwardOriginalVerticalGlobalFactorPoints
import Mathlib.RingTheory.UniqueFactorizationDomain.Defs
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-!
# Faltings §2: exhaustiveness of TRUE local vertical Weil component factors

The previous forward sweep PRODUCED a finite multiset of
irreducible factors of the original vertical equation π in
the true original surface stalk A=O_(X,x), together with
height-one prime ideals and global points of X.

To say that the factors are ALL vertical components through x,
we must also prove the converse:

   every height-one prime P of A containing π
   equals the principal ideal (t) of a UFD factor t of π.

This is mathematical, not a numbering convention. The proof:
1. Use pinned UFD factorization of the original π.
2. Since π lies in prime P, primality forces an
   irreducible factor t of π to lie in P.
3. The principal ideal (t) is a TRUE height-one prime
   by Krull's principal ideal theorem.
4. The strict monotonicity of prime heights in a
   Noetherian ring excludes (t) strictly inside P,
   because both have height 1.
5. Therefore (t)=P; the canonical fromSpecStalk
   map sends this ideal to exactly the same ORIGINAL
   scheme point.

In particular the produced local factor-prime classes
are EXHAUSTIVE among all height-one local primes
containing the vertical-fibre equation π, not merely a
convenient subset. Repeated factors encode true
multiplicities.

The only remaining geometric global comparison is proving
that the height of these local primes is the codimension
of their actual GLOBAL points and identifying the
multiplicities consistently across different surface stalks.

No arbitrary component chart, pairing value, Green term or
theorem conclusion is supplied as a hypothesis.
Lean source WIP, no compilation.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry NumberField
open ArithCoh.Curves ArithCoh.DRR.Divisor

namespace ArithCoh.Faltings.Calculus

/-- The height-one primes of a Noetherian UFD containing a
nonzero element π are EXACTLY the principal ideals generated
by irreducible factors of π.

Existence is from the pinned UFD factorization, and equality
is from prime-height strict monotonicity plus the principal
ideal theorem. No height-one component list is an input. -/
theorem noetherianUFD_heightOnePrime_over_eq_irreducibleFactor
    (A : Type*) [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [UniqueFactorizationMonoid A]
    (π : A) (hπNonzero : π ≠ 0)
    (P : Ideal A) [hPprime : P.IsPrime]
    (hHeight : P.height = 1)
    (hπMem : π ∈ P) :
    ∃ t : A, Irreducible t ∧ t ∣ π ∧
      Ideal.span ({t} : Set A) = P := by
  obtain ⟨f, hIrred, hAssociated⟩ :=
    WfDvdMonoid.exists_factors π hπNonzero
  obtain ⟨u : Aˣ, hu : f.prod * (u : A) = π⟩ := hAssociated
  have hMul : f.prod * (u : A) ∈ P := by
    rw [hu]
    exact hπMem
  have hProd : f.prod ∈ P := by
    rcases hPprime.mem_or_mem hMul with hf | hUnit
    · exact hf
    · exact False.elim
        (hPprime.ne_top (P.eq_top_of_isUnit_mem u.isUnit hUnit))
  obtain ⟨t, htMem, htInP⟩ :=
    (hPprime.multiset_prod_mem_iff_exists_mem f).mp hProd
  have htIrred : Irreducible t := hIrred t htMem
  let I : Ideal A := Ideal.span {t}
  have hIprime : I.IsPrime :=
    (Ideal.span_singleton_prime
      (I := (⊥ : Ideal A)) htIrred.ne_zero).mpr
      (UniqueFactorizationMonoid.irreducible_iff_prime.mp htIrred)
  letI : I.IsPrime := hIprime
  have hIHeight : I.height = 1 :=
    noetherianUFD_irreducible_principalIdeal_height_one A t htIrred
  have hIleP : I ≤ P :=
    Ideal.span_singleton_le_iff_mem.mpr htInP
  have hIeqP : I = P := by
    apply eq_of_le_of_not_lt hIleP
    intro hStrict
    have hHeightStrict : I.height < P.height :=
      Ideal.height_strict_mono_of_is_prime hStrict
    rw [hIHeight, hHeight] at hHeightStrict
    exact (lt_irrefl (1 : ℕ∞)) hHeightStrict
  have htDiv : t ∣ π :=
    (Multiset.dvd_prod htMem).trans ⟨(u : A), hu.symm⟩
  exact ⟨t, htIrred, htDiv, hIeqP⟩

variable {K : Type*} [Field K] [NumberField K]

/-- On an ORIGINAL arithmetic surface Noetherian stalk,
every genuine height-one local prime P containing the
ORIGINAL finite-place vertical equation π is one of
the local prime factors of π, and its global scheme
point is the actual canonical point attached to that
factor.

The local integral/UFD assumptions are honest extra
geometric conditions. They are not consequences of
projective flatness alone. -/
theorem originalSurface_heightOneVerticalPrime_is_actualFactorPoint
    (C : ProjectiveFlatRelativeCurve K)
    (x : C.X)
    [IsDomain (C.X.presheaf.stalk x)]
    [UniqueFactorizationMonoid (C.X.presheaf.stalk x)]
    (π : C.X.presheaf.stalk x)
    (hπNonzero : π ≠ 0)
    (P : PrimeSpectrum (C.X.presheaf.stalk x))
    (hHeight : P.asIdeal.height = 1)
    (hπMem : π ∈ P.asIdeal) :
    ∃ (t : C.X.presheaf.stalk x) (ht : Irreducible t),
      t ∣ π ∧
      surfaceStalkPrime_globalPoint C.X x P =
        originalSurface_irreducibleFactorGlobalPoint
          C x t ht := by
  let A := C.X.presheaf.stalk x
  letI : IsNoetherianRing A :=
    projectiveCurve_stalk_noetherian C x
  obtain ⟨t, ht, htDiv, htPrimeIdeal⟩ :=
    noetherianUFD_heightOnePrime_over_eq_irreducibleFactor
      A π hπNonzero P.asIdeal hHeight hπMem
  refine ⟨t, ht, htDiv, ?_⟩
  change (C.X.fromSpecStalk x) P =
    C.X.fromSpecStalk x
      ⟨Ideal.span {t},
        (Ideal.span_singleton_prime
          (I := (⊥ : Ideal A)) ht.ne_zero).mpr
          (UniqueFactorizationMonoid.irreducible_iff_prime.mp ht)⟩
  congr 1
  apply PrimeSpectrum.ext
  exact htPrimeIdeal.symm

end ArithCoh.Faltings.Calculus
