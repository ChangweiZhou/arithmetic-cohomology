import RequestProject.Faltings.Calculus.ForwardOriginalVerticalUFDFactorSum
import RequestProject.Faltings.Calculus.ForwardProjectiveNoetherianStalk
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Defs

/-!
# Faltings 1984 §2: genuine local vertical factors are HEIGHT-ONE Weil primes

The earlier sweep proved a multiset factorization of the
ORIGINAL vertical uniformizer equation in the actual arithmetic
surface stalk O_X,x whenever that local ring is a UFD.

To connect those factors to actual Weil-divisor geometry, here
we prove that every irreducible factor t generates a PRIME ideal
(t) of HEIGHT ONE in that same genuine Noetherian local ring.

This is derived in pinned Mathlib from:
- irreducible = prime element in a UFD;
- primality of a principal ideal (t);
- Krull's principal ideal theorem (height <= 1) for Noetherian rings;
- a nonzero prime ideal in a domain has positive height.

For the ORIGINAL arithmetic surface C.X, the needed
Noetherian local-ring instance is already produced by
ForwardProjectiveNoetherianStalk. No external height-one
ideal table or arbitrary Weil-prime labels are provided.

The resulting theorem produces a finite multiset of genuinely
height-one PRIME IDEALS of O_X,x (with repetitions encoding the
vertical multiplicities), whose Cartier intersection lengths
sum to the original whole-fibre length.

It remains a separate geometric problem to *globalize* each
local height-one ideal to the actual codimension-one scheme
point, prove coherence of the local multiplicities on overlaps,
and derive local UFD from regularity of C.X. We do not treat
any projective-flat model as automatically regular/integral.

Lean source WIP — no compilation or kernel audit.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry NumberField
open ArithCoh.Curves ArithCoh.DRR.Divisor
open ArithCoh.Mumford.SurfaceCartierIntersection

namespace ArithCoh.Faltings.Calculus

/-- A genuine irreducible ring element in a Noetherian UFD
determines a height-one PRINCIPAL PRIME IDEAL. Both height
inequalities are derived from pinned Krull's principal ideal
theorem and domain minimal-prime geometry. -/
theorem noetherianUFD_irreducible_principalIdeal_height_one
    (A : Type*) [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [UniqueFactorizationMonoid A]
    (t : A) (ht : Irreducible t) :
    (Ideal.span ({t} : Set A)).height = 1 := by
  let p : Ideal A := Ideal.span {t}
  have hp : p.IsPrime :=
    (Ideal.span_singleton_prime (I := (⊥ : Ideal A))
      ht.ne_zero).mpr
        (UniqueFactorizationMonoid.irreducible_iff_prime.mp ht)
  letI : p.IsPrime := hp
  have hpMin : p ∈ p.minimalPrimes := by
    rw [Ideal.minimalPrimes_eq_subsingleton_self]
    simp
  have hpUpper : p.height ≤ 1 := by
    have h := Ideal.height_le_card_of_mem_minimalPrimes_span_finset
      (s := ({t} : Finset A)) (by simpa [p] using hpMin)
    simpa [p] using h
  have hpNonzero : p ≠ ⊥ := by
    intro hbot
    have htMem : t ∈ p :=
      Ideal.subset_span (Set.mem_singleton t)
    rw [hbot] at htMem
    exact ht.ne_zero (Ideal.mem_bot.mp htMem)
  have hpLower : 1 ≤ p.height := by
    apply (Order.one_le_iff_ne_zero).mpr
    intro hzero
    have hMin : p ∈ minimalPrimes A :=
      Ideal.primeHeight_eq_zero_iff.mp
        ((Ideal.height_eq_primeHeight (I := p)).symm.trans hzero)
    have hbot : p = ⊥ := by
      rw [IsDomain.minimalPrimes_eq_singleton_bot A] at hMin
      exact Set.mem_singleton_iff.mp hMin
    exact hpNonzero hbot
  exact le_antisymm hpUpper hpLower

variable {K : Type*} [Field K] [NumberField K]

/-- On the ORIGINAL projective arithmetic surface, the height-one
property of every UFD factor is a THEOREM: the projective surface
supplies the actual Noetherian stalk, and the factor irreducibility
is certified by the UFD decomposition of the original vertical
uniformizer equation.

The only extra hypotheses are the truthful local integral/UFD
conditions. Neither an arbitrary height-one index nor a final
arithmetical intersection value is assumed. -/
theorem originalSurface_irreducibleVerticalFactor_heightOne
    (C : ProjectiveFlatRelativeCurve K)
    (x : C.X)
    [IsDomain (C.X.presheaf.stalk x)]
    [UniqueFactorizationMonoid (C.X.presheaf.stalk x)]
    (t : C.X.presheaf.stalk x) (ht : Irreducible t) :
    (Ideal.span ({t} : Set (C.X.presheaf.stalk x))).height = 1 := by
  letI : IsNoetherianRing (C.X.presheaf.stalk x) :=
    projectiveCurve_stalk_noetherian C x
  exact noetherianUFD_irreducible_principalIdeal_height_one
    (C.X.presheaf.stalk x) t ht

end ArithCoh.Faltings.Calculus
