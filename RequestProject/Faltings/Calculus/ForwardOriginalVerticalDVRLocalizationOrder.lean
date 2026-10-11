import RequestProject.Faltings.Calculus.ForwardOriginalStalkPrimeLocalization
import RequestProject.Faltings.Calculus.ForwardOriginalVerticalGlobalWeilOrder
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.Algebra.Group.Irreducible.Lemmas

/-!
# Faltings §2 — invariance of intrinsic DVR order under the REAL stalk localization equiv

The original vertical Weil coefficient at a GLOBAL height-one
point y was defined in the preceding source from the
ACTUAL original structure sheaf stalk O_(X,y) and its
canonical discrete valuation.

The next mathematical task is to compare it with the
local UFD exponent at a specialization x. The preceding
forward module NOW CONSTRUCTS the needed canonical ring
equivalence

  alpha: O_(X,y) ≃+* (O_(X,x))_P,

where y=X.fromSpecStalk_x(P). This file proves a
necessary, non-numeric bridge:

For any two genuine DVR rings B and L and ring
equivalence alpha:B≃+*L, their actual Mathlib
IsDiscreteValuationRing.addVal valuations coincide
under alpha. The proof is direct from the DVR uniformizer
factorization x=u*pi^n and the EXISTING pinned
IsDiscreteValuationRing.addVal_def, rather than
assuming "valuation normalization".

Consequently the globally defined original vertical
order at y can be computed IN THE CANONICAL
LOCALIZED SURFACE STALK (O_(X,x))_P.

This reduces the remaining local-to-global multiplicity
comparison to the single, exact naturality equation:

  alpha(f_y#(r_v)) = localization_P(f_x#(r_v)).

No numerical equality of the final finite intersection
pairing is passed as a hypothesis.

Source-only Lean draft; no builds/kernel checks.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry NumberField CategoryTheory
open ArithCoh.Curves ArithCoh.DRR.Divisor

namespace ArithCoh.Faltings.Calculus

/-- The genuine normalized DVR order is invariant under a
RING EQUIVALENCE of actual discrete valuation rings.
Both normalization-to-one statements are DERIVED from
pinned DVR factorization and addVal_def.

This is distinct from a false statement about arbitrary
unnormalized valuations under a field isomorphism. -/
theorem originalDVR_addVal_ringEquiv
    {B L : Type*} [CommRing B] [IsDomain B]
    [IsDiscreteValuationRing B]
    [CommRing L] [IsDomain L]
    [IsDiscreteValuationRing L]
    (alpha : B ≃+* L) (a : B) :
    IsDiscreteValuationRing.addVal L (alpha a) =
      IsDiscreteValuationRing.addVal B a := by
  by_cases ha : a = 0
  · subst a
    simp only [map_zero, IsDiscreteValuationRing.addVal_zero]
  obtain ⟨varpi, hvarpi⟩ :=
    IsDiscreteValuationRing.exists_irreducible B
  obtain ⟨n, u, hu⟩ :=
    IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hvarpi
  let u' : Lˣ := Units.map alpha.toMonoidHom u
  have hu' : alpha a = (u' : L) * (alpha varpi) ^ n := by
    rw [hu, map_mul, map_pow]
    rfl
  have hvarpi' : Irreducible (alpha varpi) :=
    (alpha.toMulEquiv.irreducible_iff).mpr hvarpi
  calc
    IsDiscreteValuationRing.addVal L (alpha a) = (n : ℕ∞) :=
      IsDiscreteValuationRing.addVal_def
        (alpha a) u' hvarpi' n hu'
    _ = IsDiscreteValuationRing.addVal B a :=
      (IsDiscreteValuationRing.addVal_def
        a u hvarpi n hu).symm

variable {K : Type*} [Field K] [NumberField K]

/-- TRUE original-global vertical multiplicity, transported
from O_(X,y) to the ACTUAL localization (O_(X,x))_P via
the ring equivalence just constructed geometrically.

The ring at y is assumed a DVR (the real regular-integral
model condition), while the DVR instance of the localization
is DERIVED by transport along the genuine ring equivalence.
No arbitrary target valuation or normalization is an input. -/
theorem originalVerticalWeil_globalOrder_eq_stalkLocalizationOrder
    (C : ProjectiveFlatRelativeCurve K)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (x : C.X)
    (P : PrimeSpectrum (C.X.presheaf.stalk x))
    (hy :
      C.f (surfaceStalkPrime_globalPoint C.X x P) =
        originalFiniteBasePrime v)
    [IsDomain (C.X.presheaf.stalk x)]
    [IsDomain (C.X.presheaf.stalk
      (surfaceStalkPrime_globalPoint C.X x P))]
    [IsDiscreteValuationRing (C.X.presheaf.stalk
      (surfaceStalkPrime_globalPoint C.X x P))] :
    let alpha :=
      originalSurface_stalkAtGlobalPrimeEquivLocalization C.X x P
    letI : IsDiscreteValuationRing
        (Localization.AtPrime P.asIdeal) :=
      alpha.isDiscreteValuationRing
    originalVerticalWeil_globalOrder C v
        (surfaceStalkPrime_globalPoint C.X x P) hy =
      IsDiscreteValuationRing.addVal
        (Localization.AtPrime P.asIdeal)
        (alpha
          ((C.f.stalkMap
            (surfaceStalkPrime_globalPoint C.X x P)).hom
            (hy.symm ▸
              originalFinitePrime_baseStalkUniformizer v))) := by
  let alpha :=
    originalSurface_stalkAtGlobalPrimeEquivLocalization C.X x P
  letI : IsDiscreteValuationRing
      (Localization.AtPrime P.asIdeal) :=
    alpha.isDiscreteValuationRing
  change
    IsDiscreteValuationRing.addVal
      (C.X.presheaf.stalk (surfaceStalkPrime_globalPoint C.X x P))
      ((C.f.stalkMap
        (surfaceStalkPrime_globalPoint C.X x P)).hom
        (hy.symm ▸ originalFinitePrime_baseStalkUniformizer v)) =
    IsDiscreteValuationRing.addVal
      (Localization.AtPrime P.asIdeal)
      (alpha ((C.f.stalkMap
        (surfaceStalkPrime_globalPoint C.X x P)).hom
        (hy.symm ▸ originalFinitePrime_baseStalkUniformizer v)))
  exact (originalDVR_addVal_ringEquiv alpha _).symm

end ArithCoh.Faltings.Calculus
