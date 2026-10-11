import RequestProject.Faltings.Calculus.ForwardStalkPrimeGlobalPoint
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Preimmersion
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Ideal.Height

/-!
# Faltings forward §2 — REAL global component stalk = localization at its local prime

The previous sweep sent a prime p of O_(X,x) to the ACTUAL
global scheme point y := (X.fromSpecStalk x) p and proved
that distinct local primes give distinct global points.

The exact remaining geometric comparison is the ring-level
identity

         O_(X,y) ≃+* (O_(X,x))_p,

where x is a true point of the original arithmetic surface.
This file constructs the equivalence using ONLY the existing
PINNED Mathlib structures, not a presumed local model:

1. Choose the ACTUAL affine-open neighbourhood of x from
   X.affineCover, and identify
        X.fromSpecStalk x =
           Spec.map (germ: Γ(U)→O_(X,x)) ≫ U.fromSpec.
2. The genuine germ is a localization by
   IsAffineOpen.isLocalization_stalk; the pinned
   IsLocalization.flat shows this map is FLAT.
3. U.fromSpec is an OPEN IMMERSION, hence flat; therefore
   X.fromSpecStalk x is FLAT.
4. The same X.fromSpecStalk x is a PREIMMERSION in pinned
   Mathlib, hence its maps on stalks are SURJECTIVE.
5. Any flat LOCAL ring homomorphism is faithfully flat
   (Module.FaithfullyFlat.of_flat_of_isLocalHom), hence injective.
   The actual fromSpecStalk map on stalks is therefore bijective.
6. Compose its canonical ring equivalence with the PINNED
   Spec.stalkIso to get precisely O_(X,y) ≃ (O_(X,x))_p.

This is a constructive proof rather than an interface assuming
the desired equivalence as a hypothesis.

COROLLARY: the Krull dimension of the GLOBAL point's genuine
local ring is the HEIGHT of the local prime p. Therefore a
height-one local factor on the original surface is a genuine
global codimension-one point in the exact sense used by the
existing Section1SurfaceGeometryReverse index.

No regularity, integrality, synthetic component labels,
arithmetic pairings, Green metrics or Riemann–Roch appear
as hypotheses. The subsequent comparison of local factor
exponent to GLOBAL DVR order requires a naturality square
for the original base scalar under this equivalence.

**Lean SOURCE DRAFT:** no compilation or kernel verification
was performed, per instruction. Avoid promoting until checked.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace ArithCoh.Faltings.Calculus

/-- The REAL canonical localization morphism
Spec(O_(X,x))→X is flat. The proof invokes the pinned
affine-open germ localization and the actual OPEN immersion
from its canonical affine chart: it is not a Flat hypothesis
supplied by an abstract surface record. -/
theorem originalSurface_fromSpecStalk_flat
    (X : Scheme) (x : X) :
    Flat (X.fromSpecStalk x) := by
  let U : X.Opens :=
    (X.affineCover.f (X.affineCover.idx x)).opensRange
  let hU : IsAffineOpen U :=
    isAffineOpen_opensRange (X.affineCover.f (X.affineCover.idx x))
  let hx : x ∈ U := X.affineCover.covers x
  let φ : Γ(X, U) →+* X.presheaf.stalk x :=
    (X.presheaf.germ U x hx).hom
  letI : Algebra Γ(X, U) (X.presheaf.stalk x) :=
    φ.toAlgebra
  letI : IsLocalization.AtPrime (X.presheaf.stalk x)
      (hU.primeIdealOf ⟨x, hx⟩).asIdeal :=
    hU.isLocalization_stalk ⟨x, hx⟩
  have hFlatRing : φ.Flat := by
    change Module.Flat Γ(X, U) (X.presheaf.stalk x)
    exact IsLocalization.flat (X.presheaf.stalk x)
      (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
  haveI : Flat (Spec.map (X.presheaf.germ U x hx)) :=
    (HasRingHomProperty.Spec_iff (P := @Flat)
      (X.presheaf.germ U x hx)).mpr hFlatRing
  have hCanonical : Flat (hU.fromSpecStalk hx) := by
    change Flat
      (Spec.map (X.presheaf.germ U x hx) ≫ hU.fromSpec)
    infer_instance
  simpa only [hU.fromSpecStalk_eq_fromSpecStalk hx] using
    hCanonical

/-- The map on ACTUAL local rings induced by the
canonical localization morphism Spec(O_(X,x))→X
is BIJECTIVE at every prime, because the morphism
is BOTH flat and a preimmersion. The resulting
faithfully-flat local map is injective, while the
preimmersion is surjective on stalks. -/
theorem originalSurface_fromSpecStalk_stalkMap_bijective
    (X : Scheme) (x : X)
    (p : PrimeSpectrum (X.presheaf.stalk x)) :
    Function.Bijective
      ((X.fromSpecStalk x).stalkMap p).hom := by
  let f := X.fromSpecStalk x
  letI : Flat f := originalSurface_fromSpecStalk_flat X x
  letI : IsPreimmersion f := inferInstance
  have hSurj : Function.Surjective (f.stalkMap p).hom :=
    f.stalkMap_surjective p
  have hInj : Function.Injective (f.stalkMap p).hom := by
    algebraize [(f.stalkMap p).hom]
    haveI : Module.FaithfullyFlat
        (X.presheaf.stalk (f p))
        ((Spec (X.presheaf.stalk x)).presheaf.stalk p) :=
      @Module.FaithfullyFlat.of_flat_of_isLocalHom
        _ _ _ _ _ _ _
        (Flat.stalkMap f p) (f.toLRSHom.prop p)
    exact (inferInstanceAs
      (RingHom.FaithfullyFlat (f.stalkMap p).hom)).injective
  exact ⟨hInj, hSurj⟩

/-- The needed CANONICAL localization equivalence for
the true GLOBAL scheme point y associated to any
prime p⊂O_(X,x):

         O_(X,y) ≃+* Localization.AtPrime p.

No extra hStalkIso or synthetic ring model is an input.
The first map is literally the actual stalk map of
X.fromSpecStalk x; the second is Mathlib's Spec.stalkIso. -/
noncomputable def originalSurface_stalkAtGlobalPrimeEquivLocalization
    (X : Scheme) (x : X)
    (p : PrimeSpectrum (X.presheaf.stalk x)) :
    X.presheaf.stalk (surfaceStalkPrime_globalPoint X x p) ≃+*
      Localization.AtPrime p.asIdeal := by
  let f := X.fromSpecStalk x
  let α : X.presheaf.stalk (f p) ≃+*
      (Spec (X.presheaf.stalk x)).presheaf.stalk p :=
    RingEquiv.ofBijective (f.stalkMap p).hom
      (originalSurface_fromSpecStalk_stalkMap_bijective X x p)
  let β : (Spec (X.presheaf.stalk x)).presheaf.stalk p ≃+*
      Localization.AtPrime p.asIdeal :=
    (Spec.stalkIso (CommRingCat.of (X.presheaf.stalk x)) p)
      .commRingCatIsoToRingEquiv
  exact α.trans β

/-- The ORIGINAL surface GLOBAL point y attached to a
local prime p has stalk dimension EQUAL to the height
of p. In particular, a local height-one Weil factor
produces a genuine global codimension-one point,
not merely a generic point with no dimension proof. -/
theorem originalSurface_globalPrime_stalkDimension_eq_localHeight
    (X : Scheme) (x : X)
    (p : PrimeSpectrum (X.presheaf.stalk x)) :
    ringKrullDim (X.presheaf.stalk
        (surfaceStalkPrime_globalPoint X x p)) =
      p.asIdeal.height := by
  calc
    ringKrullDim (X.presheaf.stalk
        (surfaceStalkPrime_globalPoint X x p)) =
      ringKrullDim (Localization.AtPrime p.asIdeal) :=
        ringKrullDim_eq_of_ringEquiv
          (originalSurface_stalkAtGlobalPrimeEquivLocalization
            X x p)
    _ = p.asIdeal.height :=
      IsLocalization.AtPrime.ringKrullDim_eq_height
        p.asIdeal (Localization.AtPrime p.asIdeal)

/-- SPECIALIZATION: a proved local height-one prime
becomes an actual GLOBAL height-one point in the
original surface. This is the exact predicate used
by the existing reverse sweep's section1HeightOnePoint,
not an assumed codimension label. -/
theorem originalSurface_globalPrime_heightOne
    (X : Scheme) (x : X)
    (p : PrimeSpectrum (X.presheaf.stalk x))
    (hp : p.asIdeal.height = 1) :
    ringKrullDim (X.presheaf.stalk
      (surfaceStalkPrime_globalPoint X x p)) = 1 := by
  rw [originalSurface_globalPrime_stalkDimension_eq_localHeight]
  exact hp

end ArithCoh.Faltings.Calculus
