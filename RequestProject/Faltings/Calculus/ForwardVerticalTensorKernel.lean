import RequestProject.Faltings.Calculus.ForwardFiniteFlatVerticalQuotient
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.Artinian.Module

/-!
# Faltings 1984 §2: genuine affine base-change ideal KERNEL

The unresolved vertical-fibre stalk equation is
  ker(O_E,e -> O_(E_v),z) = image(I_v(x) -> O_E,e).

At the AFFINE ring level Mathlib already has the stronger
`Algebra.TensorProduct.quotIdealMapEquivTensorQuot`:

  B/(I·B) ≃ₐ[B] B ⊗[R] (R/I).

We do NOT reprove that equivalence. Instead we derive the exact
KERNEL statement for the real base-change map B -> B ⊗_R R/I:

  ker(b |-> b ⊗ 1) = I·B.

The proof checks that the actual tensor inclusion is the composite
of the original quotient homomorphism B -> B/(I·B) with the
EXISTING tensor quotient equivalence, then takes its kernel.

This is the missing affine algebra fact behind the source H×V
Cartier stalk comparison. It holds with NO flatness, smoothness,
regularity, finite-length, principal or arithmetic RR hypothesis.

For R=O_K, B a genuine finite O_K-algebra, and any nonzero
prime ideal v, the old DRR theorem proves B/vB is Artinian.
The existing tensor quotient equivalence now transports that
Artinianity to the ACTUAL base-changed tensor algebra
B ⊗_(O_K) (O_K/v), rather than assuming a second Artinian
fibre ring.

Remaining source geometry: identify local rings of the original
schematic fibre E_v with localizations of this tensor algebra,
and map the original surface-stalk vertical ideal into B via
the stalk of E.ι. That is the final affine-to-stalk transition,
not a numerical intersection or metric isometry.

New narrow source module, not accepted until pinned Lean typecheck
and kernel axiom audit.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry NumberField
open scoped TensorProduct

namespace ArithCoh.Faltings.Calculus

/-- Actual tensor base-change kernel of an arbitrary ideal I of R:
the elements killed by B -> B ⊗_R (R/I) form precisely the
EXTENDED IDEAL I·B, proved using the pinned Mathlib
quotient-tensor algebra equivalence. -/
theorem originalAffineVerticalTensor_ker
    (R B : Type*) [CommRing R] [CommRing B] [Algebra R B]
    (I : Ideal R) :
    RingHom.ker
      (Algebra.TensorProduct.includeLeftRingHom
        (R := R) (A := B) (B := R ⧸ I)) =
      I.map (algebraMap R B) := by
  let J : Ideal B := I.map (algebraMap R B)
  let e : (B ⧸ J) ≃ₐ[B] (B ⊗[R] (R ⧸ I)) :=
    Algebra.TensorProduct.quotIdealMapEquivTensorQuot B I
  have he :
      (Algebra.TensorProduct.includeLeftRingHom
        (R := R) (A := B) (B := R ⧸ I)) =
        e.toRingEquiv.toRingHom.comp (Ideal.Quotient.mk J) := by
    ext b
    change (b ⊗ₜ[R] 1) = e (Ideal.Quotient.mk J b)
    exact (Algebra.TensorProduct.quotIdealMapEquivTensorQuot_mk B I b).symm
  rw [he, RingHom.ker_comp_of_injective _ e.injective]
  exact Ideal.mk_ker


/-- Exact LOCAL AFFINE criterion for the reverse kernel inclusion.

Suppose the ACTUAL target local fibre ring T has been identified by
a ring equivalence with the genuine tensor fibre B ⊗_R R/I, and the
original map g:B->T agrees with the canonical tensor inclusion
under that identification. Then the full stalk-kernel equality
follows automatically from the just-proved tensor kernel theorem.

This does NOT assume kernel equality or intersection multiplicity.
Its input is instead the SPECIFIC original geometric affine-stalk
fibre identification still to be constructed by localizing the true
scheme-theoretic pullback. -/
theorem originalAffineVerticalTensor_ker_of_fibreEquiv
    (R B T : Type*)
    [CommRing R] [CommRing B] [CommRing T]
    [Algebra R B]
    (I : Ideal R)
    (e : (B ⊗[R] (R ⧸ I)) ≃+* T)
    (g : B →+* T)
    (hFibre :
      g = e.toRingHom.comp
        (Algebra.TensorProduct.includeLeftRingHom
          (R := R) (A := B) (B := R ⧸ I))) :
    RingHom.ker g = I.map (algebraMap R B) := by
  rw [hFibre, RingHom.ker_comp_of_injective _ e.injective]
  exact originalAffineVerticalTensor_ker R B I

variable {K : Type} [Field K] [NumberField K]
variable {B : Type} [CommRing B] [Algebra (𝓞 K) B]
  [Module.Finite (𝓞 K) B]

omit [NumberField K] [Module.Finite (𝓞 K) B] in
/-- The TRUE finite-place base-change map of any finite arithmetic
O_K-algebra has as its kernel exactly the extended base prime ideal.
In particular there is no separately supplied `hKernel`. -/
theorem numberFieldVerticalTensor_ker
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    RingHom.ker
      (Algebra.TensorProduct.includeLeftRingHom
        (R := 𝓞 K) (A := B) (B := 𝓞 K ⧸ v.asIdeal)) =
      numberFieldVerticalExtendedIdeal (B := B) v :=
  originalAffineVerticalTensor_ker (𝓞 K) B v.asIdeal

/-- The ACTUAL finite-place tensor fibre B ⊗_O_K O_K/v
is an Artinian ring. Its proof reuses the DRR finite-algebra
Artinian quotient and Mathlib's ORIGINAL quotient/tensor
isomorphism, without proving dimension zero from scratch. -/
theorem numberFieldVerticalTensor_isArtinian
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    IsArtinianRing (B ⊗[𝓞 K] (𝓞 K ⧸ v.asIdeal)) := by
  letI : IsArtinianRing
      (B ⧸ numberFieldVerticalExtendedIdeal (B := B) v) :=
    numberFieldVerticalExtendedQuotient_isArtinian (B := B) v
  let e : (B ⧸ numberFieldVerticalExtendedIdeal (B := B) v) ≃ₐ[B]
      (B ⊗[𝓞 K] (𝓞 K ⧸ v.asIdeal)) :=
    Algebra.TensorProduct.quotIdealMapEquivTensorQuot B v.asIdeal
  exact e.surjective.isArtinianRing

end ArithCoh.Faltings.Calculus
