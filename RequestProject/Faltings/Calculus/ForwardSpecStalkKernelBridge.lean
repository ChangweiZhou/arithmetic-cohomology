import RequestProject.Faltings.Calculus.ForwardVerticalAffineLocalizedKernel
import Mathlib.AlgebraicGeometry.AffineScheme

/-!
# Faltings forward §2: affine-localized kernel -> genuine Spec stalk kernel

The pre-existing ForwardVerticalAffineLocalizedKernel has established, for
a SURJECTIVE affine ring map f : B -> T and q in Spec(T),

  ker(B_(f^-1 q) -> T_q) = (ker f) B_(f^-1 q).

This module transports precisely that result to the ACTUAL structure-sheaf
stalks of the two affine schemes, without postulating a scheme-stalk kernel
identity as an input. Its only geometric ingredient is the pinned Mathlib
`Scheme.localRingHom_comp_stalkIso`.

A second theorem instantiates the result for the already-derived
surjective quotient-tensor map B -> B tensor_R R/I. Thus the full affine
vertical kernel is now expressed as an ideal INSIDE the genuine stalk of
Spec(B), rather than only in a Localization.AtPrime ring.

This is NOT yet the original W_v -> E.D theorem: the next step must prove
the first-projection compatibility of the existing canonical
W_v ~= Spec(B tensor_R kappa(v)) scheme iso, and transport the original
surface vertical ideal to the base-prime ideal in the E-stalk.

Source-level draft: no successful pinned Lean compilation, no kernel
audit, and no global Faltings theorem is claimed by this file.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace ArithCoh.Faltings.Calculus

/-- The kernel of the TRUE Spec-stalk map induced by a surjective affine
ring homomorphism is exactly the localization of its original kernel,
transported into the source scheme stalk by the canonical stalk iso.
This uses the ACTUAL structure-sheaf stalks, not abstract replacements. -/
theorem originalSurjectiveAffine_specStalkKernel
    {B T : Type*} [CommRing B] [CommRing T]
    (f : B →+* T) (hf : Function.Surjective f)
    (q : PrimeSpectrum T) :
    RingHom.ker
        (((Spec.map (CommRingCat.ofHom f)).stalkMap q).hom) =
      ((RingHom.ker f).map
        (algebraMap B (Localization.AtPrime (q.comap f).asIdeal))).comap
          ((Spec.stalkIso (CommRingCat.of B) (q.comap f)).hom.hom) := by
  let src : ((Spec (CommRingCat.of B)).presheaf.stalk (q.comap f)) →+*
      Localization.AtPrime (q.comap f).asIdeal :=
    (Spec.stalkIso (CommRingCat.of B) (q.comap f)).hom.hom
  let dst : Localization.AtPrime q.asIdeal →+*
      ((Spec (CommRingCat.of T)).presheaf.stalk q) :=
    (Spec.stalkIso (CommRingCat.of T) q).inv.hom
  have hDst : Function.Injective dst :=
    (Spec.stalkIso (CommRingCat.of T) q).symm.commRingCatIsoToRingEquiv.injective
  rw [← Scheme.localRingHom_comp_stalkIso (CommRingCat.ofHom f) q]
  change RingHom.ker
      (dst.comp
        ((Localization.localRingHom
          (q.comap f).asIdeal q.asIdeal f rfl).comp src)) =
      ((RingHom.ker f).map
        (algebraMap B (Localization.AtPrime (q.comap f).asIdeal))).comap src
  rw [RingHom.ker_comp_of_injective _ hDst]
  rw [← RingHom.comap_ker]
  exact congrArg
    (fun J : Ideal (Localization.AtPrime (q.comap f).asIdeal) => J.comap src)
    (originalSurjectiveAffine_localizedKernel f hf q)

/-- Actual Spec-stalk vertical kernel for a quotient base change
B -> B tensor_R (R/I), with NO surjectivity or kernel hypotheses
at the call site. Those prerequisites were derived by the preceding
forward algebra lemmas from the ORIGINAL quotient-tensor equivalence. -/
theorem originalAffineVerticalTensor_specStalkKernel
    (R B : Type*) [CommRing R] [CommRing B] [Algebra R B]
    (I : Ideal R)
    (q : PrimeSpectrum (B ⊗[R] (R ⧸ I))) :
    let f : B →+* B ⊗[R] (R ⧸ I) :=
      Algebra.TensorProduct.includeLeftRingHom
        (R := R) (A := B) (B := R ⧸ I)
    RingHom.ker
        (((Spec.map (CommRingCat.ofHom f)).stalkMap q).hom) =
      ((I.map (algebraMap R B)).map
        (algebraMap B (Localization.AtPrime (q.comap f).asIdeal))).comap
          ((Spec.stalkIso (CommRingCat.of B) (q.comap f)).hom.hom) := by
  let f : B →+* B ⊗[R] (R ⧸ I) :=
    Algebra.TensorProduct.includeLeftRingHom
      (R := R) (A := B) (B := R ⧸ I)
  dsimp only
  have h := originalSurjectiveAffine_specStalkKernel f
    (originalAffineVerticalTensor_surjective R B I) q
  simpa only [f, originalAffineVerticalTensor_ker R B I] using h

end ArithCoh.Faltings.Calculus
