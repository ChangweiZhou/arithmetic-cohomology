import RequestProject.Archimedean.ComplexFibreOriginalSymmetricAffineRingEqualizer
import RequestProject.Archimedean.ComplexFibreOriginalSymmetricPairQuotientChart
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.AffineScheme

/-!
# Invariant ACTUAL original affine-scheme maps yield fixed global-section coefficients

The previous iteration constructs the algebraic equalizer
S=A^τ↪A, including factorization of ALL invariant ring maps.
For the actual Faltings chart B_U=U×_ℂU, the next critical
step must not assume the ring map of an arbitrary target
scheme morphism agrees with its original structure sheaf.

This source constructs the actual map of original regular
sections for ANY f:B_U→Spec R, with R an arbitrary
commutative ring not assumed to be a ℂ-algebra:

  φ_f : R → Γ(B_U,O) ,
  φ_f = (ΓSpecIso R).inv ≫ f.appTop.

It proves the precise affine reconstruction
  f = B_U.isoSpec.hom ≫ Spec.map φ_f
using the PINNED Γ–Spec adjunction triangle equation,
rather than treating SpecΓ as literally the identity.

If f is invariant under the genuine original scheme swap
τ_U:B_U→B_U, contravariance of the ORIGINAL structure
sheaf proves τ_U^*φ_f(r)=φ_f(r) for every r∈R, including
all nilpotent sections. The actual scheme-level invariant
factorization will then follow from the iteration-64
ring equalizer and this reconstruction.

The local affine target R is arbitrary, so no unnecessary
ℂ-algebra assumption is imposed on Y=Spec R.
No Lean/Lake/CI/kernel check; U source only.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

/-- An ACTUAL morphism of affine schemes B→Spec R is reconstructed
from the precise global-section map supplied by the Γ–Spec
adjunction, using the pinned triangle identity. -/
theorem originalAffineScheme_specMap_appTop_reconstruct
    {B : Scheme} [IsAffine B] {R : CommRingCat}
    (f : B ⟶ Spec R) :
    B.isoSpec.hom ≫
      Spec.map ((Scheme.ΓSpecIso R).inv ≫ f.appTop) = f := by
  change B.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso R).inv ≫ f.appTop) = f
  calc
    B.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso R).inv ≫ f.appTop) =
      (B.toSpecΓ ≫ Spec.map f.appTop) ≫
        Spec.map (Scheme.ΓSpecIso R).inv := by
          rw [← Spec.map_comp, Category.assoc]
    _ = (f ≫ (Spec R).toSpecΓ) ≫
        Spec.map (Scheme.ΓSpecIso R).inv := by
          rw [Scheme.toSpecΓ_naturality]
    _ = f := by
          rw [← Category.assoc, toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (U : (complexFibre C σ).affineOpens)

/-- Ring homomorphism associated to the SAME ORIGINAL
geometric map f:B_U→Spec R. -/
noncomputable def complexFibreOriginalSymmetricAffineTargetRingMap
    {R : Type*} [CommRing R]
    (f : complexFibreOriginalSymmetricOrderedChart C σ U ⟶
      Spec (CommRingCat.of R)) :
    R →+* complexFibreOriginalSymmetricOrderedChartRing C σ U :=
  ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ f.appTop).hom

/-- Scheme equivariance of the ACTUAL original morphism
f under the true factor-exchange scheme involution τ_U
forces invariance of every regular-function coefficient
φ_f(r) IN Γ(B_U), not merely on geometric points. -/
theorem complexFibreOriginalSymmetricAffineTargetRingMap_fixed
    {R : Type*} [CommRing R]
    (f : complexFibreOriginalSymmetricOrderedChart C σ U ⟶
      Spec (CommRingCat.of R))
    (hf : complexFibreOriginalSymmetricOrderedChartSwap C σ U ≫ f = f)
    (r : R) :
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U
      (complexFibreOriginalSymmetricAffineTargetRingMap C σ U f r) =
    complexFibreOriginalSymmetricAffineTargetRingMap C σ U f r := by
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  let τ := complexFibreOriginalSymmetricOrderedChartSwap C σ U
  have h := congrArg
    (fun g : complexFibreOriginalSymmetricOrderedChart C σ U ⟶
      Spec (CommRingCat.of R) =>
      ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ g.appTop).hom r) hf
  change τ.appTop.hom
    (((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ f.appTop).hom r) =
    (((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ f.appTop).hom r)
  simpa only [Scheme.Hom.comp_appTop, Category.assoc,
    CommRingCat.comp_apply] using h

/-- The preceding fixed coefficient result is available for
EVERY original affine-target coefficient simultaneously. -/
theorem complexFibreOriginalSymmetricAffineTargetRingMap_fixed_all
    {R : Type*} [CommRing R]
    (f : complexFibreOriginalSymmetricOrderedChart C σ U ⟶
      Spec (CommRingCat.of R))
    (hf : complexFibreOriginalSymmetricOrderedChartSwap C σ U ≫ f = f) :
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    ∀ r : R, complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U
      (complexFibreOriginalSymmetricAffineTargetRingMap C σ U f r) =
      complexFibreOriginalSymmetricAffineTargetRingMap C σ U f r :=
  complexFibreOriginalSymmetricAffineTargetRingMap_fixed C σ U f hf

end ArithCoh.Archimedean
