import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalTensorQuotient
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Affine product-ideal quotient RESTRICTION in the actual universal double divisor

Previously the canonical quotient I/(IJ) ≅ I⊗R R/J was constructed on
each true original affine open of T=X_C×B.  To sheafify it, the essential
missing condition is naturality under genuine ring restrictions
ρ: Γ(T,V) → Γ(T,U) for U⊆V.

This file proves a GENERIC SEMILINEAR quotient restriction from an
honest commutative ring homomorphism ρ:R→S and its actual extended ideals
I.map ρ and J.map ρ. The map takes

  [x in I/(I J)] ↦ [ρ(x) in (I S)/(I S·J S)].

Its kernel-well-definedness is DERIVED from Ideal.map_mul;
no isomorphism, extension-of-scalars flatness, or goal statement
is supplied as an assumption.

Then specialize to the ACTUAL global original tautological section
ideals I1,I2 and their product ID on EVERY affine restriction U⊆V.
Their ideal restrictions are exactly extensions via the actual
presheaf ring map, by pinned Scheme.IdealSheafData.map_ideal.

Both insertion orders receive true semilinear intermediate quotient
restriction maps.  This supplies the missing *module-quotient*
presheaf naturality to combine with the earlier canonical tensor
formula and sheafify the comparison with s2_*s2^*I1.

This module does not yet construct a categorical isomorphism of
sheaf modules or finite locally free rank two of d_*O_D;
those global steps are independent and explicit.
Source only: no compilation/workflow/new branch.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.DRR.InsertionMaps

namespace ArithCoh.Archimedean

/-- The actual ring map on the underlying elements of an ideal
induces a semilinear map to its EXTENDED ideal. -/
def mapIdealAlongRingHom
    {R S : Type*} [CommRing R] [CommRing S]
    (ρ : R →+* S) (I : Ideal R) :
    I →ₛₗ[ρ] (I.map ρ) where
  toFun x := ⟨ρ (x : R), Ideal.mem_map_of_mem ρ x.property⟩
  map_add' x y := by
    apply Subtype.ext
    exact map_add ρ (x : R) (y : R)
  map_smul' a x := by
    apply Subtype.ext
    exact map_mul ρ a (x : R)

/-- A genuine ring homomorphism carries the PRODUCT submodule
of one actual ideal to the product of the mapped ideals,
using Ideal.map_mul rather than an assumed quotient relation. -/
theorem mapIdealAlongRingHom_mem_product
    {R S : Type*} [CommRing R] [CommRing S]
    (ρ : R →+* S) (I J : Ideal R)
    (x : I)
    (hx : x ∈ SubmoduleFiltration.inside (I * J) I) :
    mapIdealAlongRingHom ρ I x ∈
      SubmoduleFiltration.inside ((I.map ρ) * (J.map ρ)) (I.map ρ) := by
  change ρ (x : R) ∈ (I.map ρ) * (J.map ρ)
  rw [← Ideal.map_mul ρ I J]
  exact Ideal.mem_map_of_mem ρ hx

/-- The true intermediate quotient I/(I J) restricts SEMILINEARLY
along any ring map. The construction works without regularity
or distinct points, hence includes the doubled diagonal. -/
noncomputable def idealProductQuotientMapAlongRingHom
    {R S : Type*} [CommRing R] [CommRing S]
    (ρ : R →+* S) (I J : Ideal R) :
    (I ⧸ SubmoduleFiltration.inside (I * J) I) →ₛₗ[ρ]
      ((I.map ρ) ⧸
        SubmoduleFiltration.inside ((I.map ρ) * (J.map ρ)) (I.map ρ)) :=
  (SubmoduleFiltration.inside (I * J) I).mapQ
    (SubmoduleFiltration.inside ((I.map ρ) * (J.map ρ)) (I.map ρ))
    (mapIdealAlongRingHom ρ I)
    (by
      intro x hx
      exact mapIdealAlongRingHom_mem_product ρ I J x hx)

/-- On an original ideal representative, the restriction map
is literally x ↦ ρ(x), modulo the corresponding product ideal.
This fixes the geometry of quotient transition maps. -/
theorem idealProductQuotientMapAlongRingHom_mk
    {R S : Type*} [CommRing R] [CommRing S]
    (ρ : R →+* S) (I J : Ideal R) (x : I) :
    idealProductQuotientMapAlongRingHom ρ I J
      ((SubmoduleFiltration.inside (I * J) I).mkQ x) =
      (SubmoduleFiltration.inside
        ((I.map ρ) * (J.map ρ)) (I.map ρ)).mkQ
          (mapIdealAlongRingHom ρ I x) :=
  rfl

variable {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- Genuine relative original FIRST intermediate quotient,
with its actual semilinear restriction between the real
affine section rings Γ(T,V) and Γ(T,U), U⊆V. -/
noncomputable def complexFibreOriginalOrderedAffineFirstProductQuotientRestriction
    {U V : (complexFibreOriginalOrderedDoubleTotal C σ).affineOpens}
    (h : U ≤ V) :
    let ρ : Γ(complexFibreOriginalOrderedDoubleTotal C σ, V) →+*
        Γ(complexFibreOriginalOrderedDoubleTotal C σ, U) :=
      (complexFibreOriginalOrderedDoubleTotal C σ).presheaf.map
        (homOfLE h).op |>.hom
    (complexFibreOriginalOrderedAffineFirstIdeal C σ V ⧸
      SubmoduleFiltration.inside
        (complexFibreOriginalOrderedAffineDoubleIdeal C σ V)
        (complexFibreOriginalOrderedAffineFirstIdeal C σ V)) →ₛₗ[ρ]
    (complexFibreOriginalOrderedAffineFirstIdeal C σ U ⧸
      SubmoduleFiltration.inside
        (complexFibreOriginalOrderedAffineDoubleIdeal C σ U)
        (complexFibreOriginalOrderedAffineFirstIdeal C σ U)) := by
  dsimp only
  let ρ : Γ(complexFibreOriginalOrderedDoubleTotal C σ, V) →+*
      Γ(complexFibreOriginalOrderedDoubleTotal C σ, U) :=
    ((complexFibreOriginalOrderedDoubleTotal C σ).presheaf.map
      (homOfLE h).op).hom
  have hI :
      (complexFibreOriginalOrderedAffineFirstIdeal C σ V).map ρ =
        complexFibreOriginalOrderedAffineFirstIdeal C σ U :=
    (complexFibreOriginalOrderedDoubleSectionFirst C σ).ker.map_ideal h
  have hJ :
      (complexFibreOriginalOrderedAffineSecondIdeal C σ V).map ρ =
        complexFibreOriginalOrderedAffineSecondIdeal C σ U :=
    (complexFibreOriginalOrderedDoubleSectionSecond C σ).ker.map_ideal h
  rw [complexFibreOriginalOrderedAffineDouble_eq_mul C σ V,
    complexFibreOriginalOrderedAffineDouble_eq_mul C σ U, ← hI, ← hJ]
  exact idealProductQuotientMapAlongRingHom ρ
    (complexFibreOriginalOrderedAffineFirstIdeal C σ V)
    (complexFibreOriginalOrderedAffineSecondIdeal C σ V)

/-- The genuine original SECOND intermediate quotient also
has the expected semilinear restriction, preserving its
geometric product-ideal filtration under every affine refinement. -/
noncomputable def complexFibreOriginalOrderedAffineSecondProductQuotientRestriction
    {U V : (complexFibreOriginalOrderedDoubleTotal C σ).affineOpens}
    (h : U ≤ V) :
    let ρ : Γ(complexFibreOriginalOrderedDoubleTotal C σ, V) →+*
        Γ(complexFibreOriginalOrderedDoubleTotal C σ, U) :=
      (complexFibreOriginalOrderedDoubleTotal C σ).presheaf.map
        (homOfLE h).op |>.hom
    (complexFibreOriginalOrderedAffineSecondIdeal C σ V ⧸
      SubmoduleFiltration.inside
        (complexFibreOriginalOrderedAffineDoubleIdeal C σ V)
        (complexFibreOriginalOrderedAffineSecondIdeal C σ V)) →ₛₗ[ρ]
    (complexFibreOriginalOrderedAffineSecondIdeal C σ U ⧸
      SubmoduleFiltration.inside
        (complexFibreOriginalOrderedAffineDoubleIdeal C σ U)
        (complexFibreOriginalOrderedAffineSecondIdeal C σ U)) := by
  dsimp only
  let ρ : Γ(complexFibreOriginalOrderedDoubleTotal C σ, V) →+*
      Γ(complexFibreOriginalOrderedDoubleTotal C σ, U) :=
    ((complexFibreOriginalOrderedDoubleTotal C σ).presheaf.map
      (homOfLE h).op).hom
  have hI :
      (complexFibreOriginalOrderedAffineFirstIdeal C σ V).map ρ =
        complexFibreOriginalOrderedAffineFirstIdeal C σ U :=
    (complexFibreOriginalOrderedDoubleSectionFirst C σ).ker.map_ideal h
  have hJ :
      (complexFibreOriginalOrderedAffineSecondIdeal C σ V).map ρ =
        complexFibreOriginalOrderedAffineSecondIdeal C σ U :=
    (complexFibreOriginalOrderedDoubleSectionSecond C σ).ker.map_ideal h
  rw [complexFibreOriginalOrderedAffineDouble_eq_mul C σ V,
    complexFibreOriginalOrderedAffineDouble_eq_mul C σ U, ← hI, ← hJ,
    mul_comm (complexFibreOriginalOrderedAffineFirstIdeal C σ V),
    mul_comm ((complexFibreOriginalOrderedAffineFirstIdeal C σ V).map ρ)]
  exact idealProductQuotientMapAlongRingHom ρ
    (complexFibreOriginalOrderedAffineSecondIdeal C σ V)
    (complexFibreOriginalOrderedAffineFirstIdeal C σ V)

end ArithCoh.Archimedean
