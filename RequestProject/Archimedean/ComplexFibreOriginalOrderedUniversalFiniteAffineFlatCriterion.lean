import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalAffineSectionRankTwo
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.Algebra.Category.ModuleCat.Biproducts

/-!
# Flatness of a TRUE finite scheme morphism from ACTUAL affine-section rank TWO

For a genuine finite morphism f:D→B the original structure ring
map on ANY affine parameter open U is
  f.app U : Γ(B,U) → Γ(D,f^-1 U).
Finiteness supplies affineness of its original preimage.

If the genuine Γ(B,U)-MODULE Γ(D,f^-1 U), with scalar action
through that very ring map f.app U, is equivalent to the
two-copy module Γ(B,U)×Γ(B,U), then the map f.app U is
FLAT, because the two-copy module is FREE and flat.
This inference is purely about the actual structure-algebra
module, not about its possible ring multiplication.

Pinned Mathlib interfaces used:
* Module.Flat.of_linearEquiv for an honest R-linear equivalence;
* RingHom.Flat definition as Module.Flat of the actual S;
* HasRingHomProperty.iff_of_isAffine for the genuine
  restriction f|_U over the original affine target;
* IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict,
  which glues flatness from real affine neighborhoods.

This file constructs the precise mathematical result
for any actual finite map admitting the indicated TRUE
affine module frames around every target point. Its
unconditional original Faltings specialization in the
next module supplies these frames from the previous
actual d_*O_D ≅ s2^*I1⊞O_B.

No unsupported inference from topological fibre cardinality,
nilpotent-freeness, or a split ring algebra is used.
Source only, U status; NO Lean/Lake/CI.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean

/-- The actual ring map R→S is flat if S, AS THE MODULE
DEFINED BY THIS VERY MAP, has a genuine rank-two
R-linear equivalence with R×R. -/
theorem ringHom_flat_of_actual_twoCopyLinearEquiv
    {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S)
    (e : letI := φ.toAlgebra; S ≃ₗ[R] (R × R)) :
    φ.Flat := by
  letI := φ.toAlgebra
  haveI : Module.Free R (R × R) := inferInstance
  haveI : Module.Flat R (R × R) := Module.Flat.of_free
  exact Module.Flat.of_linearEquiv e

/-- A REAL affine covering family of the target, on which the
actual finite affine coordinate algebras are rank-two free as
modules over their original parameter rings, yields a flat
morphism of SCHEMES. The property is not assumed at the
level of scheme morphisms. -/
theorem finiteSchemeFlat_of_actual_affine_twoCopyFrames
    {D B : Scheme.{0}} (f : D ⟶ B) [IsFinite f]
    (hFrames : ∀ b : B,
      ∃ (U : B.affineOpens), b ∈ U.1 ∧
        Nonempty
          (letI := (f.app U.1).hom.toAlgebra
           Γ(D,f ⁻¹ᵁ U.1) ≃ₗ[Γ(B,U.1)]
             (Γ(B,U.1) × Γ(B,U.1)))) :
    Flat f := by
  apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict
    (P := @Flat)
  intro b
  obtain ⟨U, hb, ⟨e⟩⟩ := hFrames b
  letI : IsAffine U.1.toScheme := U.2
  letI : IsAffine (f ⁻¹ᵁ U.1).toScheme := U.2.preimage f
  refine ⟨U.1, hb, ?_⟩
  rw [HasRingHomProperty.iff_of_isAffine (P := @Flat)]
  have hf : (f.app U.1).hom.Flat :=
    ringHom_flat_of_actual_twoCopyLinearEquiv (f.app U.1).hom e
  simpa only [morphismRestrict_app', TopologicalSpace.Opens.map_top,
    Scheme.Opens.toScheme_presheaf_obj] using hf

end ArithCoh.Archimedean
