module

public import RequestProject.ClosedImmersion.AffineQuasicoherent

/-! Genuine affine closed-immersion pushforward and its actual section module.
The final theorem starts with an algebraic module and constructs the sheaf through Mathlib tilde;
it does not postulate quasicoherence or finite presentation of the direct image. -/

@[expose] public section
set_option synthInstance.maxHeartbeats 5000
noncomputable section
universe u
open CategoryTheory Limits AlgebraicGeometry Opposite

local instance (X : Scheme.{u}) :
    HasWeakSheafify (_root_.Opens.grothendieckTopology X) AddCommGrpCat.{u} :=
  HasSheafify.isRightAdjoint

namespace ArithCoh.ClosedImmersion
variable {R S : CommRingCat.{u}}

/-- The canonical direct image has exactly the restriction-of-scalars global section module. -/
def affinePushforwardSectionsIso (φ : R ⟶ S) (M : (Spec S).Modules) :
    (moduleSpecΓFunctor (R := R)).obj ((Scheme.Modules.pushforward (Spec.map φ)).obj M) ≅
      (ModuleCat.restrictScalars φ.hom).obj ((moduleSpecΓFunctor (R := S)).obj M) :=
  ((evaluation _ _).obj (op ⊤)).mapIso
    ((TopCat.Sheaf.forget _ _).mapIso ((pushforwardCompModulesSpecToSheafIso φ).app M))

open scoped ModuleCat.Algebra in
/-- Finite affine pushforward at the level of its actual global section module. -/
theorem finite_affinePushforwardSections (φ : R ⟶ S) (hφ : Function.Surjective φ)
    (M : (Spec S).Modules) [Module.Finite S ((moduleSpecΓFunctor (R := S)).obj M)] :
    Module.Finite R
      ((moduleSpecΓFunctor (R := R)).obj ((Scheme.Modules.pushforward (Spec.map φ)).obj M)) := by
  letI := φ.hom.toAlgebra
  haveI : Module.Finite R S := RingHom.Finite.of_surjective φ.hom hφ
  letI : Module S
      ((ModuleCat.restrictScalars φ.hom).obj ((moduleSpecΓFunctor (R := S)).obj M)) :=
    inferInstanceAs (Module S ((moduleSpecΓFunctor (R := S)).obj M))
  haveI : IsScalarTower R S
      ((ModuleCat.restrictScalars φ.hom).obj ((moduleSpecΓFunctor (R := S)).obj M)) :=
    IsScalarTower.of_compHom R S _
  haveI : Module.Finite S
      ((ModuleCat.restrictScalars φ.hom).obj ((moduleSpecΓFunctor (R := S)).obj M)) :=
    inferInstanceAs (Module.Finite S ((moduleSpecΓFunctor (R := S)).obj M))
  haveI : Module.Finite R
      ((ModuleCat.restrictScalars φ.hom).obj ((moduleSpecΓFunctor (R := S)).obj M)) :=
    Module.Finite.trans S _
  exact Module.Finite.equiv (affinePushforwardSectionsIso φ M).symm.toLinearEquiv

/-- An actual finite module on an affine closed subscheme gives finite direct-image sections. -/
theorem finite_affinePushforwardTildeSections (φ : R ⟶ S) (hφ : Function.Surjective φ)
    (M : ModuleCat.{u} S) [Module.Finite S M] :
    Module.Finite R
      ((moduleSpecΓFunctor (R := R)).obj ((Scheme.Modules.pushforward (Spec.map φ)).obj (tilde M))) := by
  haveI : Module.Finite S ((moduleSpecΓFunctor (R := S)).obj (tilde M)) :=
    Module.Finite.equiv (tilde.isoTop M).toLinearEquiv
  exact finite_affinePushforwardSections φ hφ (tilde M)

/-- The actual affine closed-immersion direct image of a finite tilde module is finitely
presented over a Noetherian target. This is the local algebraic CI6 ingredient. -/
theorem affinePushforwardTilde_isFinitePresentation [IsNoetherianRing R]
    (φ : R ⟶ S) (hφ : Function.Surjective φ) (M : ModuleCat.{u} S) [Module.Finite S M] :
    SheafOfModules.IsFinitePresentation.{u}
      ((Scheme.Modules.pushforward (Spec.map φ)).obj (tilde M)) := by
  let F := (Scheme.Modules.pushforward (Spec.map φ)).obj (tilde M)
  haveI : F.IsQuasicoherent := affine_pushforward_isQuasicoherent φ (tilde M)
  haveI : Module.Finite R ((moduleSpecΓFunctor (R := R)).obj F) :=
    finite_affinePushforwardTildeSections φ hφ M
  haveI : Module.FinitePresentation R ((moduleSpecΓFunctor (R := R)).obj F) :=
    Module.finitePresentation_of_finite R _
  haveI : IsIso F.fromTildeΓ := Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent F
  have hFP := tilde_isFinitePresentation (R := R) ((moduleSpecΓFunctor (R := R)).obj F)
  exact (SheafOfModules.isFinitePresentation (Spec R).ringCatSheaf).prop_of_iso
    (asIso F.fromTildeΓ) hFP

end ArithCoh.ClosedImmersion
