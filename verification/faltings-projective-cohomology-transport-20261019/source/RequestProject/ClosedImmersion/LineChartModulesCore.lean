module

public import RequestProject.ClosedImmersion.AffineLineBundleCore
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-! Actual affine chart modules for the direct image of an invertible sheaf.
The module is formed from the canonical Spec chart of the affine inverse image,
then restricted along the actual map on structure-sheaf sections. -/

@[expose] public section
set_option synthInstance.maxHeartbeats 5000
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

namespace ArithCoh.ClosedImmersion
open ArithCoh.Curves
variable {X Y : Scheme.{u}} (i : X ⟶ Y) [IsClosedImmersion i]
  (L : X.Modules) (U : Y.Opens) (hU : IsAffineOpen U)

/-- The actual sheaf on the canonical affine Spec chart of the inverse image. -/
def affineSourceSheaf : (Spec Γ(X, i ⁻¹ᵁ U)).Modules :=
  (L.restrict (i ⁻¹ᵁ U).ι).restrict (hU.preimage i).isoSpec.inv

/-- Actual affine source sections, with their canonical source-coordinate-ring action. -/
def affineSourceModule : ModuleCat.{u} Γ(X, i ⁻¹ᵁ U) :=
  (moduleSpecΓFunctor (R := Γ(X, i ⁻¹ᵁ U))).obj (affineSourceSheaf i L U hU)

/-- The actual target-coordinate module obtained by restriction of scalars. -/
def affineChartModule : ModuleCat.{u} Γ(Y, U) :=
  (ModuleCat.restrictScalars (i.app U).hom).obj (affineSourceModule i L U hU)

/-- The canonical affine representative has precisely the actual sections on the inverse image.
This comparison is built from the actual restriction functors and their section isomorphisms. -/
def affineSourceModuleSectionsIso :
    AddCommGrpCat.of (affineSourceModule i L U hU) ≅ Γ(L, i ⁻¹ᵁ U) := by
  let V := i ⁻¹ᵁ U
  let e := (hU.preimage i).isoSpec
  change Γ((L.restrict V.ι).restrict e.inv, ⊤) ≅ Γ(L, V)
  exact (L.restrict V.ι).restrictAppIso e.inv ⊤ ≪≫
    (L.restrict V.ι).presheaf.mapIso (eqToIso (show (⊤ : V.toScheme.Opens) =
      e.inv ''ᵁ ⊤ from by simp)).op ≪≫
    L.restrictAppIso V.ι ⊤ ≪≫ L.presheaf.mapIso (eqToIso V.ι_image_top.symm).op

variable [X.IsSeparated] {𝔘 : FiniteAffineCover X}

/-- The original finite local frames restrict and transport to the canonical source chart. -/
def affineSourceAtlas (A : LineBundleAtlas L 𝔘) :
    LineBundleAtlas (affineSourceSheaf i L U hU)
      ((𝔘.onAffineOpen (i ⁻¹ᵁ U) (hU.preimage i)).comapIso (hU.preimage i).isoSpec.inv) :=
  FiniteAffineCover.atlasComapIso
    (FiniteAffineCover.atlasOnAffineOpen A (i ⁻¹ᵁ U) (hU.preimage i))
    (hU.preimage i).isoSpec.inv

/-- CI7's source finiteness comes from actual local frames and affine localization descent. -/
theorem affineSourceModule_finite (A : LineBundleAtlas L 𝔘) :
    Module.Finite Γ(X, i ⁻¹ᵁ U) (affineSourceModule i L U hU) :=
  finite_sections_of_lineBundleAtlas (affineSourceAtlas i L U hU A)

/-- CI7: the actual affine target-coordinate module is finite for a closed immersion. -/
theorem affineChartModule_finite (A : LineBundleAtlas L 𝔘) :
    Module.Finite Γ(Y, U) (affineChartModule i L U hU) := by
  change Module.Finite Γ(Y, U)
    ((ModuleCat.restrictScalars (i.app U).hom).obj (affineSourceModule i L U hU))
  letI := (i.app U).hom.toAlgebra
  haveI : Module.Finite Γ(Y, U) Γ(X, i ⁻¹ᵁ U) :=
    RingHom.Finite.of_surjective (i.app U).hom (i.app_surjective U hU)
  letI : Module Γ(X, i ⁻¹ᵁ U)
      ((ModuleCat.restrictScalars (i.app U).hom).obj (affineSourceModule i L U hU)) :=
    inferInstanceAs (Module Γ(X, i ⁻¹ᵁ U) (affineSourceModule i L U hU))
  letI : MulAction Γ(X, i ⁻¹ᵁ U) (affineSourceModule i L U hU) :=
    (affineSourceModule i L U hU).isModule.toMulAction
  haveI : IsScalarTower Γ(Y, U) Γ(X, i ⁻¹ᵁ U)
      ((ModuleCat.restrictScalars (i.app U).hom).obj (affineSourceModule i L U hU)) :=
    IsScalarTower.of_compHom Γ(Y, U) Γ(X, i ⁻¹ᵁ U) (affineSourceModule i L U hU)
  haveI : Module.Finite Γ(X, i ⁻¹ᵁ U)
      ((ModuleCat.restrictScalars (i.app U).hom).obj (affineSourceModule i L U hU)) :=
    affineSourceModule_finite i L U hU A
  exact Module.Finite.trans Γ(X, i ⁻¹ᵁ U) _

/-- Over a Noetherian coordinate ring, the actual chart module is finitely presented. -/
theorem affineChartModule_finitePresentation [IsNoetherianRing Γ(Y, U)]
    (A : LineBundleAtlas L 𝔘) :
    Module.FinitePresentation Γ(Y, U) (affineChartModule i L U hU) := by
  haveI := affineChartModule_finite i L U hU A
  exact Module.finitePresentation_of_finite Γ(Y, U) _

end ArithCoh.ClosedImmersion
