import RequestProject.Archimedean.KaehlerAffineSectionClearing
import RequestProject.Vasiu.ModuleAffineClearingLocalization
import RequestProject.Vasiu.ModuleTildeFromLocalizedSections

/-! The original Kähler sheaf on any actual affine chart is canonically
recovered from its original sections. The counit is proved invertible from
literal localization, including all scalar and restriction transports. -/

noncomputable section
open CategoryTheory AlgebraicGeometry
namespace ArithCoh.Archimedean
universe u
variable {k : Type u} [CommRing k] {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of k)) {R : CommRingCat.{u}}
  (j : Spec R ⟶ X) [IsOpenImmersion j]

 theorem kaehlerRestricted_isIso_fromTildeΓ :
    IsIso (f.kaehler.restrict j).fromTildeΓ := by
  have h : Scheme.Modules.HasBasicOpenClearing (f.kaehler.restrict j) ⊤ :=
    Scheme.Modules.HasBasicOpenClearing.restrict j f.kaehler ⊤
      (kaehlerAffineSectionClearing f (j ''ᵁ ⊤)
        ((j.isAffineOpen_iff_of_isOpenImmersion).mpr (isAffineOpen_top (Spec R))))
  exact Scheme.Modules.isIso_fromTildeΓ_of_localized_restrictions _
    (Scheme.Modules.affine_basicOpenRestriction_isLocalizedModule _ h)

 def kaehlerRestrictedTildeIso :
    tilde ((modulesSpecToSheaf.obj (f.kaehler.restrict j)).presheaf.obj (.op ⊤)) ≅
      f.kaehler.restrict j := by
  letI := kaehlerRestricted_isIso_fromTildeΓ f j
  exact asIso (f.kaehler.restrict j).fromTildeΓ

end ArithCoh.Archimedean
