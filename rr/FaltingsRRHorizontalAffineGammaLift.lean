import FaltingsRRHorizontalTensorPointSquare
import RequestProject.Archimedean.AffineModuleSectionComparison
import RequestProject.Archimedean.AffineQuasicoherentRestriction

/-! SOURCE ONLY / UNCOMPILED. Lift an arbitrary B-linear map on the original
horizontal affine scheme, using its own affine counit. No ambient extension,
new ideal representation, metric comparison, build, or test is used. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory Opposite
open ArithCoh.Archimedean ArithCoh.DRR.Divisor
namespace ArithCoh.Faltings.RiemannRochConstruction

/-- Restriction along a scheme isomorphism is an equivalence, with the actual
restriction functor rather than a replacement chosen on objects. -/
def actualRRRestrictIsoEquivalence {X Y : Scheme.{0}} (e : Y ≅ X) :
    X.Modules ≌ Y.Modules :=
  CategoryTheory.Equivalence.mk
    (Scheme.Modules.restrictFunctor e.hom)
    (Scheme.Modules.restrictFunctor e.inv)
    ((Scheme.Modules.restrictFunctorId (X := X)).symm ≪≫
      Scheme.Modules.restrictFunctorCongr e.inv_hom_id.symm ≪≫
      Scheme.Modules.restrictFunctorComp e.inv e.hom)
    ((Scheme.Modules.restrictFunctorComp e.hom e.inv).symm ≪≫
      Scheme.Modules.restrictFunctorCongr e.hom_inv_id ≪≫
      Scheme.Modules.restrictFunctorId)

/-- The very double restriction used by originalAffineSectionsLinearIso. -/
def actualRRAffineSpecEquivalence (X : Scheme.{0}) [IsAffine X] :
    X.Modules ≌ (Spec Γ(X, ⊤)).Modules :=
  (actualRRRestrictIsoEquivalence X.topIso).trans
    (actualRRRestrictIsoEquivalence (isAffineOpen_top X).isoSpec.symm)

/-- Naturality of the existing affine sections identification. Its two
underlying maps are presheaf restrictions, so this is presheaf naturality. -/
theorem actualRRAffineSections_natural {X : Scheme.{0}}
    (F G : X.Modules) (V : X.Opens) (hV : IsAffineOpen V) (a : F ⟶ G)
    (x : (moduleSpecΓFunctor (R := Γ(X, V))).obj
      ((F.restrict V.ι).restrict hV.isoSpec.inv)) :
    (originalAffineSectionsLinearIso G V hV).hom
      ((moduleSpecΓFunctor (R := Γ(X, V))).map
        ((Scheme.Modules.restrictFunctor hV.isoSpec.inv).map
          ((Scheme.Modules.restrictFunctor V.ι).map a)) x) =
    a.app V ((originalAffineSectionsLinearIso F V hV).hom x) := by
  change G.presheaf.map _ (G.presheaf.map _ (a.app _ x)) =
    a.app V (F.presheaf.map _ (F.presheaf.map _ x))
  have nat : ∀ {W W' : X.Opens} (e : Opposite.op W ⟶ Opposite.op W') (y : Γ(F, W)),
      G.presheaf.map e (a.app W y) = a.app W' (F.presheaf.map e y) := fun e y =>
    (ConcreteCategory.congr_hom (a.mapPresheaf.naturality e) y).symm
  erw [nat, nat]
  rfl

section Affine
variable {X : Scheme.{0}} [IsAffine X] (F G : X.Modules)
  [F.IsQuasicoherent]
local notation "A" => (actualRRAffineSpecEquivalence X).functor

private instance actualRRAffineSpec_sourceQuasicoherent : ((A).obj F).IsQuasicoherent := by
  letI := originalRestriction_isQuasicoherent F (⊤ : X.Opens).ι
  exact originalRestriction_isQuasicoherent (F.restrict (⊤ : X.Opens).ι)
    (isAffineOpen_top X).isoSpec.inv
private instance actualRRAffineSpec_sourceCounit : IsIso ((A).obj F).fromTildeΓ :=
  Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent _

/-- The arbitrary horizontal section map, transported to its original
Spec-Gamma model with the literal section comparison. -/
def actualRRAffineSectionMapOnSpec (j : Γ(F, ⊤) →ₗ[Γ(X, ⊤)] Γ(G, ⊤)) :
    (moduleSpecΓFunctor (R := Γ(X, ⊤))).obj ((A).obj F) →ₗ[Γ(X, ⊤)]
      (moduleSpecΓFunctor (R := Γ(X, ⊤))).obj ((A).obj G) :=
  (originalAffineSectionsLinearIso G ⊤ (isAffineOpen_top X)).inv.hom ∘ₗ
    j ∘ₗ (originalAffineSectionsLinearIso F ⊤ (isAffineOpen_top X)).hom.hom

/-- The desired sheaf morphism on X itself. Fullness is only restriction
along the actual affine isomorphism; the map being descended is the counit
lift of precisely j. -/
def actualRRAffineSectionMap (j : Γ(F, ⊤) →ₗ[Γ(X, ⊤)] Γ(G, ⊤)) : F ⟶ G :=
  (A).preimage (actualRRAffineGammaLift ((A).obj F) ((A).obj G)
    (actualRRAffineSectionMapOnSpec F G j))

/-- Exact section normalization, before any cohomology or scalar extension. -/
theorem actualRRAffineSectionMap_apply
    (j : Γ(F, ⊤) →ₗ[Γ(X, ⊤)] Γ(G, ⊤)) (x : Γ(F, ⊤)) :
    (actualRRAffineSectionMap F G j).app ⊤ x = j x := by
  let SF := originalAffineSectionsLinearIso F ⊤ (isAffineOpen_top X)
  let SG := originalAffineSectionsLinearIso G ⊤ (isAffineOpen_top X)
  have hn := actualRRAffineSections_natural F G ⊤ (isAffineOpen_top X)
    (actualRRAffineSectionMap F G j) (SF.inv x)
  change SG.hom ((moduleSpecΓFunctor (R := Γ(X, ⊤))).map
      ((A).map (actualRRAffineSectionMap F G j)) (SF.inv x)) =
    (actualRRAffineSectionMap F G j).app ⊤ (SF.hom (SF.inv x)) at hn
  rw [show (A).map (actualRRAffineSectionMap F G j) =
      actualRRAffineGammaLift ((A).obj F) ((A).obj G)
        (actualRRAffineSectionMapOnSpec F G j) from (A).map_preimage _] at hn
  erw [actualRRAffineGammaLift_apply] at hn
  have key : (actualRRAffineSectionMap F G j).app ⊤ (SF.hom (SF.inv x)) =
      SG.hom (SG.inv (j (SF.hom (SF.inv x)))) := by
    simpa only [actualRRAffineSectionMapOnSpec, LinearMap.comp_apply, SF, SG] using hn.symm
  rw [Iso.inv_hom_id_apply, Iso.inv_hom_id_apply] at key
  exact key
end Affine
end ArithCoh.Faltings.RiemannRochConstruction
