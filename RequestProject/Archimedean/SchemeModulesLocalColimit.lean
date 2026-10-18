import RequestProject.Archimedean.SchemeModulesLocalIsomorphism
import Mathlib.CategoryTheory.Adjunction.Limits

/-! Colimit diagrams of original scheme modules can be checked on an actual
covering family of open immersions. Restriction preserves the existing
colimit, and its comparison map is an isomorphism by the original stalks. -/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace ArithCoh.Archimedean
universe u v w w'

noncomputable def schemeModules_isColimit_of_openCover
    {X : Scheme.{u}} {ι : Type v}
    (Y : ι → Scheme.{u}) (f : ∀ j, Y j ⟶ X) [∀ j, IsOpenImmersion (f j)]
    (hcover : ∀ x : X, ∃ j, ∃ y : Y j, f j y = x)
    {K : Type w} [Category.{w'} K] (F : K ⥤ X.Modules) [HasColimit F]
    (c : Cocone F)
    (h : ∀ j, IsColimit ((Scheme.Modules.restrictFunctor (f j)).mapCocone c)) :
    IsColimit c := by
  let L := colimit.isColimit F
  haveI : IsIso (L.desc c) := by
    apply schemeModules_isIso_of_openCover Y f hcover
    intro j
    let R := Scheme.Modules.restrictFunctor (f j)
    let LR := isColimitOfPreserves R L
    have hmap : R.map (L.desc c) = LR.desc (R.mapCocone c) := by
      apply LR.hom_ext
      intro k
      change R.map ((colimit.cocone F).ι.app k) ≫ R.map (L.desc c) =
        R.map ((colimit.cocone F).ι.app k) ≫ LR.desc (R.mapCocone c)
      calc
        _ = R.map (c.ι.app k) := by rw [← R.map_comp, L.fac]
        _ = _ := (LR.fac (R.mapCocone c) k).symm
    rw [hmap]
    exact (LR.nonempty_isColimit_iff_isIso_desc).mp ⟨h j⟩
  exact L.ofPointIso

end ArithCoh.Archimedean
