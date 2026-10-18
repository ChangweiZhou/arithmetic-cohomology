import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Topology.Sheaves.Stalks

/-! Original sheaf-module maps are isomorphisms when their restrictions
along a covering family of open immersions are isomorphisms. -/

noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
namespace ArithCoh.Archimedean
universe u v
variable {X : Scheme.{u}} {M N : X.Modules}

theorem schemeModules_isIso_of_stalks (φ : M ⟶ N)
    (h : ∀ x : X, IsIso
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map φ.mapPresheaf)) : IsIso φ := by
  let F : TopCat.Sheaf AddCommGrpCat X := ⟨M.presheaf, M.isSheaf⟩
  let G : TopCat.Sheaf AddCommGrpCat X := ⟨N.presheaf, N.isSheaf⟩
  let f : F ⟶ G := ⟨φ.mapPresheaf⟩
  letI (x : X) : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map f.val) := h x
  haveI : IsIso f := TopCat.Presheaf.isIso_of_stalkFunctor_map_iso f
  apply Scheme.Modules.Hom.isIso_iff_isIso_app.mpr
  intro U
  change IsIso (((TopCat.Sheaf.forget AddCommGrpCat X).map f).app (op U))
  infer_instance

theorem schemeModules_isIso_of_openCover {ι : Type v}
    (Y : ι → Scheme.{u}) (f : ∀ j, Y j ⟶ X) [∀ j, IsOpenImmersion (f j)]
    (hcover : ∀ x : X, ∃ j, ∃ y : Y j, f j y = x) (φ : M ⟶ N)
    (h : ∀ j, IsIso ((Scheme.Modules.restrictFunctor (f j)).map φ)) : IsIso φ := by
  apply schemeModules_isIso_of_stalks φ
  intro x
  obtain ⟨j, y, rfl⟩ := hcover x
  letI : IsIso ((Scheme.Modules.restrictFunctor (f j)).map φ) := h j
  apply (NatIso.isIso_map_iff (Scheme.Modules.restrictStalkNatIso (f j) y) φ).mp
  change IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat y).map
    ((Scheme.Modules.toPresheaf (Y j)).map
      ((Scheme.Modules.restrictFunctor (f j)).map φ)))
  infer_instance

end ArithCoh.Archimedean
