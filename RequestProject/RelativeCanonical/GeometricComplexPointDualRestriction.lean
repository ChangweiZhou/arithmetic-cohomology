import RequestProject.RelativeCanonical.GeometricComplexPointDualIndependence

/-! Restriction compatibility for the original point-dual comparison. The
local evaluation law descends to a common neighbourhood through the actual
adjunction units; no compatibility of independently chosen frames is assumed. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules
namespace ArithCoh.RelativeCanonical

/-- Evaluation of actual local linear maps commutes with restriction. -/
theorem originalLocalHomEval_restrict {X : Scheme.{0}} (F N : X.Modules)
    (U W : X.Opens) (hWU : W ≤ U) (f : Γ(localHom F N, U)) (s : Γ(F, U)) :
    localHomEval ((localHom F N).presheaf.map (homOfLE hWU).op f)
      (F.presheaf.map (homOfLE hWU).op s) =
      N.presheaf.map (homOfLE hWU).op (localHomEval f s) := by
  have h := LocalLinearHom.app_naturality (show LocalLinearHom F N U from f)
    (Over.homMk (homOfLE hWU) : Over.mk (homOfLE hWU) ⟶ Over.mk (𝟙 U)) s
  exact h

/-- Restricting the original frame does not change the pairing on the actual
point fibres of the sheaf and its dual. -/
theorem geometricComplexPointDualComparisonOfFrame_restrict {X : Scheme.{0}}
    (F : X.Modules) (p : Spec (CommRingCat.of ℂ) ⟶ X)
    (U W : X.Opens) (hWU : W ≤ U)
    (pU : Spec (CommRingCat.of ℂ) ⟶ U.toScheme) (hpU : pU ≫ U.ι = p)
    (pW : Spec (CommRingCat.of ℂ) ⟶ W.toScheme) (hpW : pW ≫ W.ι = p)
    (hp : Set.range p ⊆ (W : Set X))
    (ξ : Γ(F, U)) (hξ : IsFrameOn ξ U) :
    geometricComplexPointDualComparisonOfFrame F p U pU hpU ξ hξ =
      geometricComplexPointDualComparisonOfFrame F p W pW hpW
        (F.presheaf.map (homOfLE hWU).op ξ)
        ((hξ.map (homOfLE hWU)).mono hWU) := by
  apply LinearEquiv.toLinearMap_injective
  apply geometricComplexPointPairing_ext F p U pU hpU
    (fun x hx => hWU (hp hx)) ξ hξ
  change geometricComplexPointDualComparisonOfFrame F p U pU hpU ξ hξ _ _ =
    geometricComplexPointDualComparisonOfFrame F p W pW hpW _ _ _ _
  rw [geometricComplexPointDualComparisonOfFrame_generators]
  rw [← geometricComplexPointSection_restrict (dual F) p U W hWU hp (dualFrame ξ hξ),
    ← geometricComplexPointSection_restrict F p U W hWU hp ξ,
    geometricComplexPointDualComparisonOfFrame_sections]
  unfold dual
  rw [originalLocalHomEval_restrict F (SheafOfModules.unit X.ringCatSheaf)
      U W hWU (dualFrame ξ hξ) ξ, dualFrame_eval_frame]
  change 1 = (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).inv
    (p.appLE W ⊤ (fun x _ => hp ⟨x, rfl⟩)
      (X.presheaf.map (homOfLE hWU).op (1 : Γ(X, U))))
  rw [map_one, map_one, map_one]

end ArithCoh.RelativeCanonical
