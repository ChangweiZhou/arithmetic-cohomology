module

public import RequestProject.Archimedean.ChartCoordinateComparison
public import RequestProject.Archimedean.PresheafChartLocalBijection
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification

@[expose] public section

/-! Genuine local coordinates identify the actual associated module sheaf
with the original compatible-tuple sheaf, by local bijectivity. -/

noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace ArithCoh.Geom

universe u
variable {X : Scheme.{u}} {ι : Type u} (U : ι → X.Opens)
  (g : ChartCocycle U) (P : X.PresheafOfModules)
  (e : ∀ i (W : X.Opens), W ≤ U i → P.obj (op W) ≃ₗ[Γ(X, W)] Γ(X, W))
  (he : ∀ i {W V : X.Opens} (hi : W ≤ U i) (hVW : V ≤ W) (x : P.obj (op W)),
    e i V (hVW.trans hi) (modulePresheafRes P hVW x) = resO hVW (e i W hi x))
  (hg : ∀ i j (W : X.Opens) (hi : W ≤ U i) (hj : W ≤ U j) (x : P.obj (op W)),
    e i W hi x = resO (le_inf hi hj) (g.transition i j) * e j W hj x)
  (hU : ∀ x : X, ∃ i, x ∈ U i)

include hU

 theorem chartCoordinateComparison_sheafification_isIso :
    IsIso ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.val)).map
      (chartCoordinateComparisonHom U g P e he hg)) := by
  letI : IsIso ((SheafOfModules.toSheaf X.ringCatSheaf).map
      ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.val)).map
        (chartCoordinateComparisonHom U g P e he hg))) := by
    change IsIso ((presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat).map
      ((PresheafOfModules.toPresheaf X.ringCatSheaf.val).map
        (chartCoordinateComparisonHom U g P e he hg)))
    apply ArithCoh.Archimedean.presheafChart_sheafification_isIso X U hU
    intro i W hi
    exact chartCoordinateComparison_bijective U g P e he hg i hi
  exact isIso_of_reflects_iso _ (SheafOfModules.toSheaf X.ringCatSheaf)

 def chartCoordinateSheafificationIso :
    (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.val)).obj P ≅ chartModule U g := by
  letI := chartCoordinateComparison_sheafification_isIso U g P e he hg hU
  exact asIso ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.val)).map
      (chartCoordinateComparisonHom U g P e he hg)) ≪≫
    asIso ((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.val)).counit.app
      (chartModule U g))

end ArithCoh.Geom
