module

public import RequestProject.Archimedean.ChartCoordinateSheafification

@[expose] public section

/-! The existing chart-coordinate sheafification isomorphism preserves the
actual presheaf coordinates after the sheafification unit. Its inverse takes
the existing tuple-sheaf chart generator to the sheafified coordinate generator.
No normalization or compatibility is supplied as an additional hypothesis. -/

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

/-- The actual constructed isomorphism corresponds under the sheafification
adjunction to the original coordinate-comparison morphism. -/
theorem chartCoordinateSheafificationIso_homEquiv :
    (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.val)).homEquiv
      P (chartModule U g) (chartCoordinateSheafificationIso U g P e he hg hU).hom =
        chartCoordinateComparisonHom U g P e he hg := by
  change
    (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.val)).homEquiv
      P (chartModule U g)
      (((PresheafOfModules.sheafificationAdjunction
        (𝟙 X.ringCatSheaf.val)).homEquiv P (chartModule U g)).symm
          (chartCoordinateComparisonHom U g P e he hg)) = _
  exact Equiv.apply_symm_apply _ _

/-- Evaluate the adjunction identity on an actual presheaf section. -/
theorem chartCoordinateSheafificationIso_hom_unit (W : X.Opens)
    (x : P.obj (op W)) :
    (chartCoordinateSheafificationIso U g P e he hg hU).hom.val.app (op W)
      (((PresheafOfModules.sheafificationAdjunction
        (𝟙 X.ringCatSheaf.val)).unit.app P).app (op W) x) =
      chartCoordinateComparison U g P e he hg W x := by
  have h := chartCoordinateSheafificationIso_homEquiv U g P e he hg hU
  exact congrArg (fun f : P ⟶ (chartModule U g).val => f.app (op W) x) h

/-- On every actual subopen of a chart, the sheafification isomorphism followed
by the existing chart coordinate agrees with the original presheaf coordinate. -/
theorem chartCoordinateSheafificationIso_chart_unit (i : ι)
    {W : X.Opens} (hi : W ≤ U i) (x : P.obj (op W)) :
    chartSections g i hi
      ((chartCoordinateSheafificationIso U g P e he hg hU).hom.val.app (op W)
        (((PresheafOfModules.sheafificationAdjunction
          (𝟙 X.ringCatSheaf.val)).unit.app P).app (op W) x)) = e i W hi x := by
  rw [chartCoordinateSheafificationIso_hom_unit]
  exact chartCoordinateComparison_chart U g P e he hg i hi x

/-- The inverse of the actual sheafification isomorphism sends an existing
chart-coordinate section to the sheafification of its original coordinate lift. -/
theorem chartCoordinateSheafificationIso_inv_chart (i : ι)
    {W : X.Opens} (hi : W ≤ U i) (r : Γ(X, W)) :
    (chartCoordinateSheafificationIso U g P e he hg hU).inv.val.app (op W)
      ((chartSections g i hi).symm r) =
      ((PresheafOfModules.sheafificationAdjunction
        (𝟙 X.ringCatSheaf.val)).unit.app P).app (op W) ((e i W hi).symm r) := by
  let E := ((SheafOfModules.evaluation X.ringCatSheaf (op W)).mapIso
    (chartCoordinateSheafificationIso U g P e he hg hU)).toLinearEquiv
  apply E.injective
  change E (E.symm ((chartSections g i hi).symm r)) =
    E (((PresheafOfModules.sheafificationAdjunction
      (𝟙 X.ringCatSheaf.val)).unit.app P).app (op W) ((e i W hi).symm r))
  rw [LinearEquiv.apply_symm_apply]
  apply (chartSections g i hi).injective
  rw [LinearEquiv.apply_symm_apply]
  change r = chartSections g i hi
    ((chartCoordinateSheafificationIso U g P e he hg hU).hom.val.app (op W)
      (((PresheafOfModules.sheafificationAdjunction
        (𝟙 X.ringCatSheaf.val)).unit.app P).app (op W) ((e i W hi).symm r)))
  rw [chartCoordinateSheafificationIso_chart_unit, LinearEquiv.apply_symm_apply]

end ArithCoh.Geom
