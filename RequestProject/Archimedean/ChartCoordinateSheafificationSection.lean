import RequestProject.Archimedean.ChartCoordinateSheafification

/-! The actual sheafification comparison sends each original presheaf section
exactly to its produced compatible tuple of chart coordinates. -/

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

 theorem chartCoordinateSheafificationIso_unit_apply (W : X.Opens) (x : P.obj (op W)) :
    (chartCoordinateSheafificationIso U g P e he hg hU).hom.val.app (op W)
      (((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.val)).unit.app P).app
        (op W) x) = chartCoordinateComparison U g P e he hg W x := by
  let adj := PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.val)
  let f := chartCoordinateComparisonHom U g P e he hg
  have h := (adj.homEquiv P (chartModule U g)).apply_symm_apply f
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_unit] at h
  exact congrArg (fun φ => φ.app (op W) x) h

end ArithCoh.Geom
