module

/- Private source-only exact degree-application cut. Not compiled. -/
public import RequestProject.ProjectiveTwists.FiniteChartGluing


/-! The exact inverse-image cocycle along the given scheme morphism.
All transition scalars use its actual structure-sheaf map. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace ArithCoh.Geom
universe u
variable {X Y : Scheme.{u}} (f : X ⟶ Y)

lemma resO_appLE {U : Y.Opens} {V W : X.Opens}
    (hV : V ≤ f ⁻¹ᵁ U) (hW : W ≤ V) (s : Γ(Y, U)) :
    resO hW (f.appLE U V hV s) = f.appLE U W (hW.trans hV) s := by
  change (f.appLE U V hV ≫ X.presheaf.map (homOfLE hW).op) s = _
  rw [Scheme.Hom.appLE_map]

lemma appLE_resO {U V : Y.Opens} {W : X.Opens}
    (h : V ≤ U) (hW : W ≤ f ⁻¹ᵁ V) (s : Γ(Y, U)) :
    f.appLE V W hW (resO h s) =
      f.appLE U W (hW.trans ((Opens.map f.base).map (homOfLE h)).le) s := by
  change (Y.presheaf.map (homOfLE h).op ≫ f.appLE V W hW) s = _
  rw [Scheme.Hom.map_appLE]

/-- Pull back the actual scalar transitions, retaining the same morphism. -/
def ChartCocycle.comap {ι : Type u} {U : ι → Y.Opens}
    (g : ChartCocycle U) : ChartCocycle (fun i => f ⁻¹ᵁ U i) where
  transition i j := f.appLE (U i ⊓ U j) ((f ⁻¹ᵁ U i) ⊓ (f ⁻¹ᵁ U j))
    le_rfl (g.transition i j)
  identity i W h := by
    have hh := congrArg (fun s : Γ(Y, U i) => f.appLE (U i) W h s)
      (g.identity i (U i) le_rfl)
    dsimp only at hh
    rw [appLE_resO, map_one] at hh
    rw [resO_appLE]
    exact hh
  composition i j k W hi hj hk := by
    let T : Y.Opens := U i ⊓ (U j ⊓ U k)
    have hW : W ≤ f ⁻¹ᵁ T := le_inf hi (le_inf hj hk)
    have hh := congrArg (fun s : Γ(Y, T) => f.appLE T W hW s)
      (g.composition i j k T inf_le_left
        (inf_le_right.trans inf_le_left) (inf_le_right.trans inf_le_right))
    simp only [map_mul, appLE_resO] at hh
    simp only [resO_appLE]
    exact hh

end ArithCoh.Geom
