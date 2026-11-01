module

public import RequestProject.ProjectiveTwists.FiniteChartGluing

@[expose] public section

/-! A presheaf with actual local linear coordinates and a proved transition
law maps naturally to the genuine compatible-tuple module sheaf. -/

noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace ArithCoh.Geom

universe u
variable {X : Scheme.{u}} {ι : Type u} (U : ι → X.Opens)
  (g : ChartCocycle U) (P : X.PresheafOfModules)

 def modulePresheafRes {V W : X.Opens} (h : V ≤ W) :
    P.obj (op W) → P.obj (op V) := P.map (homOfLE h).op

 theorem modulePresheafRes_comp {V W Z : X.Opens} (hVW : V ≤ W) (hZV : Z ≤ V)
    (x : P.obj (op W)) :
    modulePresheafRes P hZV (modulePresheafRes P hVW x) =
      modulePresheafRes P (hZV.trans hVW) x :=
  (P.map_comp_apply (homOfLE hVW).op (homOfLE hZV).op x).symm

 theorem modulePresheafRes_refl {W : X.Opens} (h : W ≤ W) (x : P.obj (op W)) :
    modulePresheafRes P h x = x := by
  change P.map (𝟙 (op W)) x = x
  rw [P.map_id]
  rfl

variable
  (e : ∀ i (W : X.Opens), W ≤ U i → P.obj (op W) ≃ₗ[Γ(X, W)] Γ(X, W))
  (he : ∀ i {W V : X.Opens} (hi : W ≤ U i) (hVW : V ≤ W) (x : P.obj (op W)),
    e i V (hVW.trans hi) (modulePresheafRes P hVW x) = resO hVW (e i W hi x))
  (hg : ∀ i j (W : X.Opens) (hi : W ≤ U i) (hj : W ≤ U j) (x : P.obj (op W)),
    e i W hi x = resO (le_inf hi hj) (g.transition i j) * e j W hj x)

 def chartCoordinateComparison (W : X.Opens) :
    P.obj (op W) →ₗ[Γ(X, W)] ChartSec U g W where
  toFun x := ⟨fun i => e i (W ⊓ U i) inf_le_right (modulePresheafRes P inf_le_left x), by
    intro i j
    rw [← he i inf_le_right (twoChart_le₁ (U i) (U j) W),
      ← he j inf_le_right (twoChart_le₂ (U i) (U j) W)]
    simp only [modulePresheafRes_comp]
    exact hg i j (W ⊓ (U i ⊓ U j))
      (inf_le_right.trans inf_le_left) (inf_le_right.trans inf_le_right)
      (modulePresheafRes P inf_le_left x)⟩
  map_add' x y := by
    apply ChartSec.ext'
    intro i
    change e i (W ⊓ U i) inf_le_right
      (P.map (homOfLE (inf_le_left : W ⊓ U i ≤ W)).op (x + y)) = _
    rw [map_add, map_add]
    rfl
  map_smul' r x := by
    apply ChartSec.ext'
    intro i
    change e i (W ⊓ U i) inf_le_right
      (P.map (homOfLE (inf_le_left : W ⊓ U i ≤ W)).op (r • x)) =
      resO inf_le_left r * e i (W ⊓ U i) inf_le_right
        (P.map (homOfLE (inf_le_left : W ⊓ U i ≤ W)).op x)
    rw [P.map_smul]
    change e i (W ⊓ U i) inf_le_right
      ((resO inf_le_left r) • modulePresheafRes P inf_le_left x) =
      resO inf_le_left r * e i (W ⊓ U i) inf_le_right (modulePresheafRes P inf_le_left x)
    rw [map_smul]
    rfl

 theorem chartCoordinateComparison_chart (i : ι) {W : X.Opens} (hi : W ≤ U i)
    (x : P.obj (op W)) :
    chartSections g i hi (chartCoordinateComparison U g P e he hg W x) = e i W hi x := by
  change resO (le_inf le_rfl hi)
    (e i (W ⊓ U i) inf_le_right (modulePresheafRes P inf_le_left x)) = _
  rw [← he i inf_le_right (le_inf le_rfl hi), modulePresheafRes_comp,
    modulePresheafRes_refl]

 theorem chartCoordinateComparison_bijective (i : ι) {W : X.Opens} (hi : W ≤ U i) :
    Function.Bijective (chartCoordinateComparison U g P e he hg W) := by
  have h : (chartSections g i hi) ∘ (chartCoordinateComparison U g P e he hg W) =
      e i W hi := funext (chartCoordinateComparison_chart U g P e he hg i hi)
  have hb : Function.Bijective ((chartSections g i hi) ∘
      (chartCoordinateComparison U g P e he hg W)) := by
    rw [h]
    exact (e i W hi).bijective
  exact ((chartSections g i hi).bijective.of_comp_iff' _).mp hb

 def chartCoordinateComparisonHom : P ⟶ (chartModule U g).val where
  app W := ModuleCat.ofHom (chartCoordinateComparison U g P e he hg W.unop)
  naturality := by
    intro W V f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply ChartSec.ext'
    intro i
    change e i (V.unop ⊓ U i) inf_le_right
      (modulePresheafRes P inf_le_left (modulePresheafRes P f.unop.le x)) =
      resO (inf_le_inf_right (U i) f.unop.le)
        (e i (W.unop ⊓ U i) inf_le_right (modulePresheafRes P inf_le_left x))
    rw [← he i inf_le_right (inf_le_inf_right (U i) f.unop.le),
      modulePresheafRes_comp, modulePresheafRes_comp]

end ArithCoh.Geom
