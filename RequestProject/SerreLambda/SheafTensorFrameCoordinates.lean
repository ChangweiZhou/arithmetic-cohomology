module

public import RequestProject.SerreLambda.LineInverseNaturality

/-! Exact coordinates of the actual sheaf tensor product. The original
sheafification unit inserts pure section tensors; its naturality and triangle
identity identify these with the original chart multiplication. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open ArithCoh.RelativeCanonical ArithCoh.Geom ArithCoh.Curves
open scoped TensorProduct

namespace ArithCoh.SerreLambda
variable {X : Scheme.{0}}

/-- The original sheafification unit on actual section tensors. -/
def sheafTensorSection (F G : X.Modules) (W : X.Opens) :
    Γ(F, W) ⊗[Γ(X, W)] Γ(G, W) →ₗ[Γ(X, W)] Γ(sheafTensor F G, W) :=
  (((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.val)).unit.app
    (PresheafOfModules.Monoidal.tensorObj (R := X.presheaf) F.val G.val)).app (op W)).hom

/-- Evaluation of an actual tensor-sheaf morphism on the unit is its
prescribed sectionwise tensor morphism under the original adjunction. -/
theorem sheafTensorSection_post {F G H : X.Modules} (f : sheafTensor F G ⟶ H)
    (W : X.Opens) (z : Γ(F, W) ⊗[Γ(X, W)] Γ(G, W)) :
    f.app W (sheafTensorSection F G W z) =
      ((sheafTensorHomEquiv F G H f).app (op W)) z := by
  change _ = (((PresheafOfModules.sheafificationAdjunction
    (𝟙 X.ringCatSheaf.val)).homEquiv _ _ f).app (op W)) z
  rfl

/-- The actual sheaf tensor morphism sends pure section tensors to the
pure tensors of the original section maps. -/
theorem sheafTensorSection_map {F F' G G' : X.Modules}
    (f : F ⟶ F') (g : G ⟶ G') (W : X.Opens) (x : Γ(F, W)) (y : Γ(G, W)) :
    (sheafTensorMap f g).app W (sheafTensorSection F G W (x ⊗ₜ[Γ(X, W)] y)) =
      sheafTensorSection F' G' W (f.app W x ⊗ₜ[Γ(X, W)] g.app W y) := by
  have h := congrArg (fun k => ((k.app (op W)).hom) (x ⊗ₜ[Γ(X, W)] y))
    ((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.val)).unit.naturality
      (PresheafOfModules.Monoidal.tensorHom f.val g.val))
  exact h.symm

section Charts
variable {ι : Type} {U : ι → X.Opens} {g g' g'' : ChartCocycle U}
  (hg : ∀ i j, g''.transition i j = g.transition i j * g'.transition i j)
  (hU : (⨆ i, U i) = ⊤)

/-- The tensor chart isomorphism is normalized by its original sectionwise
multiplication, as an equality under the sheafification adjunction. -/
theorem chartTensorIso_homEquiv :
    sheafTensorHomEquiv (chartModule U g) (chartModule U g') (chartModule U g'')
      (chartTensorIso hg hU).hom = chartTensorPresheafMap hg := by
  let adj := PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.val)
  change adj.homEquiv _ _
    ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.val)).map
      (chartTensorPresheafMap hg) ≫ adj.counit.app (chartModule U g'')) = _
  exact (adj.homEquiv _ (chartModule U g'')).apply_symm_apply
    (chartTensorPresheafMap hg)

/-- Every pure tensor is sent to the literal product of its chart sections. -/
theorem chartTensorIso_section (W : X.Opens) (x : ChartSec U g W) (y : ChartSec U g' W) :
    (chartTensorIso hg hU).hom.app W
      (sheafTensorSection (chartModule U g) (chartModule U g') W (x ⊗ₜ[Γ(X, W)] y)) =
        chartSecMul hg x y := by
  rw [sheafTensorSection_post, chartTensorIso_homEquiv]
  rfl

end Charts

section Frames
variable {F G : X.Modules} {ι : Type} (U : ι → X.Opens)
  (A : ∀ i, ModuleTrivialOn F (U i)) (B : ∀ i, ModuleTrivialOn G (U i))
  (hU : (⨆ i, U i) = ⊤)

/-- The actual tensor line in the product of its original two frame cocycles. -/
def tensorLineFrameIso :
    sheafTensor F G ≅ chartModule U
      (productChartCocycle (lineFrameCocycle U A) (lineFrameCocycle U B)) :=
  sheafTensorIso (lineFrameIso U A hU).symm (lineFrameIso U B hU).symm ≪≫
    chartTensorIso (fun _ _ => rfl) hU

/-- Original frame coordinate on the actual tensor line. -/
def tensorLineCoordinate (i : ι) (W : X.Opens) (hW : W ≤ U i) :
    Γ(sheafTensor F G, W) ≃ₗ[Γ(X, W)] Γ(X, W) :=
  (((SheafOfModules.evaluation X.ringCatSheaf (op W)).mapIso
    (tensorLineFrameIso U A B hU)) ≪≫
      (chartSections (productChartCocycle (lineFrameCocycle U A)
        (lineFrameCocycle U B)) i hW).toModuleIso).toLinearEquiv

/-- The exact coordinate is the product of the original two factor
coordinates. This fixes the scalar normalization before any naturality use. -/
theorem tensorLineCoordinate_tmul (i : ι) (W : X.Opens) (hW : W ≤ U i)
    (x : Γ(F, W)) (y : Γ(G, W)) :
    tensorLineCoordinate U A B hU i W hW
      (sheafTensorSection F G W (x ⊗ₜ[Γ(X, W)] y)) =
        (A i).e W hW x * (B i).e W hW y := by
  change chartSections (productChartCocycle (lineFrameCocycle U A)
      (lineFrameCocycle U B)) i hW
    ((chartTensorIso (fun _ _ => rfl) hU).hom.app W
      ((sheafTensorMap (lineFrameIso U A hU).inv (lineFrameIso U B hU).inv).app W
        (sheafTensorSection F G W (x ⊗ₜ[(X.presheaf.obj (op W))] y)))) = _
  rw [sheafTensorSection_map, chartTensorIso_section]
  simp only [chartSections_apply, chartSecMul_apply, map_mul]
  change chartSections (lineFrameCocycle U A) i hW ((lineFrameIso U A hU).inv.app W x) *
    chartSections (lineFrameCocycle U B) i hW ((lineFrameIso U B hU).inv.app W y) = _
  rw [lineFrameIso_inv_coordinates, lineFrameIso_inv_coordinates]

include A B hU in
/-- On any original common frame open, every actual tensor-sheaf section is
an actual pure section tensor. No global sectionwise tensor assertion is used. -/
theorem sheafTensorSection_surjective_on_frame (i : ι) (W : X.Opens) (hW : W ≤ U i) :
    Function.Surjective (sheafTensorSection F G W) := by
  intro z
  refine ⟨((A i).e W hW).symm 1 ⊗ₜ[Γ(X, W)]
    ((B i).e W hW).symm (tensorLineCoordinate U A B hU i W hW z), ?_⟩
  apply (tensorLineCoordinate U A B hU i W hW).injective
  rw [tensorLineCoordinate_tmul, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply, one_mul]

end Frames
end ArithCoh.SerreLambda
