module
public import RequestProject.RelativeCanonical.LocalIsomorphism
public import RequestProject.ProjectiveTwists.PNTwistMultiplication
public import RequestProject.TwistGeneration.ChartMapGluing

/-! Actual tensor product of chart-glued lines. The multiplication is constructed
on genuine sections, checked in the actual local frames, then sheafified. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open scoped TensorProduct
namespace ArithCoh.RelativeCanonical
open ArithCoh.Geom
variable {X : Scheme.{0}} {ι : Type} {U : ι → X.Opens}
  {g g' g'' : ChartCocycle U}
  (hg : ∀ i j, g''.transition i j = g.transition i j * g'.transition i j)

/-- The sectionwise genuine tensor multiplication presheaf morphism. -/
def chartTensorPresheafMap :
    PresheafOfModules.Monoidal.tensorObj (R := X.presheaf)
      (chartModule U g).val (chartModule U g').val ⟶ (chartModule U g'').val where
  app W := by
    change ModuleCat.of Γ(X,W.unop)
      (ChartSec U g W.unop ⊗[Γ(X,W.unop)] ChartSec U g' W.unop) ⟶
      ModuleCat.of Γ(X,W.unop) (ChartSec U g'' W.unop)
    exact ModuleCat.ofHom (TensorProduct.lift (chartSecMulLinear hg W.unop))
  naturality {W W'} f := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro s t
    change chartSecMul hg (moduleRes (chartModule U g) f.unop.le s)
      (moduleRes (chartModule U g') f.unop.le t) =
      moduleRes (chartModule U g'') f.unop.le (chartSecMul hg s t)
    exact (chartSecMul_res hg f.unop.le s t).symm

/-- The actual local multiplication map is a linear equivalence in the supplied frames. -/
theorem chartTensorPresheafMap_bijective (i : ι) (W : X.Opens) (hW : W ≤ U i) :
    Function.Bijective ((chartTensorPresheafMap hg).app (op W)) := by
  let e := ((TensorProduct.congr (chartSections g i hW) (chartSections g' i hW)).trans
      (TensorProduct.lid Γ(X, W) Γ(X, W))).trans (chartSections g'' i hW).symm
  have heq : ((chartTensorPresheafMap hg).app (op W)).hom = e.toLinearMap := by
    apply TensorProduct.ext'
    intro s t
    apply (chartSections g'' i hW).injective
    change (chartSections g'' i hW) (chartSecMul hg s t) =
      (chartSections g'' i hW) ((chartSections g'' i hW).symm
        ((chartSections g i hW) s * (chartSections g' i hW) t))
    rw [LinearEquiv.apply_symm_apply]
    simp only [chartSections_apply, chartSecMul_apply, map_mul]
  change Function.Bijective ((chartTensorPresheafMap hg).app (op W)).hom
  rw [heq]
  exact e.bijective

/-- Actual sheaf tensor multiplication is an isomorphism of the glued line sheaves. -/
def chartTensorIso (hU : (⨆ i, U i) = ⊤) :
    sheafTensor (chartModule U g) (chartModule U g') ≅ chartModule U g'' := by
  haveI := sheafificationMap_isIso_of_cover U hU (chartTensorPresheafMap hg)
    (chartTensorPresheafMap_bijective hg)
  exact asIso ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.val)).map
    (chartTensorPresheafMap hg)) ≪≫ sheafifyUnderlyingIso (chartModule U g'')

end ArithCoh.RelativeCanonical
