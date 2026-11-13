module

/- Private source-only exact degree-application cut. Not compiled. -/
public import RequestProject.TwistGeneration.TwistedModuleCore
public import RequestProject.RelativeCanonical.TensorLocalFramesCore


/-! The actual cocycle-twisted module is the genuine sheaf tensor with the
same scalar cocycle line. Its local coordinates are literal scalar products. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open scoped TensorProduct
namespace ArithCoh.Geom
open ArithCoh.RelativeCanonical
variable {X : Scheme.{0}} {ι : Type} {U : ι → X.Opens}
  (g : ChartCocycle U) (F : X.Modules)

/-- Multiply the genuine scalar-line tuple by an actual original module section. -/
def moduleChartMul {W : X.Opens} (a : ChartSec U g W) (s : Γ(F, W)) :
    ModuleChartSec U g F W :=
  ⟨fun i => a.1 i • moduleRes F inf_le_left s, by
    intro i j
    change moduleRes F _ (a.1 i • moduleRes F _ s) =
      resO _ _ • moduleRes F _ (a.1 j • moduleRes F _ s)
    simp only [moduleRes_smul, moduleRes_comp]
    rw [a.compat i j, mul_smul]⟩

@[simp] lemma moduleChartMul_apply {W : X.Opens} (a : ChartSec U g W)
    (s : Γ(F, W)) (i : ι) :
    (moduleChartMul g F a s).1 i = a.1 i • moduleRes F inf_le_left s := rfl

lemma moduleChartMul_res {W W' : X.Opens} (h : W' ≤ W)
    (a : ChartSec U g W) (s : Γ(F, W)) :
    moduleChartRes h (moduleChartMul g F a s) =
      moduleChartMul g F (chartRes h a) (moduleRes F h s) := by
  apply ModuleChartSec.ext'
  intro i
  simp only [moduleChartRes_apply, moduleChartMul_apply, chartRes_apply,
    moduleRes_smul, moduleRes_comp]

/-- The exact sectionwise bilinear multiplication, without a freeness assumption on F. -/
def moduleChartMulLinear (W : X.Opens) :
    ChartSec U g W →ₗ[Γ(X, W)] Γ(F, W) →ₗ[Γ(X, W)] ModuleChartSec U g F W where
  toFun a := {
    toFun := moduleChartMul g F a
    map_add' s t := by
      apply ModuleChartSec.ext'; intro i
      change a.1 i • moduleRes F (inf_le_left : W ⊓ U i ≤ W) (s + t) =
        a.1 i • moduleRes F (inf_le_left : W ⊓ U i ≤ W) s + a.1 i • moduleRes F (inf_le_left : W ⊓ U i ≤ W) t
      rw [map_add, smul_add]
    map_smul' r s := by
      apply ModuleChartSec.ext'; intro i
      change a.1 i • moduleRes F (inf_le_left : W ⊓ U i ≤ W) (r • s) =
        resO (inf_le_left : W ⊓ U i ≤ W) r • (a.1 i • moduleRes F (inf_le_left : W ⊓ U i ≤ W) s)
      rw [moduleRes_smul, smul_comm] }
  map_add' a b := by
    apply LinearMap.ext
    intro s
    apply ModuleChartSec.ext'
    intro i
    change (a.1 i + b.1 i) • moduleRes F (inf_le_left : W ⊓ U i ≤ W) s = _
    exact add_smul _ _ _
  map_smul' r a := by
    apply LinearMap.ext
    intro s
    apply ModuleChartSec.ext'
    intro i
    change (resO (inf_le_left : W ⊓ U i ≤ W) r * a.1 i) • moduleRes F (inf_le_left : W ⊓ U i ≤ W) s =
      resO (inf_le_left : W ⊓ U i ≤ W) r • (a.1 i • moduleRes F (inf_le_left : W ⊓ U i ≤ W) s)
    exact mul_smul _ _ _

/-- Literal multiplication in the prescribed chart coordinate. -/
lemma moduleChartMul_coordinate (i : ι) {W : X.Opens} (hW : W ≤ U i)
    (a : ChartSec U g W) (s : Γ(F, W)) :
    moduleChartSections g F i hW (moduleChartMul g F a s) =
      chartSections g i hW a • s := by
  simp only [moduleChartSections_apply, moduleChartMul_apply, moduleRes_smul,
    moduleRes_comp, moduleRes_refl, chartSections_apply]

/-- The sectionwise tensor map uses the original F and the exact cocycle line. -/
def moduleChartTensorPresheafMap :
    PresheafOfModules.Monoidal.tensorObj (R := X.presheaf)
      (chartModule U g).val F.val ⟶ (moduleChartModule U g F).val where
  app W := by
    change ModuleCat.of Γ(X, W.unop)
      (ChartSec U g W.unop ⊗[Γ(X, W.unop)] Γ(F, W.unop)) ⟶
      ModuleCat.of Γ(X, W.unop) (ModuleChartSec U g F W.unop)
    exact ModuleCat.ofHom (TensorProduct.lift (moduleChartMulLinear g F W.unop))
  naturality {W W'} f := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro a s
    change moduleChartMul g F (chartRes f.unop.le a) (moduleRes F f.unop.le s) =
      moduleChartRes f.unop.le (moduleChartMul g F a s)
    exact (moduleChartMul_res g F f.unop.le a s).symm

/-- Its pure tensor is normalized to the original scalar/module product. -/
lemma moduleChartTensorPresheafMap_tmul (W : X.Opens)
    (a : Γ(chartModule U g, W)) (s : Γ(F, W)) :
    (moduleChartTensorPresheafMap g F).app (op W) (a ⊗ₜ[Γ(X, W)] s) =
      moduleChartMul g F a s := rfl

/-- On every subopen of a chart the actual tensor map is a linear equivalence. -/
theorem moduleChartTensorPresheafMap_bijective (i : ι) (W : X.Opens) (hW : W ≤ U i) :
    Function.Bijective ((moduleChartTensorPresheafMap g F).app (op W)) := by
  let e := ((TensorProduct.congr (chartSections g i hW)
      (LinearEquiv.refl Γ(X, W) Γ(F, W))).trans
    (TensorProduct.lid Γ(X, W) Γ(F, W))).trans (moduleChartSections g F i hW).symm
  have heq : ((moduleChartTensorPresheafMap g F).app (op W)).hom = e.toLinearMap := by
    apply TensorProduct.ext'
    intro a s
    apply (moduleChartSections g F i hW).injective
    change moduleChartSections g F i hW (moduleChartMul g F a s) =
      moduleChartSections g F i hW ((moduleChartSections g F i hW).symm
        (chartSections g i hW a • s))
    rw [LinearEquiv.apply_symm_apply, moduleChartMul_coordinate]
  change Function.Bijective ((moduleChartTensorPresheafMap g F).app (op W)).hom
  rw [heq]
  exact e.bijective

/-- This is a genuine sheaf tensor identification, obtained from the normalized
sectionwise multiplication and the already checked local-isomorphism criterion. -/
def moduleChartTensorIso (hU : (⨆ i, U i) = ⊤) :
    sheafTensor (chartModule U g) F ≅ moduleChartModule U g F := by
  haveI := sheafificationMap_isIso_of_cover U hU (moduleChartTensorPresheafMap g F)
    (moduleChartTensorPresheafMap_bijective g F)
  exact asIso ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.val)).map
    (moduleChartTensorPresheafMap g F)) ≪≫ sheafifyUnderlyingIso (moduleChartModule U g F)

/-- Twisting a genuine line sheaf gives a genuine line sheaf. -/
theorem moduleChartModule_locallyRankOne (hU : (⨆ i, U i) = ⊤)
    (hF : LocallyRankOne F) : LocallyRankOne (moduleChartModule U g F) :=
  locallyRankOne_of_iso (moduleChartTensorIso g F hU).symm
    (sheafTensor_locallyRankOne (chartModule U g) F (chartModule_locallyRankOne g hU) hF)

/-- Twisting the actual structure module recovers the same scalar cocycle line. -/
def moduleChartUnitIso (hU : (⨆ i, U i) = ⊤) :
    moduleChartModule U g (SheafOfModules.unit X.ringCatSheaf) ≅ chartModule U g :=
  (moduleChartTensorIso g (SheafOfModules.unit X.ringCatSheaf) hU).symm ≪≫
    sheafTensorRightUnitIso (chartModule U g)

end ArithCoh.Geom
