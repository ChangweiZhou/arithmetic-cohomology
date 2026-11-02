module

/- Private bounded import/prefix compatibility cut of exact revision 868295142f2171d99ca747acc42b32e15d655e9b. Existing declaration bodies are unchanged. SOURCE ONLY until a source-bound receipt records acceptance. -/

public import RequestProject.DRR.Divisor.AffineCommonFramesCore
public import RequestProject.DRR.Divisor.PositiveTwistCocycleCore
public import RequestProject.RelativeCanonical.TensorLocalFramesCore

/-! Exact original generic common-frame positive twist and cancellation formulas.
Verification status is recorded in the accompanying focused receipt. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Geom
namespace ArithCoh.DRR.Divisor

section Twist

variable {X : Scheme.{0}} {F G : X.Modules} (c : CommonFrames F G)

/-- The cocycle of `F` on the common cover. -/
abbrev CommonFrames.cocF : ChartCocycle c.U := lineFrameCocycle c.U c.A

/-- The cocycle of `G` on the common cover. -/
abbrev CommonFrames.cocG : ChartCocycle c.U := lineFrameCocycle c.U c.B

/-- `G⁻¹`, the chart line bundle of the inverse cocycle of `G`. -/
def CommonFrames.invG : X.Modules := chartModule c.U (cocycleInv c.cocG)

/-- `G⁻¹ ⊗ F`, as the chart line bundle of `g⁻¹ · f`. -/
def CommonFrames.invGF : X.Modules := chartModule c.U (productChartCocycle (cocycleInv c.cocG) c.cocF)

lemma CommonFrames.invG_locallyRankOne : LocallyRankOne c.invG :=
  chartModule_locallyRankOne _ c.iSup_eq_top

lemma CommonFrames.invGF_locallyRankOne : LocallyRankOne c.invGF :=
  chartModule_locallyRankOne _ c.iSup_eq_top

/-- `G⁻¹ ⊗ F ≅ G⁻¹F`. -/
def CommonFrames.invGTensorIso : sheafTensor c.invG F ≅ c.invGF :=
  sheafTensorIso (Iso.refl _) (lineFrameIso c.U c.A c.iSup_eq_top).symm ≪≫
    chartTensorIso (fun _ _ => rfl) c.iSup_eq_top

/-- `G ⊗ G⁻¹F ≅ F`. -/
def CommonFrames.tensorInvGFIso : sheafTensor G c.invGF ≅ F :=
  sheafTensorIso (lineFrameIso c.U c.B c.iSup_eq_top).symm (Iso.refl _) ≪≫
    chartTensorIso (g'' := c.cocF) (fun i j => by
      change _ = c.cocG.transition i j * ((cocycleInv c.cocG).transition i j * c.cocF.transition i j)
      rw [← mul_assoc, cocycle_mul_inv_transition c.cocG, one_mul]) c.iSup_eq_top ≪≫
    lineFrameIso c.U c.A c.iSup_eq_top

/-- `G ⊗ G⁻¹ ≅ 𝒪`. -/
def CommonFrames.tensorInvGIso : sheafTensor G c.invG ≅ SheafOfModules.unit X.ringCatSheaf :=
  sheafTensorIso (lineFrameIso c.U c.B c.iSup_eq_top).symm (Iso.refl _) ≪≫
    chartTensorIso (g'' := lineFrameCocycle c.U (fun i => unitFrame (c.U i))) (fun i j => by
      rw [unitFrameCocycle_transition, cocycle_mul_inv_transition c.cocG]) c.iSup_eq_top ≪≫
    lineFrameIso c.U (fun i => unitFrame (c.U i)) c.iSup_eq_top

end Twist

end ArithCoh.DRR.Divisor
