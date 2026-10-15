module

public import RequestProject.TwistGeneration.InverseLineNativeIdealIsoCore
public import RequestProject.TwistGeneration.TensorFrameSectionCore
public import RequestProject.RelativeCanonical.TensorLocalFramesCore

/-! Tensor cancellation for the actual native zero ideal, normalized by the
original section. The tensor of the literal ideal inclusion agrees with the
unit-to-line section map after the constructed cancellation isomorphism. -/
@[expose] public noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open ArithCoh.Geom ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.DRR.Divisor
open ArithCoh.Faltings.Calculus ArithCoh.SerreLambda
open scoped TensorProduct
namespace ArithCoh.TwistGeneration
variable {X : Scheme.{0}} (L : X.Modules)

/-- The original global section acts through the literal structure-section scalar. -/
def sectionUnitMapApp (s : Γ(L, ⊤)) (W : X.Opens) :
    Γ(X, W) →ₗ[Γ(X, W)] Γ(L, W) where
  toFun r := r • moduleRes L le_top s
  map_add' r r' := add_smul r r' _
  map_smul' r r' := mul_smul r r' _

/-- The genuine structure-module morphism supplied by the original section. -/
def sectionUnitMap (s : Γ(L, ⊤)) : (SheafOfModules.unit X.ringCatSheaf : X.Modules) ⟶ L :=
  ⟨{ app := fun W => ModuleCat.ofHom (sectionUnitMapApp L s W.unop)
     naturality := fun {W W'} f => by
       apply ModuleCat.hom_ext
       apply LinearMap.ext
       intro r
       change Γ(X, W.unop) at r
       change resO f.unop.le r • moduleRes L (le_top : W'.unop ≤ ⊤) s =
         moduleRes L f.unop.le (r • moduleRes L (le_top : W.unop ≤ ⊤) s)
       simp only [moduleRes_smul, moduleRes_comp] }⟩

lemma sectionUnitMap_app (s : Γ(L, ⊤)) (W : X.Opens) (r : Γ(X, W)) :
    Scheme.Modules.Hom.app (sectionUnitMap L s) W r = r • moduleRes L le_top s := rfl

variable (𝔘 : FiniteAffineCover X) (A : LineBundleAtlas L 𝔘)

/-- Cancellation uses the actual frame representation and the existing chart
multiplication isomorphism with the inverse cocycle. -/
def lineInverseTensorIso :
    sheafTensor L (chartModule 𝔘.U (cocycleInv (lineFrameCocycle 𝔘.U A))) ≅
      SheafOfModules.unit X.ringCatSheaf :=
  sheafTensorIso (lineFrameIso 𝔘.U A 𝔘.covers).symm (Iso.refl _) ≪≫
    chartTensorIso (g'' := lineFrameCocycle 𝔘.U (fun j => unitFrame (𝔘.U j)))
      (fun j k => by rw [unitFrameCocycle_transition, cocycle_mul_inv_transition]) 𝔘.covers ≪≫
    lineFrameIso 𝔘.U (fun j => unitFrame (𝔘.U j)) 𝔘.covers

/-- The cancellation scalar is the product of the two original coordinates. -/
lemma lineInverseTensorIso_tmul_coordinate (j : 𝔘.ι) (W : X.Opens) (hW : W ≤ 𝔘.U j)
    (a : Γ(L, W)) (b : ChartSec 𝔘.U (cocycleInv (lineFrameCocycle 𝔘.U A)) W) :
    (lineInverseTensorIso L 𝔘 A).hom.app W
      (sheafTensorSection L (chartModule 𝔘.U (cocycleInv (lineFrameCocycle 𝔘.U A))) W
        (a ⊗ₜ[Γ(X, W)] b)) =
      (A j).e W hW a * chartSections (cocycleInv (lineFrameCocycle 𝔘.U A)) j hW b := by
  let g := lineFrameCocycle 𝔘.U A
  let g₀ := lineFrameCocycle 𝔘.U (fun k => unitFrame (𝔘.U k))
  have hg : ∀ k l, g₀.transition k l = g.transition k l * (cocycleInv g).transition k l := by
    intro k l
    change 1 = g.transition k l * (cocycleInv g).transition k l
    exact (cocycle_mul_inv_transition g k l).symm
  change (lineFrameIso 𝔘.U (fun k => unitFrame (𝔘.U k)) 𝔘.covers).hom.app W
      ((chartTensorIso hg 𝔘.covers).hom.app W
        ((sheafTensorMap (lineFrameIso 𝔘.U A 𝔘.covers).inv (𝟙 _)).app W
          (sheafTensorSection L (chartModule 𝔘.U (cocycleInv g)) W
            (a ⊗ₜ[Γ(X, W)] b)))) = _
  rw [sheafTensorSection_map, chartTensorIso_tmul]
  change (lineFrameIso 𝔘.U (fun k => unitFrame (𝔘.U k)) 𝔘.covers).hom.app W
    (chartSecMul hg ((lineFrameIso 𝔘.U A 𝔘.covers).inv.app W a) b) = _
  have hc := lineFrameIso_hom_coordinates 𝔘.U (fun k => unitFrame (𝔘.U k))
    𝔘.covers j W hW (chartSecMul hg ((lineFrameIso 𝔘.U A 𝔘.covers).inv.app W a) b)
  change (lineFrameIso 𝔘.U (fun k => unitFrame (𝔘.U k)) 𝔘.covers).hom.app W
      (chartSecMul hg ((lineFrameIso 𝔘.U A 𝔘.covers).inv.app W a) b) =
    chartSections g₀ j hW
      (chartSecMul hg ((lineFrameIso 𝔘.U A 𝔘.covers).inv.app W a) b) at hc
  rw [hc]
  have hm : chartSections g₀ j hW
      (chartSecMul hg ((lineFrameIso 𝔘.U A 𝔘.covers).inv.app W a) b) =
      chartSections g j hW ((lineFrameIso 𝔘.U A 𝔘.covers).inv.app W a) *
        chartSections (cocycleInv g) j hW b := by
    simp only [chartSections_apply, chartSecMul_apply, map_mul]
  rw [hm, lineFrameIso_inv_coordinates]

variable [X.IsSeparated] [IsIntegral X] (s : Γ(L, ⊤))
  (hL : LocallyRankOne L) (hs : s ≠ 0)

include hL hs in
/-- The native ideal is genuinely locally rank one through the proved normalized isomorphism. -/
theorem nativeZeroIdeal_locallyRankOne :
    LocallyRankOne (immersionIdealSheaf (finiteFrameSectionZeroImmersion L 𝔘 A s)) :=
  locallyRankOne_of_iso (inverseLineNativeZeroIdealIso L 𝔘 A s hL hs).symm
    (chartModule_locallyRankOne _ 𝔘.covers)

/-- Actual tensor cancellation with the literal zero-immersion ideal sheaf. -/
def lineNativeZeroIdealTensorIso :
    sheafTensor L (immersionIdealSheaf (finiteFrameSectionZeroImmersion L 𝔘 A s)) ≅
      SheafOfModules.unit X.ringCatSheaf :=
  sheafTensorIso (Iso.refl L) (inverseLineNativeZeroIdealIso L 𝔘 A s hL hs).symm ≪≫
    lineInverseTensorIso L 𝔘 A

/-- Its exact local scalar is the original L-coordinate times the inverse-ideal coordinate. -/
lemma lineNativeZeroIdealTensorIso_tmul_coordinate
    (j : 𝔘.ι) (W : X.Opens) (hW : W ≤ 𝔘.U j)
    (a : Γ(L, W)) (q : Γ(immersionIdealSheaf (finiteFrameSectionZeroImmersion L 𝔘 A s), W)) :
    (lineNativeZeroIdealTensorIso L 𝔘 A s hL hs).hom.app W
      (sheafTensorSection L (immersionIdealSheaf (finiteFrameSectionZeroImmersion L 𝔘 A s)) W
        (a ⊗ₜ[Γ(X, W)] q)) =
      (A j).e W hW a * chartSections (cocycleInv (lineFrameCocycle 𝔘.U A)) j hW
        ((inverseLineNativeZeroIdealIso L 𝔘 A s hL hs).inv.app W q) := by
  change (lineInverseTensorIso L 𝔘 A).hom.app W
    ((sheafTensorMap (𝟙 L) (inverseLineNativeZeroIdealIso L 𝔘 A s hL hs).inv).app W
      (sheafTensorSection L (immersionIdealSheaf (finiteFrameSectionZeroImmersion L 𝔘 A s)) W
        (a ⊗ₜ[Γ(X, W)] q))) = _
  rw [sheafTensorSection_map]
  exact lineInverseTensorIso_tmul_coordinate L 𝔘 A j W hW a _

/-- The ideal inclusion, in the inverse coordinate furnished by the actual
isomorphism, is multiplication by the original section coordinate. -/
lemma nativeZeroIdeal_inclusion_coordinate
    (j : 𝔘.ι) (W : X.Opens) (hW : W ≤ 𝔘.U j)
    (q : Γ(immersionIdealSheaf (finiteFrameSectionZeroImmersion L 𝔘 A s), W)) :
    (immersionIdealInclusion (finiteFrameSectionZeroImmersion L 𝔘 A s)).app W q =
      chartSections (cocycleInv (lineFrameCocycle 𝔘.U A)) j hW
        ((inverseLineNativeZeroIdealIso L 𝔘 A s hL hs).inv.app W q) *
      (A j).e W hW (moduleRes L le_top s) := by
  have he := congrArg (fun f => f.app W q)
    (inverseLineNativeZeroIdealIso L 𝔘 A s hL hs).inv_hom_id
  change (inverseLineToNativeZeroIdeal L 𝔘 A s).app W
    ((inverseLineNativeZeroIdealIso L 𝔘 A s hL hs).inv.app W q) = q at he
  exact (congrArg ((immersionIdealInclusion (finiteFrameSectionZeroImmersion L 𝔘 A s)).app W)
    he).symm.trans (inverseLineToNativeZeroIdeal_app_inclusion L 𝔘 A s j W hW _)

/-- The genuine tensor of the native inclusion has the exact section-map square
on every chart subopen, with no independent choice of scalar normalization. -/
lemma lineNativeZeroIdealTensorIso_inclusion_on_chart
    (j : 𝔘.ι) (W : X.Opens) (hW : W ≤ 𝔘.U j)
    (a : Γ(L, W)) (q : Γ(immersionIdealSheaf (finiteFrameSectionZeroImmersion L 𝔘 A s), W)) :
    (sheafTensorMap (𝟙 L) (immersionIdealInclusion (finiteFrameSectionZeroImmersion L 𝔘 A s)) ≫
      (sheafTensorRightUnitIso L).hom).app W
      (sheafTensorSection L (immersionIdealSheaf (finiteFrameSectionZeroImmersion L 𝔘 A s)) W
        (a ⊗ₜ[Γ(X, W)] q)) =
    ((lineNativeZeroIdealTensorIso L 𝔘 A s hL hs).hom ≫ sectionUnitMap L s).app W
      (sheafTensorSection L (immersionIdealSheaf (finiteFrameSectionZeroImmersion L 𝔘 A s)) W
        (a ⊗ₜ[Γ(X, W)] q)) := by
  change (sheafTensorRightUnitIso L).hom.app W
      ((sheafTensorMap (𝟙 L) (immersionIdealInclusion (finiteFrameSectionZeroImmersion L 𝔘 A s))).app W
        (sheafTensorSection L (immersionIdealSheaf (finiteFrameSectionZeroImmersion L 𝔘 A s)) W
          (a ⊗ₜ[Γ(X, W)] q))) =
    Scheme.Modules.Hom.app (sectionUnitMap L s) W ((lineNativeZeroIdealTensorIso L 𝔘 A s hL hs).hom.app W
      (sheafTensorSection L (immersionIdealSheaf (finiteFrameSectionZeroImmersion L 𝔘 A s)) W
        (a ⊗ₜ[Γ(X, W)] q)))
  rw [sheafTensorSection_map, sheafTensorRightUnitIso_tmul,
    lineNativeZeroIdealTensorIso_tmul_coordinate L 𝔘 A s hL hs j W hW,
    sectionUnitMap_app, nativeZeroIdeal_inclusion_coordinate L 𝔘 A s hL hs j W hW]
  apply ((A j).e W hW).injective
  simp only [map_smul]
  change (chartSections (cocycleInv (lineFrameCocycle 𝔘.U A)) j hW
      ((inverseLineNativeZeroIdealIso L 𝔘 A s hL hs).inv.app W q) *
      (A j).e W hW (moduleRes L le_top s)) * (A j).e W hW a =
    ((A j).e W hW a * chartSections (cocycleInv (lineFrameCocycle 𝔘.U A)) j hW
      ((inverseLineNativeZeroIdealIso L 𝔘 A s hL hs).inv.app W q)) *
      (A j).e W hW (moduleRes L le_top s)
  ac_rfl

/-- The literal tensor-inclusion square in the actual module-sheaf category. -/
theorem lineNativeZeroIdealTensorIso_inclusion :
    sheafTensorMap (𝟙 L) (immersionIdealInclusion (finiteFrameSectionZeroImmersion L 𝔘 A s)) ≫
      (sheafTensorRightUnitIso L).hom =
    (lineNativeZeroIdealTensorIso L 𝔘 A s hL hs).hom ≫ sectionUnitMap L s := by
  apply sheafTensorSection_hom_ext
  intro W a q
  refine TopCat.Sheaf.eq_of_locally_eq' ⟨L.presheaf, L.isSheaf⟩
    (fun j => W ⊓ 𝔘.U j) W (fun j => homOfLE inf_le_left)
    (chartMap_cover 𝔘.U 𝔘.covers W) _ _ (fun j => ?_)
  rw [moduleHom_res, moduleHom_res, sheafTensorSection_res]
  exact lineNativeZeroIdealTensorIso_inclusion_on_chart L 𝔘 A s hL hs j
    (W ⊓ 𝔘.U j) inf_le_right (moduleRes L inf_le_left a)
    (moduleRes (immersionIdealSheaf (finiteFrameSectionZeroImmersion L 𝔘 A s)) inf_le_left q)

end ArithCoh.TwistGeneration
