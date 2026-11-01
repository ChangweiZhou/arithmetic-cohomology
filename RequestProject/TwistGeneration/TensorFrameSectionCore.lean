module

public import RequestProject.RelativeCanonical.ChartTensorCore
public import RequestProject.RelativeCanonical.LineRepresentationCore
public import RequestProject.SerreLambda.SheafTensorSectionCore

/-! Exact section normalizations of the existing chart tensor isomorphism,
line-frame isomorphism and tensor unit. These formulas use the sheafification
unit; no global surjectivity of pure section tensors is assumed. -/
@[expose] public noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open ArithCoh.Geom ArithCoh.Curves ArithCoh.SerreLambda
open scoped TensorProduct
namespace ArithCoh.RelativeCanonical
variable {X : Scheme.{0}}

local instance : CategoryTheory.MonoidalCategory
    (PresheafOfModules.{0} X.ringCatSheaf.val) :=
  PresheafOfModules.monoidalCategory (R := X.presheaf)

/-- Restriction of a pure section tensor uses the original restrictions of both
factors and the genuine sheafification unit. -/
theorem sheafTensorSection_res (F G : X.Modules) {W V : X.Opens}
    (h : V ≤ W) (a : Γ(F, W)) (b : Γ(G, W)) :
    moduleRes (sheafTensor F G) h
      (sheafTensorSection F G W (a ⊗ₜ[Γ(X, W)] b)) =
    sheafTensorSection F G V (moduleRes F h a ⊗ₜ[Γ(X, V)] moduleRes G h b) := by
  exact (PresheafOfModules.naturality_apply
    ((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.val)).unit.app
      (PresheafOfModules.Monoidal.tensorObj (R := X.presheaf) F.val G.val))
    (homOfLE h).op (a ⊗ₜ[Γ(X, W)] b)).symm

/-- The actual chart tensor isomorphism has its defining multiplication as
adjunction mate. -/
theorem chartTensorIso_homEquiv {ι : Type} {U : ι → X.Opens}
    {g g' g'' : ChartCocycle U}
    (hg : ∀ i j, g''.transition i j = g.transition i j * g'.transition i j)
    (hU : (⨆ i, U i) = ⊤) :
    sheafTensorHomEquiv (chartModule U g) (chartModule U g') (chartModule U g'')
      (chartTensorIso hg hU).hom = chartTensorPresheafMap hg := by
  let adj := PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.val)
  change adj.homEquiv _ _
    ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.val)).map
      (chartTensorPresheafMap hg) ≫ adj.counit.app (chartModule U g'')) = _
  exact (adj.homEquiv _ (chartModule U g'')).apply_symm_apply (chartTensorPresheafMap hg)

/-- Evaluation on the original sheafification unit is literal chart-section multiplication. -/
theorem chartTensorIso_tmul {ι : Type} {U : ι → X.Opens}
    {g g' g'' : ChartCocycle U}
    (hg : ∀ i j, g''.transition i j = g.transition i j * g'.transition i j)
    (hU : (⨆ i, U i) = ⊤) (W : X.Opens)
    (a : ChartSec U g W) (b : ChartSec U g' W) :
    (chartTensorIso hg hU).hom.app W
      (sheafTensorSection (chartModule U g) (chartModule U g') W
        (a ⊗ₜ[Γ(X, W)] b)) = chartSecMul hg a b := by
  rw [sheafTensorSection_post, chartTensorIso_homEquiv]
  rfl

/-- The forward frame isomorphism has the original frame-coordinate map. -/
theorem lineFrameIso_hom_coordinates {F : X.Modules} {ι : Type}
    (U : ι → X.Opens) (A : ∀ i, ModuleTrivialOn F (U i))
    (hU : (⨆ i, U i) = ⊤) (i : ι) (W : X.Opens) (hW : W ≤ U i)
    (a : ChartSec U (lineFrameCocycle U A) W) :
    (A i).e W hW ((lineFrameIso U A hU).hom.app W a) =
      chartSections (lineFrameCocycle U A) i hW a :=
  lineFrameMap_coordinates U A hU i W hW a

/-- The inverse frame map recovers the same actual local coordinate. -/
theorem lineFrameIso_inv_coordinates {F : X.Modules} {ι : Type}
    (U : ι → X.Opens) (A : ∀ i, ModuleTrivialOn F (U i))
    (hU : (⨆ i, U i) = ⊤) (i : ι) (W : X.Opens) (hW : W ≤ U i)
    (a : Γ(F, W)) :
    chartSections (lineFrameCocycle U A) i hW ((lineFrameIso U A hU).inv.app W a) =
      (A i).e W hW a := by
  rw [← lineFrameIso_hom_coordinates U A hU i W hW]
  have h := congrArg (fun f => f.app W a) (lineFrameIso U A hU).inv_hom_id
  change (lineFrameIso U A hU).hom.app W ((lineFrameIso U A hU).inv.app W a) = a at h
  rw [h]

/-- The actual right tensor-unit isomorphism sends a pure section tensor to
its genuine scalar action. -/
theorem sheafTensorRightUnitIso_tmul (F : X.Modules) (W : X.Opens)
    (a : Γ(F, W)) (r : Γ(X, W)) :
    (sheafTensorRightUnitIso F).hom.app W
      (sheafTensorSection F (SheafOfModules.unit X.ringCatSheaf) W
        (a ⊗ₜ[Γ(X, W)] r)) = r • a := by
  have hm : sheafTensorHomEquiv F (SheafOfModules.unit X.ringCatSheaf) F
      (sheafTensorRightUnitIso F).hom =
      (CategoryTheory.MonoidalCategory.rightUnitor F.val).hom := by
    let adj := PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.val)
    change adj.homEquiv _ _
      ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.val)).map
        (CategoryTheory.MonoidalCategory.rightUnitor F.val).hom ≫ adj.counit.app F) = _
    exact (adj.homEquiv _ F).apply_symm_apply
      (CategoryTheory.MonoidalCategory.rightUnitor F.val).hom
  rw [sheafTensorSection_post, hm]
  exact ModuleCat.MonoidalCategory.rightUnitor_hom_apply
    (R := Γ(X, W)) (M := ModuleCat.of Γ(X, W) Γ(F, W)) a r

end ArithCoh.RelativeCanonical
