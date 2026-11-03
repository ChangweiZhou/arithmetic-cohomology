module

public import RequestProject.RelativeCanonical.ChartTensorCore
public import RequestProject.RelativeCanonical.ProductChartCocycleCore
public import RequestProject.RelativeCanonical.LineRepresentationCore

/-! Original sheafification counit, chart tensor naturality and literal squared frame presentation. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open ArithCoh.Curves ArithCoh.Geom ArithCoh.RelativeCanonical
open scoped TensorProduct
namespace ArithCoh.Mumford.OriginalS6Divisor

section NativeSheafificationCounit

variable {X : Scheme.{0}}

/-- The ACTUAL counit defining `sheafifyUnderlyingIso`
is natural with respect to every genuine morphism
of module sheaves. This is the native adjunction
naturality, not a separately chosen comparison. -/
theorem sheafifyUnderlyingIso_natural
    {M N : X.Modules} (u : M ⟶ N) :
    (PresheafOfModules.sheafification
        (𝟙 X.ringCatSheaf.val)).map u.val ≫
      (sheafifyUnderlyingIso N).hom =
    (sheafifyUnderlyingIso M).hom ≫ u := by
  have hn := (PresheafOfModules.sheafificationAdjunction
    (𝟙 X.ringCatSheaf.val)).counit.naturality u
  simpa only [sheafifyUnderlyingIso,
    CategoryTheory.Functor.comp_map, asIso_hom] using hn

end NativeSheafificationCounit

section NativeTensorNaturality

variable {X : Scheme.{0}}
  {ι κ : Type}
  {U : ι → X.Opens} {V : κ → X.Opens}
  {g1 g2 g3 : ChartCocycle U}
  {h1 h2 h3 : ChartCocycle V}
  (mU : ∀ i j, g3.transition i j =
    g1.transition i j * g2.transition i j)
  (mV : ∀ i j, h3.transition i j =
    h1.transition i j * h2.transition i j)
  (c1 : chartModule U g1 ⟶ chartModule V h1)
  (c2 : chartModule U g2 ⟶ chartModule V h2)
  (c3 : chartModule U g3 ⟶ chartModule V h3)
  (coverU : (⨆ i, U i) = ⊤)
  (coverV : (⨆ j, V j) = ⊤)

/-- Promote one TRUE original tensor-PRESHEAF square to
naturality of the native SHEAFIFIED chart tensor map.
The input square is at the *source level*, not a presupposed
line isomorphism or positive determinant map. -/
theorem chartTensorIso_natural_of_presheaf
    (h : PresheafOfModules.Monoidal.tensorHom c1.val c2.val ≫
        chartTensorPresheafMap mV =
      chartTensorPresheafMap mU ≫ c3.val) :
    sheafTensorMap c1 c2 ≫
        (chartTensorIso mV coverV).hom =
      (chartTensorIso mU coverU).hom ≫ c3 := by
  let S := PresheafOfModules.sheafification
    (𝟙 X.ringCatSheaf.val)
  have hC := sheafifyUnderlyingIso_natural c3
  change
    (S.map (PresheafOfModules.Monoidal.tensorHom c1.val c2.val)) ≫
      (S.map (chartTensorPresheafMap mV) ≫
        (sheafifyUnderlyingIso (chartModule V h3)).hom) =
    (S.map (chartTensorPresheafMap mU) ≫
        (sheafifyUnderlyingIso (chartModule U g3)).hom) ≫ c3
  rw [← Category.assoc, ← S.map_comp, h,
    S.map_comp, Category.assoc, hC]
  simp only [Category.assoc]


end NativeTensorNaturality

section OriginalSquareFrame
variable {X : Scheme.{0}} {F : X.Modules}

/-- EXACT original construction for a squared line's chart:
the SAME genuine line-frame isomorphism is tensored with
itself and then multiplied using the actual sheafified chart
product, not a separately chosen squared bundle. -/
noncomputable def originalLineFrameSquareChartIso
    {η : Type} (W : η → X.Opens)
    (B : ∀ i, ModuleTrivialOn F (W i))
    (hW : (⨆ i, W i) = ⊤) :
    sheafTensor F F ≅
      chartModule W
        (productChartCocycle (lineFrameCocycle W B)
          (lineFrameCocycle W B)) :=
  sheafTensorIso (lineFrameIso W B hW).symm
    (lineFrameIso W B hW).symm ≪≫
      chartTensorIso (fun _ _ => rfl) hW

end OriginalSquareFrame

end ArithCoh.Mumford.OriginalS6Divisor
