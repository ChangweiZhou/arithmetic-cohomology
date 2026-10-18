module

public import RequestProject.DRR.Divisor.ChartTensorTripleAssociator
public import RequestProject.DRR.HorizontalIteration.TensorCancellation

/-!
# Threefold tensor associator in the SAME original line-bundle frames

The previous chart result constructs both true nested sheafTensor paths
to the original triple-product chart line and proves their pure-section
normalization. The old `HorizontalIteration.tensorAssocLineIso` uses
precisely those two paths after transporting through the actual common
line-bundle frame isomorphisms.

This module proves the same normalization with ARBITRARY original
locally rank-one coefficient sheaves F, G, H, without silently
identifying unsheafified tensors and genuine tensor sheaves.

Every step uses the actual `sheafTensorMap` of the original sheaf
isomorphism, `sheafTensorSection_map`, and the already-proved
original chart multiplication formulas. The final theorem identifies
the old original associator's action on nested pure tensors, rather
than introducing a new associator as an unexplained scalar.

The equality is a pure-section statement for the original global
sheaf morphism. It is precisely the normalization needed for the
actual two-Cartier kernel-inclusion exchange. The latter and the
supported S6 determinant/Koszul exchange are not claimed here.

Source candidates; NO Lean compilation, typecheck or axiom audit run.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 400000

open AlgebraicGeometry CategoryTheory TopologicalSpace
open ArithCoh.Geom ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.DRR.HorizontalIteration
open scoped TensorProduct

namespace ArithCoh.DRR.Divisor

variable {X : Scheme.{0}} {ι : Type} {U : ι → X.Opens}
  {F G H : X.Modules} (g h k : ChartCocycle U)
  (eF : F ≅ chartModule U g)
  (eG : G ≅ chartModule U h)
  (eH : H ≅ chartModule U k)

/-- The exact LEFT path through original frame changes and the two
original chart multiplication maps. This is the actual definition
of the left factor in `tensorAssocLineIso`, expressed with generic
fixed frames, not a separate abstract Picard-class associator. -/
def originalFramedTripleLeftIso (hU : (⨆ i, U i) = ⊤) :
    sheafTensor (sheafTensor F G) H ≅
      chartModule U (chartTripleLeftCocycle g h k) :=
  sheafTensorIso
      (sheafTensorIso eF eG ≪≫
        chartTensorIso (g'' := productChartCocycle g h)
          (fun _ _ => rfl) hU)
      eH ≪≫
    chartTensorIso
      (g := productChartCocycle g h) (g' := k)
      (g'' := chartTripleLeftCocycle g h k)
      (fun _ _ => rfl) hU

/-- The exact RIGHT path through original frame changes and the two
original chart multiplication maps, landing in precisely the same
triple product chart as the left path. -/
def originalFramedTripleRightIso (hU : (⨆ i, U i) = ⊤) :
    sheafTensor F (sheafTensor G H) ≅
      chartModule U (chartTripleLeftCocycle g h k) :=
  sheafTensorIso
      eF
      (sheafTensorIso eG eH ≪≫
        chartTensorIso (g'' := productChartCocycle h k)
          (fun _ _ => rfl) hU) ≪≫
    chartTensorIso
      (g := g) (g' := productChartCocycle h k)
      (g'' := chartTripleLeftCocycle g h k)
      (fun _ _ => mul_assoc _ _ _) hU

/-- The actual original frame-selected threefold tensor associator. -/
def originalFramedTripleAssociatorIso (hU : (⨆ i, U i) = ⊤) :
    sheafTensor (sheafTensor F G) H ≅
      sheafTensor F (sheafTensor G H) :=
  originalFramedTripleLeftIso g h k eF eG eH hU ≪≫
    (originalFramedTripleRightIso g h k eF eG eH hU).symm

/-- The LEFT frame path sends an original nested tensor (x tensor y)
tensor z to the original product of their three FRAME TRANSPORTED
chart sections. Both original sheafification steps remain visible. -/
theorem originalFramedTripleLeftIso_section
    (hU : (⨆ i, U i) = ⊤) (W : X.Opens)
    (x : Γ(F, W)) (y : Γ(G, W)) (z : Γ(H, W)) :
    (originalFramedTripleLeftIso g h k eF eG eH hU).hom.app W
      (sheafTensorSection (sheafTensor F G) H W
        (sheafTensorSection F G W
          (x ⊗ₜ[Γ(X,W)] y) ⊗ₜ[Γ(X,W)] z)) =
    chartSecMul (g'' := chartTripleLeftCocycle g h k)
      (fun _ _ => rfl)
      (chartSecMul (g'' := productChartCocycle g h)
        (fun _ _ => rfl) (eF.hom.app W x) (eG.hom.app W y))
      (eH.hom.app W z) := by
  change
    (chartTensorIso
      (g := productChartCocycle g h) (g' := k)
      (g'' := chartTripleLeftCocycle g h k)
      (fun _ _ => rfl) hU).hom.app W
      ((sheafTensorMap
        ((sheafTensorIso eF eG ≪≫
          chartTensorIso (g'' := productChartCocycle g h)
            (fun _ _ => rfl) hU).hom) eH.hom).app W
        (sheafTensorSection (sheafTensor F G) H W
          (sheafTensorSection F G W
            (x ⊗ₜ[Γ(X,W)] y) ⊗ₜ[Γ(X,W)] z))) = _
  rw [sheafTensorSection_map]
  change
    (chartTensorIso
      (g := productChartCocycle g h) (g' := k)
      (g'' := chartTripleLeftCocycle g h k)
      (fun _ _ => rfl) hU).hom.app W
      (sheafTensorSection
        (chartModule U (productChartCocycle g h))
        (chartModule U k) W
        (((chartTensorIso (g'' := productChartCocycle g h)
          (fun _ _ => rfl) hU).hom.app W
          ((sheafTensorMap eF.hom eG.hom).app W
            (sheafTensorSection F G W
              (x ⊗ₜ[Γ(X,W)] y)))) ⊗ₜ[Γ(X,W)]
          eH.hom.app W z)) = _
  rw [sheafTensorSection_map,
    chartTensorIso_section (g'' := productChartCocycle g h)
      (fun _ _ => rfl) hU W (eF.hom.app W x) (eG.hom.app W y)]
  exact chartTensorIso_section
    (g := productChartCocycle g h) (g' := k)
    (g'' := chartTripleLeftCocycle g h k)
    (fun _ _ => rfl) hU W
    (chartSecMul (g'' := productChartCocycle g h)
      (fun _ _ => rfl) (eF.hom.app W x) (eG.hom.app W y))
    (eH.hom.app W z)

/-- The RIGHT frame path has the same original frame transported
threefold product, with opposite association. -/
theorem originalFramedTripleRightIso_section
    (hU : (⨆ i, U i) = ⊤) (W : X.Opens)
    (x : Γ(F, W)) (y : Γ(G, W)) (z : Γ(H, W)) :
    (originalFramedTripleRightIso g h k eF eG eH hU).hom.app W
      (sheafTensorSection F (sheafTensor G H) W
        (x ⊗ₜ[Γ(X,W)]
          sheafTensorSection G H W (y ⊗ₜ[Γ(X,W)] z))) =
    chartSecMul (g := g) (g' := productChartCocycle h k)
      (g'' := chartTripleLeftCocycle g h k)
      (fun _ _ => mul_assoc _ _ _)
      (eF.hom.app W x)
      (chartSecMul (g'' := productChartCocycle h k)
        (fun _ _ => rfl) (eG.hom.app W y) (eH.hom.app W z)) := by
  change
    (chartTensorIso (g := g) (g' := productChartCocycle h k)
      (g'' := chartTripleLeftCocycle g h k)
      (fun _ _ => mul_assoc _ _ _) hU).hom.app W
      ((sheafTensorMap eF.hom
        (sheafTensorIso eG eH ≪≫
          chartTensorIso (g'' := productChartCocycle h k)
            (fun _ _ => rfl) hU).hom).app W
        (sheafTensorSection F (sheafTensor G H) W
          (x ⊗ₜ[Γ(X,W)]
            sheafTensorSection G H W (y ⊗ₜ[Γ(X,W)] z)))) = _
  rw [sheafTensorSection_map]
  change
    (chartTensorIso (g := g) (g' := productChartCocycle h k)
      (g'' := chartTripleLeftCocycle g h k)
      (fun _ _ => mul_assoc _ _ _) hU).hom.app W
      (sheafTensorSection
        (chartModule U g)
        (chartModule U (productChartCocycle h k)) W
        (eF.hom.app W x ⊗ₜ[Γ(X,W)]
          ((chartTensorIso (g'' := productChartCocycle h k)
            (fun _ _ => rfl) hU).hom.app W
            ((sheafTensorMap eG.hom eH.hom).app W
              (sheafTensorSection G H W
                (y ⊗ₜ[Γ(X,W)] z)))))) = _
  rw [sheafTensorSection_map,
    chartTensorIso_section (g'' := productChartCocycle h k)
      (fun _ _ => rfl) hU W (eG.hom.app W y) (eH.hom.app W z)]
  exact chartTensorIso_section
    (g := g) (g' := productChartCocycle h k)
    (g'' := chartTripleLeftCocycle g h k)
    (fun _ _ => mul_assoc _ _ _) hU W
    (eF.hom.app W x)
    (chartSecMul (g'' := productChartCocycle h k)
      (fun _ _ => rfl) (eG.hom.app W y) (eH.hom.app W z))

/-- All original frame choices give the CORRECT associator action
on genuinely nested pure sheaf tensor sections: (x tensor y) tensor z
goes to x tensor (y tensor z). The right original frame-to-chart
map is an isomorphism, so we may test equality after applying it.
This is an equality on ORIGINAL sections, not merely classes. -/
theorem originalFramedTripleAssociatorIso_section
    (hU : (⨆ i, U i) = ⊤) (W : X.Opens)
    (x : Γ(F, W)) (y : Γ(G, W)) (z : Γ(H, W)) :
    (originalFramedTripleAssociatorIso g h k eF eG eH hU).hom.app W
      (sheafTensorSection (sheafTensor F G) H W
        (sheafTensorSection F G W
          (x ⊗ₜ[Γ(X,W)] y) ⊗ₜ[Γ(X,W)] z)) =
    sheafTensorSection F (sheafTensor G H) W
      (x ⊗ₜ[Γ(X,W)]
        sheafTensorSection G H W (y ⊗ₜ[Γ(X,W)] z)) := by
  let left := originalFramedTripleLeftIso g h k eF eG eH hU
  let right := originalFramedTripleRightIso g h k eF eG eH hU
  apply (ConcreteCategory.bijective_of_isIso (right.hom.app W)).1
  calc
    right.hom.app W
      ((originalFramedTripleAssociatorIso g h k eF eG eH hU).hom.app W
        (sheafTensorSection (sheafTensor F G) H W
          (sheafTensorSection F G W
            (x ⊗ₜ[Γ(X,W)] y) ⊗ₜ[Γ(X,W)] z))) =
      left.hom.app W
        (sheafTensorSection (sheafTensor F G) H W
          (sheafTensorSection F G W
            (x ⊗ₜ[Γ(X,W)] y) ⊗ₜ[Γ(X,W)] z)) := by
        change right.hom.app W (right.inv.app W (left.hom.app W _)) = _
        rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app,
          right.inv_hom_id]
        rfl
    _ = chartSecMul (g'' := chartTripleLeftCocycle g h k)
        (fun _ _ => rfl)
        (chartSecMul (g'' := productChartCocycle g h)
          (fun _ _ => rfl) (eF.hom.app W x) (eG.hom.app W y))
        (eH.hom.app W z) :=
      originalFramedTripleLeftIso_section g h k eF eG eH hU W x y z
    _ = chartSecMul (g := g) (g' := productChartCocycle h k)
        (g'' := chartTripleLeftCocycle g h k)
        (fun _ _ => mul_assoc _ _ _)
        (eF.hom.app W x)
        (chartSecMul (g'' := productChartCocycle h k)
          (fun _ _ => rfl) (eG.hom.app W y) (eH.hom.app W z)) :=
      chartTensorProductSections_assoc g h k
        (eF.hom.app W x) (eG.hom.app W y) (eH.hom.app W z)
    _ = right.hom.app W
      (sheafTensorSection F (sheafTensor G H) W
        (x ⊗ₜ[Γ(X,W)]
          sheafTensorSection G H W (y ⊗ₜ[Γ(X,W)] z))) :=
      (originalFramedTripleRightIso_section
        g h k eF eG eH hU W x y z).symm

end ArithCoh.DRR.Divisor
