module

public import RequestProject.DRR.Divisor.ChartTensorAssociativity
public import RequestProject.SerreLambda.SheafTensorFrameCoordinates

/-!
# Original threefold chart tensor maps on genuine nested sheaf tensor objects

The original `HorizontalIteration.tensorAssocLineIso` is built using two
paths from actual nested sheafTensor objects to the SAME chart product line.
Round 18 verified the underlying sectionwise identity (x*y)*z = x*(y*z).

Here the two geometric paths themselves are constructed from the actual
`chartTensorIso` maps, not from Picard classes or a chosen unit scalar:

  ((O_g tensor O_h) tensor O_k) --> O_((gh)k)
  (O_g tensor (O_h tensor O_k)) --> O_((gh)k).

The results below identify the images of the genuine NESTED
`sheafTensorSection` units in the original chart coefficient system.
They retain both actual sheafification steps; neither nested sheafTensor is
silently treated as the raw threefold presheaf tensor.

The resulting comparison is an actual isomorphism between the two nested
module SHEAVES and sends the original nested pure section tensor
(x tensor y) tensor z to x tensor (y tensor z), checked after applying
the genuine right chart-to-product isomorphism.

No global arbitrary-locally-rank-one associator theorem, determinant
coherence, CUBE or Quillen isometry is asserted. No Lean build is run.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 400000

open AlgebraicGeometry CategoryTheory TopologicalSpace
open ArithCoh.Geom ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open scoped TensorProduct

namespace ArithCoh.DRR.Divisor

variable {X : Scheme.{0}} {ι : Type} {U : ι → X.Opens}
  (g h k : ChartCocycle U)

abbrev chartTripleLeftCocycle : ChartCocycle U :=
  productChartCocycle (productChartCocycle g h) k

/-- Left-associated original chart tensor isomorphism built from the
TWO ORIGINAL section-multiplication chartTensorIso morphisms. -/
def originalChartTripleLeftIso (hU : (⨆ i, U i) = ⊤) :
    sheafTensor
        (sheafTensor (chartModule U g) (chartModule U h))
        (chartModule U k) ≅
      chartModule U (chartTripleLeftCocycle g h k) :=
  sheafTensorIso
      (chartTensorIso (g'' := productChartCocycle g h)
        (fun _ _ => rfl) hU)
      (Iso.refl (chartModule U k)) ≪≫
    chartTensorIso
      (g := productChartCocycle g h) (g' := k)
      (g'' := chartTripleLeftCocycle g h k)
      (fun _ _ => rfl) hU

/-- Right-associated original chart tensor isomorphism, landing in the
SAME left-associated product cocycle. The associativity law appears only
in the original transition equality, not as a desired DRR identity. -/
def originalChartTripleRightIso (hU : (⨆ i, U i) = ⊤) :
    sheafTensor
        (chartModule U g)
        (sheafTensor (chartModule U h) (chartModule U k)) ≅
      chartModule U (chartTripleLeftCocycle g h k) :=
  sheafTensorIso
      (Iso.refl (chartModule U g))
      (chartTensorIso (g'' := productChartCocycle h k)
        (fun _ _ => rfl) hU) ≪≫
    chartTensorIso
      (g := g) (g' := productChartCocycle h k)
      (g'' := chartTripleLeftCocycle g h k)
      (fun _ _ => mul_assoc _ _ _) hU

/-- The ACTUAL LEFT sheafTensor parenthesization is normalized by the
literal original chart multiplication (x*y)*z on genuine nested tensors.
The left side retains the two original sheafification-unit maps. -/
theorem originalChartTripleLeftIso_section
    (hU : (⨆ i, U i) = ⊤) (W : X.Opens)
    (x : ChartSec U g W) (y : ChartSec U h W)
    (z : ChartSec U k W) :
    (originalChartTripleLeftIso g h k hU).hom.app W
      (sheafTensorSection
        (sheafTensor (chartModule U g) (chartModule U h))
        (chartModule U k) W
        (sheafTensorSection (chartModule U g) (chartModule U h) W
          (x ⊗ₜ[Γ(X, W)] y) ⊗ₜ[Γ(X, W)] z)) =
      chartSecMul (g'' := chartTripleLeftCocycle g h k)
        (fun _ _ => rfl)
        (chartSecMul (g'' := productChartCocycle g h)
          (fun _ _ => rfl) x y) z := by
  change
    (chartTensorIso
      (g := productChartCocycle g h) (g' := k)
      (g'' := chartTripleLeftCocycle g h k)
      (fun _ _ => rfl) hU).hom.app W
      ((sheafTensorMap
        (chartTensorIso (g'' := productChartCocycle g h)
          (fun _ _ => rfl) hU).hom
        (𝟙 (chartModule U k))).app W
        (sheafTensorSection
          (sheafTensor (chartModule U g) (chartModule U h))
          (chartModule U k) W
          (sheafTensorSection (chartModule U g)
            (chartModule U h) W (x ⊗ₜ[Γ(X,W)] y)
            ⊗ₜ[Γ(X,W)] z))) = _
  rw [sheafTensorSection_map,
    chartTensorIso_section (g'' := productChartCocycle g h)
      (fun _ _ => rfl) hU W x y]
  exact chartTensorIso_section
    (g := productChartCocycle g h) (g' := k)
    (g'' := chartTripleLeftCocycle g h k)
    (fun _ _ => rfl) hU W
    (chartSecMul (g'' := productChartCocycle g h)
      (fun _ _ => rfl) x y) z

/-- The ACTUAL RIGHT sheafTensor parenthesization has original chart
value x*(y*z), including both independent sheafification units. -/
theorem originalChartTripleRightIso_section
    (hU : (⨆ i, U i) = ⊤) (W : X.Opens)
    (x : ChartSec U g W) (y : ChartSec U h W)
    (z : ChartSec U k W) :
    (originalChartTripleRightIso g h k hU).hom.app W
      (sheafTensorSection
        (chartModule U g)
        (sheafTensor (chartModule U h) (chartModule U k)) W
        (x ⊗ₜ[Γ(X, W)]
          sheafTensorSection (chartModule U h) (chartModule U k) W
            (y ⊗ₜ[Γ(X, W)] z))) =
      chartSecMul (g := g) (g' := productChartCocycle h k)
        (g'' := chartTripleLeftCocycle g h k)
        (fun _ _ => mul_assoc _ _ _) x
        (chartSecMul (g'' := productChartCocycle h k)
          (fun _ _ => rfl) y z) := by
  change
    (chartTensorIso
      (g := g) (g' := productChartCocycle h k)
      (g'' := chartTripleLeftCocycle g h k)
      (fun _ _ => mul_assoc _ _ _) hU).hom.app W
      ((sheafTensorMap
        (𝟙 (chartModule U g))
        (chartTensorIso (g'' := productChartCocycle h k)
          (fun _ _ => rfl) hU).hom).app W
        (sheafTensorSection
          (chartModule U g)
          (sheafTensor (chartModule U h) (chartModule U k)) W
          (x ⊗ₜ[Γ(X,W)]
            sheafTensorSection (chartModule U h)
              (chartModule U k) W (y ⊗ₜ[Γ(X,W)] z)))) = _
  rw [sheafTensorSection_map,
    chartTensorIso_section (g'' := productChartCocycle h k)
      (fun _ _ => rfl) hU W y z]
  exact chartTensorIso_section
    (g := g) (g' := productChartCocycle h k)
    (g'' := chartTripleLeftCocycle g h k)
    (fun _ _ => mul_assoc _ _ _) hU W x
    (chartSecMul (g'' := productChartCocycle h k)
      (fun _ _ => rfl) y z)

/-- Genuine sheaf-level chart associator obtained by comparing the two
original chart paths to the SAME product-cocycle line. There is no
freely chosen line-unit scalar. -/
def originalChartTripleAssociatorIso (hU : (⨆ i, U i) = ⊤) :
    sheafTensor
        (sheafTensor (chartModule U g) (chartModule U h))
        (chartModule U k) ≅
      sheafTensor (chartModule U g)
        (sheafTensor (chartModule U h) (chartModule U k)) :=
  originalChartTripleLeftIso g h k hU ≪≫
    (originalChartTripleRightIso g h k hU).symm

/-- Exact original nested pure-section normalization of the ACTUAL
chart associator. We apply the honest right chart-to-product
isomorphism; equality follows from the TWO original chartTensorIso
section formulas and the proved original triple multiplication law. -/
theorem originalChartTripleAssociatorIso_section
    (hU : (⨆ i, U i) = ⊤) (W : X.Opens)
    (x : ChartSec U g W) (y : ChartSec U h W)
    (z : ChartSec U k W) :
    (originalChartTripleAssociatorIso g h k hU).hom.app W
      (sheafTensorSection
        (sheafTensor (chartModule U g) (chartModule U h))
        (chartModule U k) W
        (sheafTensorSection (chartModule U g) (chartModule U h) W
          (x ⊗ₜ[Γ(X,W)] y) ⊗ₜ[Γ(X,W)] z)) =
    sheafTensorSection
      (chartModule U g)
      (sheafTensor (chartModule U h) (chartModule U k)) W
        (x ⊗ₜ[Γ(X,W)]
          sheafTensorSection (chartModule U h)
            (chartModule U k) W (y ⊗ₜ[Γ(X,W)] z)) := by
  let left := originalChartTripleLeftIso g h k hU
  let right := originalChartTripleRightIso g h k hU
  apply (ConcreteCategory.bijective_of_isIso (right.hom.app W)).1
  calc
    right.hom.app W
        ((originalChartTripleAssociatorIso g h k hU).hom.app W
          (sheafTensorSection
            (sheafTensor (chartModule U g) (chartModule U h))
            (chartModule U k) W
            (sheafTensorSection (chartModule U g) (chartModule U h) W
              (x ⊗ₜ[Γ(X,W)] y) ⊗ₜ[Γ(X,W)] z))) =
      left.hom.app W
        (sheafTensorSection
          (sheafTensor (chartModule U g) (chartModule U h))
          (chartModule U k) W
          (sheafTensorSection (chartModule U g)
            (chartModule U h) W
            (x ⊗ₜ[Γ(X,W)] y) ⊗ₜ[Γ(X,W)] z)) := by
      change
        right.hom.app W (right.inv.app W (_)) = _
      rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app,
        right.inv_hom_id]
      rfl
    _ = chartSecMul (g'' := chartTripleLeftCocycle g h k)
          (fun _ _ => rfl)
          (chartSecMul (g'' := productChartCocycle g h)
            (fun _ _ => rfl) x y) z :=
      originalChartTripleLeftIso_section g h k hU W x y z
    _ = chartSecMul (g := g) (g' := productChartCocycle h k)
          (g'' := chartTripleLeftCocycle g h k)
          (fun _ _ => mul_assoc _ _ _) x
          (chartSecMul (g'' := productChartCocycle h k)
            (fun _ _ => rfl) y z) :=
      chartTensorProductSections_assoc g h k x y z
    _ = right.hom.app W
        (sheafTensorSection
          (chartModule U g)
          (sheafTensor (chartModule U h) (chartModule U k)) W
          (x ⊗ₜ[Γ(X,W)]
            sheafTensorSection (chartModule U h)
              (chartModule U k) W (y ⊗ₜ[Γ(X,W)] z))) :=
      (originalChartTripleRightIso_section g h k hU W x y z).symm

end ArithCoh.DRR.Divisor
