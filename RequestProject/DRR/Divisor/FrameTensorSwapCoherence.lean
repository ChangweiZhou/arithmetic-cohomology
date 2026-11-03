module

public import RequestProject.DRR.Divisor.ChartTensorSwapNormalization
public import RequestProject.DRR.HorizontalIteration.TensorCancellation

/-!
# The ORIGINAL frame-derived tensor commutor is the canonical symmetry

The original arithmetic DRR proof built
`HorizontalIteration.tensorCommLineIso` from original common frames,
their chart tensor isomorphisms, and commutative multiplication.
The newer global double-Cartier source uses
`canonicalSheafTensorSwap`, obtained from the sheafification of
the symmetric presheaf-of-modules braiding.

These are NOT permitted to be unrelated line isomorphisms:
a line-unit discrepancy would invalidate the original
two-divisor determinant exchange and metric normalization.

`ChartTensorSwapNormalization` proves the two chart tensor
multiplications, in opposite order, identify the EXACT SAME
pure-section swap on the same original sheafTensor objects.
Here we transport that comparison through the original common
frame isomorphisms. Naturality of the true sheaf tensor braiding
then eliminates both auxiliary frame changes.

The conclusion is an EQUALITY OF THE ACTUAL ORIGINAL SHEAF
MORPHISMS, not equality of Picard classes or an isomorphism
asserted merely to exist. This is the specific original-commutor
coherence required by `doubleTwistDownCommutes`.

The next gap is the remaining frame-built THREE-FACTOR
`tensorAssocLineIso`: compare it with the normalized
sheafified presheaf associator. After that, derive the original
two-kernel inclusion square from `DoubleKernelActionNaturality`
and the previously proved true multiplication exchange.

No Lean compilation or axiom-audit execution occurred.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 400000

open AlgebraicGeometry CategoryTheory TopologicalSpace
open ArithCoh.Geom ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.DRR.HorizontalIteration

namespace ArithCoh.DRR.Divisor

variable {X : Scheme.{0}}

/-- The original common-frame `tensorCommLineIso`, on the SAME
actual locally rank-one source sheaves, is the intrinsic
sheafification-braiding symmetry. The proof retains every original
frame comparison and cancels them by braiding naturality, not
by choosing a unit scalar or assuming monoidal coherence. -/
theorem tensorCommLineIso_eq_canonical
    (F G : X.Modules) (hF : LocallyRankOne F)
    (hG : LocallyRankOne G) :
    (tensorCommLineIso F G hF hG).hom =
      (canonicalSheafTensorSwap F G).hom := by
  let c := commonFrames F G hF hG
  let f := lineFrameIso c.U c.A c.iSup_eq_top
  let g := lineFrameIso c.U c.B c.iSup_eq_top
  have hs := originalChartSwapIso_eq_canonical
    (g := c.cocF) (h := c.cocG) c.iSup_eq_top
  change
    (sheafTensorIso f.symm g.symm).hom ≫
      (originalChartSwapIso c.cocF c.cocG c.iSup_eq_top).hom ≫
        (sheafTensorIso g f).hom =
      (canonicalSheafTensorSwap F G).hom
  rw [hs]
  change
    sheafTensorMap f.inv g.inv ≫
      (canonicalSheafTensorSwap
        (chartModule c.U (lineFrameCocycle c.U c.A))
        (chartModule c.U (lineFrameCocycle c.U c.B))).hom ≫
          sheafTensorMap g.hom f.hom =
      (canonicalSheafTensorSwap F G).hom
  rw [← Category.assoc, canonicalSheafTensorSwap_naturality f.inv g.inv,
    Category.assoc, ← sheafTensorMap_comp, g.inv_hom_id, f.inv_hom_id,
    sheafTensorMap_id, Category.comp_id]

end ArithCoh.DRR.Divisor
