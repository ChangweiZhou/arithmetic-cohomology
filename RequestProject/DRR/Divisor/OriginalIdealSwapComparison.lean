module

public import RequestProject.DRR.Divisor.DoubleTwistNormalizedSwap
public import RequestProject.DRR.Divisor.OriginalDoubleIdealMultiplication

/-!
# Exact comparison: original Cartier presheaf swap = canonical sheaf swap

The parallel original-multiplication producer introduced
`originalIdealPresheafSwap` using literal `TensorProduct.comm`
on actual original Cartier-ideal sections. The normalized double-twist
producer independently introduced `canonicalSheafTensorSwap` by
sheafifying the genuine presheaf braiding.

These two producers must be identified *on exactly the same map*,
rather than treated as unrelated equivalent line bundles.

The present comparison proves:
  1. The original Cartier presheaf swap IS the sectionwise presheaf
     braiding `presheafTensorSwap`, not an independently chosen isomorphism.
  2. Sheafifying that original map is literally the canonical
     `sheafTensor` swap constructed for the original ideals.

The proof uses the actual pure `TensorProduct.comm` and the existing
presheaf-module tensor hom extensionality. No chosen frame,
arbitrary determinant scalar, global freeness or CUBE is assumed.

This closes the **central swap identification** between the two
Round-15 source candidates. Still open: compare the *frame-defined*
`tensorCommLineIso` in the older
`doubleTwistDownCommutes` with this braiding; normalize the
frame-defined associator and the genuine `twistDownTensorIso`
multiplication against the original sheafification unit; and
then prove the actual double-kernel inclusion square and full
Koszul-signed S6 insertion exchange.

Checked on 2026-10-14 by a focused `lake env lean` (no errors, no
`sorry`), after replacing the nonexistent
`PresheafOfModules.symmetricCategory` braiding by `presheafTensorSwap`.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory BraidedCategory
open ArithCoh.RelativeCanonical
open scoped TensorProduct

namespace ArithCoh.DRR.Divisor

variable {X D E : Scheme.{0}}
  (ι : D ⟶ X) (κ : E ⟶ X)

noncomputable local instance :
    MonoidalCategory (PresheafOfModules.{0} X.ringCatSheaf.val) :=
  PresheafOfModules.monoidalCategory (R := X.presheaf)

/-- The independently constructed ORIGINAL presheaf swap on the two
Cartier ideal sheaves is exactly the sectionwise presheaf braiding, on
the SAME original presheaf morphism. -/
theorem originalIdealPresheafSwap_eq_braiding :
    (originalIdealPresheafSwap ι κ).hom =
      (presheafTensorSwap (originalCartierIdeal ι)
        (originalCartierIdeal κ)).hom := by
  apply PresheafOfModules.hom_ext
  intro W
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro e f
  rfl

/-- The two Round-15 sheaf-level symmetry constructions coincide
as actual original O_X-module morphisms; the proof is the functorial
sheafification of the already identified presheaf swap. -/
theorem canonicalSheafTensorSwap_originalCartier :
    (canonicalSheafTensorSwap
        (originalCartierIdeal ι) (originalCartierIdeal κ)).hom =
      (PresheafOfModules.sheafification
        (𝟙 X.ringCatSheaf.val)).map
          (originalIdealPresheafSwap ι κ).hom := by
  change
    (PresheafOfModules.sheafification
      (𝟙 X.ringCatSheaf.val)).map
        (presheafTensorSwap (originalCartierIdeal ι)
          (originalCartierIdeal κ)).hom =
      (PresheafOfModules.sheafification
        (𝟙 X.ringCatSheaf.val)).map
          (originalIdealPresheafSwap ι κ).hom
  exact congrArg
    (fun f => (PresheafOfModules.sheafification
      (𝟙 X.ringCatSheaf.val)).map f)
    (originalIdealPresheafSwap_eq_braiding ι κ).symm

end ArithCoh.DRR.Divisor
