module

public import RequestProject.DRR.Divisor.OriginalDoubleIdealMultiplication
public import RequestProject.DRR.Divisor.CanonicalTensorSymmetry

/-!
# Convergence of independent original ideal symmetries on the DRR branch

Two independent DRR sources are now present:

* `OriginalDoubleIdealMultiplication` constructs the exchange of the
  ORIGINAL two Cartier-ideal multiplication maps on the entire raw triple
  tensor presheaf, and then its genuine sheafification.
* `CanonicalTensorSymmetry` constructs the literal swap of the original
  two tensor SHEAVES and proves its pure-section normalization.

This file shows they use the SAME, geometrically normalized braiding,
not unrelated isomorphisms differing by a line-unit scalar. In particular
the actual original two-Cartier multiplication exchange can be written
using the canonical sheaf/presheaf braiding employed in the NEW normalized
double-kernel interchange.

Nothing below identifies the frame-constructed associator with the
sheafified intrinsic associator; this remains necessary before proving
the original double-kernel inclusion square and the S6 quotient/Koszul
exchange. Source-only candidates, NO Lean build or axiom audit.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open MonoidalCategory BraidedCategory
open ArithCoh.RelativeCanonical
open scoped TensorProduct

namespace ArithCoh.DRR.Divisor

variable {X D E : Scheme.{0}}
  (ι : D ⟶ X) (κ : E ⟶ X) (N : X.Modules)

private noncomputable local instance :
    MonoidalCategory (PresheafOfModules.{0} X.ringCatSheaf.val) :=
  PresheafOfModules.monoidalCategory (R := X.presheaf)

private noncomputable local instance :
    SymmetricCategory (PresheafOfModules.{0} X.ringCatSheaf.val) :=
  PresheafOfModules.symmetricCategory (R := X.presheaf)

/-- The explicitly constructed ideal-presheaf tensor swap is the
SAME morphism as the canonical braiding used by the new sheaf swap.
Equality is proved by tensor extensionality on original sections,
not by picking any trivializing generator. -/
theorem originalIdealPresheafSwap_eq_braiding :
    originalIdealPresheafSwap ι κ =
      (β_ (originalCartierIdeal ι).val
        (originalCartierIdeal κ).val) := by
  apply Iso.ext
  apply PresheafOfModules.hom_ext
  intro W
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro e f
  rfl

/-- On the SAME actual sheafTensor objects, the original explicitly
defined sheafified swap is literally the canonical one. This prevents
an independent line-unit ambiguity at the ideal-symmetry stage. -/
theorem originalIdealSheafifiedSwap_eq_canonical :
    (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.val)).mapIso
      (originalIdealPresheafSwap ι κ) =
        canonicalSheafTensorSwap
          (originalCartierIdeal ι) (originalCartierIdeal κ) := by
  rw [originalIdealPresheafSwap_eq_braiding]
  rfl

/-- The actual original two-Cartier multiplication law is compatible
with the canonical braiding used in `doubleTwistNormalizedSwapIso`
at the SOURCE presheaf level. Both multiplications are the original
`idealMulPresheaf`, not assumed abstract maps. -/
theorem originalDoubleIdealAction_exchange_canonical :
    originalDoubleIdealAction ι κ N =
      PresheafOfModules.Monoidal.tensorHom
          (β_ (originalCartierIdeal ι).val
            (originalCartierIdeal κ).val).hom (𝟙 N.val) ≫
        originalDoubleIdealAction κ ι N := by
  calc
    originalDoubleIdealAction ι κ N =
        originalDoubleIdealActionSwapped ι κ N :=
      originalDoubleIdealAction_exchange ι κ N
    _ = _ := by
      unfold originalDoubleIdealActionSwapped
      rw [originalIdealPresheafSwap_eq_braiding ι κ]

end ArithCoh.DRR.Divisor
