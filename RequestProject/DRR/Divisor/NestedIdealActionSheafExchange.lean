module

public import RequestProject.DRR.Divisor.NestedSheafTensorHomExt

/-!
# The ORIGINAL nested Cartier ideal actions commute as SHEAF MORPHISMS

The preceding module proved that maps out of an original nested
sheafTensor object are determined by their genuine nested pure
sections, by sheaf descent over line-bundle trivializing opens.
It did not assume global tensor-section surjectivity.

The true source maps
   I_E tensor (I_F tensor N) -> N
   I_F tensor (I_E tensor N) -> N
were already built from the original `idealMulPresheaf` via the
sheafification adjunction. `originalNestedIdealAction_exchange_pure`
proves the desired compatibility on the actual nested pure sections.

Here that proven pure identity is upgraded through the new local
extensionality theorem to equality of the ENTIRE ORIGINAL
O_X-module sheaf morphisms, retaining their actual source,
original Cartier ideal multiplication and original coefficient N.

This is the global algebraic nested-action interchange. The
remaining D2 kernel diagram needs to identify the original
double-kernel tensor presentations with this pair of maps;
original S6 determinant supported quotients/Koszul signs still
remain after the source diagram.

Source candidate only. No Lean compilation or axiom audit.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory
open ArithCoh.RelativeCanonical

namespace ArithCoh.DRR.Divisor

variable {X D E : Scheme.{0}} (ι : D ⟶ X)
  (κ : E ⟶ X) (N : X.Modules)

/-- Equality of the two ORIGINAL nested Cartier ideal multiplication
maps as complete sheaf morphisms, under the exact normalized
associator–commutor–associator.
The proof uses true sheaf locality to extend the earlier pure
section identity. It does NOT assert false global surjectivity
of Γ(I_E)⊗Γ(I_F) → Γ(I_E⊗I_F). -/
theorem originalNestedIdealAction_exchange
    (hIE : LocallyRankOne (originalCartierIdeal ι))
    (hIF : LocallyRankOne (originalCartierIdeal κ))
    (hN : LocallyRankOne N) :
    originalNestedIdealAction ι κ N =
      (originalNestedTensorSwap
        (originalCartierIdeal ι)
        (originalCartierIdeal κ) N hIE hIF hN).hom ≫
          originalNestedIdealAction κ ι N := by
  apply nestedSheafTensorHom_ext_of_pure
    (originalCartierIdeal ι)
    (originalCartierIdeal κ) N N hIF hN
  intro W a b n
  exact originalNestedIdealAction_exchange_pure
    ι κ N hIE hIF hN W a b n

end ArithCoh.DRR.Divisor
