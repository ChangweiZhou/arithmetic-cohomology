module

public import RequestProject.DRR.Divisor.OriginalNestedTensorSwap
public import RequestProject.DRR.Divisor.DoubleKernelActionNaturality
public import RequestProject.DRR.Divisor.OriginalDoubleIdealMultiplication

/-!
# The original two-Cartier kernel inclusion square on nested pure sections

The original double-kernel inclusion has already been factored through
the TWO genuine original sheafified ideal multiplication maps, without
replacing their source by a new line-bundle class.

The earlier associator and tensor commutor normalization now gives the
ACTUAL nested source swap
  I_E tensor (I_F tensor N) -> I_F tensor (I_E tensor N)
on genuine sheafification-unit tensors.

This file forms the two original nested ideal actions and proves
the exact diagram on EVERY original nested pure tensor section:

  e tensor (f tensor n)
    |->  e • (f • n)
     =   f • (e • n)
    |<-  f tensor (e tensor n).

The equality is proved from the actual original kernel ideal sections
and commutativity of their action on N. Neither side uses a chosen
trivializing generator, abstract Picard class or comparison scalar.

This is NOT yet a global equality of all double-kernel sheaf morphisms:
the inner sheafTensor section unit need not be globally surjective.
The necessary local-to-global sheafification argument must be provided,
and the original S6 supported quotient/Koszul determinant comparison
remains separate. No Lean compilation or axiom printing was performed.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory
open ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open scoped TensorProduct

namespace ArithCoh.DRR.Divisor

variable {X D E : Scheme.{0}} (ι : D ⟶ X) (κ : E ⟶ X)
  (N : X.Modules)

local notation "IE" => originalCartierIdeal ι
local notation "IF" => originalCartierIdeal κ

/-- Original nested E-after-F action, on the TWO genuine
sheafTensor objects, from the previously proved single-insertion
`originalIdealActionSheaf` rather than an abstract pairing. -/
def originalNestedIdealAction :
    sheafTensor IE (sheafTensor IF N) ⟶ N :=
  sheafTensorMap (𝟙 IE) (originalIdealActionSheaf κ N) ≫
    originalIdealActionSheaf ι N

/-- Exact original pure section action for nested E-after-F insertion. -/
theorem originalNestedIdealAction_tmul
    (W : X.Opens) (a : Γ(IE, W)) (b : Γ(IF, W))
    (n : Γ(N, W)) :
    (originalNestedIdealAction ι κ N).app W
      (sheafTensorSection IE (sheafTensor IF N) W
        (a ⊗ₜ[Γ(X,W)]
          sheafTensorSection IF N W
            (b ⊗ₜ[Γ(X,W)] n))) =
      ((kernel.ι ((Scheme.Modules.pullbackPushforwardAdjunction ι).unit.app
        (SheafOfModules.unit X.ringCatSheaf))).app W a) •
        (((kernel.ι ((Scheme.Modules.pullbackPushforwardAdjunction κ).unit.app
          (SheafOfModules.unit X.ringCatSheaf))).app W b) • n) := by
  change
    (originalIdealActionSheaf ι N).app W
      ((sheafTensorMap (𝟙 IE)
        (originalIdealActionSheaf κ N)).app W
        (sheafTensorSection IE (sheafTensor IF N) W
          (a ⊗ₜ[Γ(X,W)]
            sheafTensorSection IF N W
              (b ⊗ₜ[Γ(X,W)] n)))) = _
  rw [sheafTensorSection_map, originalIdealActionSheaf_tmul,
    originalIdealActionSheaf_tmul]

/-- The actual two orders of the original nested Cartier ideal actions
commute on EVERY original nested pure sheaf tensor, under the exact
normalized nested associator–braiding–associator map.
The difference between this and a global sheaf-map identity is the
local-to-global sheafification argument for arbitrary inner sections. -/
theorem originalNestedIdealAction_exchange_pure
    (hIE : LocallyRankOne IE) (hIF : LocallyRankOne IF)
    (hN : LocallyRankOne N)
    (W : X.Opens) (a : Γ(IE, W)) (b : Γ(IF, W))
    (n : Γ(N, W)) :
    (originalNestedIdealAction ι κ N).app W
      (sheafTensorSection IE (sheafTensor IF N) W
        (a ⊗ₜ[Γ(X,W)]
          sheafTensorSection IF N W
            (b ⊗ₜ[Γ(X,W)] n))) =
    ((originalNestedTensorSwap IE IF N hIE hIF hN).hom ≫
      originalNestedIdealAction κ ι N).app W
        (sheafTensorSection IE (sheafTensor IF N) W
          (a ⊗ₜ[Γ(X,W)]
            sheafTensorSection IF N W
              (b ⊗ₜ[Γ(X,W)] n))) := by
  let z := sheafTensorSection IE (sheafTensor IF N) W
    (a ⊗ₜ[Γ(X,W)]
      sheafTensorSection IF N W (b ⊗ₜ[Γ(X,W)] n))
  have ha := originalNestedIdealAction_tmul ι κ N W a b n
  have hb := originalNestedIdealAction_tmul κ ι N W b a n
  change
    (originalNestedIdealAction ι κ N).app W z =
      (originalNestedIdealAction κ ι N).app W
        ((originalNestedTensorSwap IE IF N hIE hIF hN).hom.app W z)
  rw [originalNestedTensorSwap_section IE IF N hIE hIF hN W a b n]
  rw [ha, hb]
  exact smul_comm _ _ _

end ArithCoh.DRR.Divisor
