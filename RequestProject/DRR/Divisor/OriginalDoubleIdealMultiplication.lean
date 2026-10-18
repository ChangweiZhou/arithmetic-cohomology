module

public import RequestProject.DRR.Divisor.TwistTensor
public import RequestProject.RelativeCanonical.SheafTensor

/-!
# The original two Cartier ideal multiplications commute on actual sheaf sections

The existing `twistDownTensorIso` is sheafification of an honest, original
presheaf multiplication `idealMulPresheaf`. The original double-kernel
exchange square must be proved at THIS multiplication map, not inferred
merely from the existence of a line-bundle commutor built using local frames.

For two original immersions E,F and the original coefficient sheaf N this
file constructs BOTH concrete morphisms

    (I_E ⊗ I_F) ⊗ N  ---> N

in the genuine presheaf-of-O-modules category: E-after-F and F-after-E,
the latter following the original tensor-factor swap. The swap itself is
constructed componentwise using the actual `TensorProduct.comm`
and its compatibility with the structure-sheaf restriction maps.

The equality is proved on EVERY original open's triple pure tensors by
commutativity of the original ring action and lifted to equality of the
actual presheaf morphisms. Thus no arbitrary comparison scalar, free
line-bundle basis, or assumed CUBE is involved.

This is a source-only intermediate endpoint: an additional compatibility
proof must identify the existing FRAME-CONSTRUCTED
`HorizontalIteration.tensorCommLineIso` and associator with these
canonical sectionwise tensor maps, then show that the corresponding
`twistDownTensorIso` and original kernel inclusions fit into this
same square. Only then is `doubleTwistDownCommutes` known to preserve the
two original sheaf injections. The global quotient determinant/Koszul
exchange remains separate. Checked on 2026-10-14 (focused
`lake env lean`, no errors or `sorry`; associator now named explicitly
and pure-tensor reduction stated via `show` coercions).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory
open scoped TensorProduct

namespace ArithCoh.DRR.Divisor

variable {X D E : Scheme.{0}}
  (ι : D ⟶ X) (κ : E ⟶ X) (N : X.Modules)

private noncomputable local instance :
    MonoidalCategory (PresheafOfModules.{0} X.ringCatSheaf.val) :=
  PresheafOfModules.monoidalCategory (R := X.presheaf)

/-- The genuine original ideal sheaf used in Cartier insertion.
No multiplicative presentation or Picard class is substituted. -/
abbrev originalCartierIdeal (f : D ⟶ X) : X.Modules :=
  twistDown f (SheafOfModules.unit X.ringCatSheaf)

/-- Exchange the factors in the actual tensor PRESHEAF, using
the unmodified sectionwise linear equivalence `TensorProduct.comm`.
The naturality equation says precisely that restriction maps commute
with swapping two original tensor sections. -/
def originalIdealPresheafSwap :
    PresheafOfModules.Monoidal.tensorObj (R := X.presheaf)
      (originalCartierIdeal ι).val (originalCartierIdeal κ).val ≅
    PresheafOfModules.Monoidal.tensorObj (R := X.presheaf)
      (originalCartierIdeal κ).val (originalCartierIdeal ι).val :=
  PresheafOfModules.isoMk
    (fun W => (TensorProduct.comm (Γ(X, W.unop))
      (Γ(originalCartierIdeal ι, W.unop))
      (Γ(originalCartierIdeal κ, W.unop))).toModuleIso)
    (by
      intro W V h
      apply ModuleCat.MonoidalCategory.tensor_ext
      intro a b
      simp only [PresheafOfModules.Monoidal.tensorObj_map_tmul]
      rfl)

/-- The original ideal-presheaf swap is genuinely involutive:
swapping twice returns the original triple tensor factor ordering.
This uses the actual symmetric `TensorProduct.comm`, not a chart
frame or an arbitrary line-bundle isomorphism. -/
theorem originalIdealPresheafSwap_symm :
    (originalIdealPresheafSwap ι κ).symm =
      originalIdealPresheafSwap κ ι := by
  apply Iso.ext
  apply PresheafOfModules.hom_ext
  intro W
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro e f
  rfl

/-- The actual geometric E-after-F action on the original coefficient
module sheaf, before sheafification. The two maps are the EXISTING
`idealMulPresheaf` for E and for F, with the original associator. -/
def originalDoubleIdealAction :
    PresheafOfModules.Monoidal.tensorObj (R := X.presheaf)
      (PresheafOfModules.Monoidal.tensorObj (R := X.presheaf)
        (originalCartierIdeal ι).val (originalCartierIdeal κ).val) N.val ⟶
      N.val :=
  ((PresheafOfModules.monoidalCategoryStruct (R := X.presheaf)).associator
    (originalCartierIdeal ι).val (originalCartierIdeal κ).val N.val).hom ≫
      PresheafOfModules.Monoidal.tensorHom
        (𝟙 (originalCartierIdeal ι).val) (idealMulPresheaf κ N) ≫
          idealMulPresheaf ι N

/-- The competing F-after-E action, transported along the ACTUAL swap
of the two original ideal factors, not an assumed determinant symmetry. -/
def originalDoubleIdealActionSwapped :
    PresheafOfModules.Monoidal.tensorObj (R := X.presheaf)
      (PresheafOfModules.Monoidal.tensorObj (R := X.presheaf)
        (originalCartierIdeal ι).val (originalCartierIdeal κ).val) N.val ⟶
      N.val :=
  PresheafOfModules.Monoidal.tensorHom
      (originalIdealPresheafSwap ι κ).hom (𝟙 N.val) ≫
        originalDoubleIdealAction κ ι N

/-- The two original Cartier-ideal multiplications on any sheaf section
are equal on genuine pure threefold tensors, by commutativity of
the original structure-sheaf action. -/
theorem originalDoubleIdealAction_pure
    (W : X.Opens)
    (e : Γ(originalCartierIdeal ι, W))
    (f : Γ(originalCartierIdeal κ, W))
    (s : Γ(N, W)) :
    (originalDoubleIdealAction ι κ N).app (op W)
      ((e ⊗ₜ[Γ(X, W)] f) ⊗ₜ[Γ(X, W)] s) =
    (originalDoubleIdealActionSwapped ι κ N).app (op W)
      ((e ⊗ₜ[Γ(X, W)] f) ⊗ₜ[Γ(X, W)] s) := by
  change
    (show Γ(N, W) from (show Γ(X, W) from (kernel.ι ((Scheme.Modules.pullbackPushforwardAdjunction ι).unit.app
        (SheafOfModules.unit X.ringCatSheaf))).app W e) •
      (show Γ(N, W) from (show Γ(X, W) from (kernel.ι ((Scheme.Modules.pullbackPushforwardAdjunction κ).unit.app
        (SheafOfModules.unit X.ringCatSheaf))).app W f) • s)) =
    (show Γ(N, W) from (show Γ(X, W) from (kernel.ι ((Scheme.Modules.pullbackPushforwardAdjunction κ).unit.app
        (SheafOfModules.unit X.ringCatSheaf))).app W f) •
      (show Γ(N, W) from (show Γ(X, W) from (kernel.ι ((Scheme.Modules.pullbackPushforwardAdjunction ι).unit.app
        (SheafOfModules.unit X.ringCatSheaf))).app W e) • s))
  exact smul_comm _ _ _

/-- Equality of the actual presheaf morphisms, not merely of pointwise
values on an arbitrarily selected basis. Tensor extensionality reduces
the entire original triple tensor carrier to the pure-tensor identity. -/
theorem originalDoubleIdealAction_exchange :
    originalDoubleIdealAction ι κ N =
      originalDoubleIdealActionSwapped ι κ N := by
  apply PresheafOfModules.hom_ext
  intro W
  apply ModuleCat.MonoidalCategory.tensor_ext₃'
  intro e f s
  exact originalDoubleIdealAction_pure ι κ N W.unop e f s

/-- The constructed two-ideal multiplication, on an ACTUAL
sheafification of the original triple presheaf, followed by the genuine
counit to the unchanged coefficient SHEAF N.
This source sheaf is explicitly displayed instead of claiming without
proof that iterated sheafTensor is definitionally associative. -/
def originalDoubleIdealActionSheaf :
    (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.val)).obj
      (PresheafOfModules.Monoidal.tensorObj (R := X.presheaf)
        (PresheafOfModules.Monoidal.tensorObj (R := X.presheaf)
          (originalCartierIdeal ι).val (originalCartierIdeal κ).val) N.val) ⟶ N :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.val)).map
      (originalDoubleIdealAction ι κ N) ≫
    (ArithCoh.RelativeCanonical.sheafifyUnderlyingIso N).hom

/-- Its exchange counterpart on the identical ORIGINAL sheafified
triple-tensor carrier. -/
def originalDoubleIdealActionSwappedSheaf :
    (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.val)).obj
      (PresheafOfModules.Monoidal.tensorObj (R := X.presheaf)
        (PresheafOfModules.Monoidal.tensorObj (R := X.presheaf)
          (originalCartierIdeal ι).val (originalCartierIdeal κ).val) N.val) ⟶ N :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.val)).map
      (originalDoubleIdealActionSwapped ι κ N) ≫
    (ArithCoh.RelativeCanonical.sheafifyUnderlyingIso N).hom

/-- Honest equality of the two maps of ORIGINAL module sheaves.
The target is N itself; equality follows by sheafifying the
independently checked original multiplication square. This does
NOT assert the separate isomorphism of the source with the original
double Cartier KERNEL or its full exact-sequence filtration. -/
theorem originalDoubleIdealActionSheaf_exchange :
    originalDoubleIdealActionSheaf ι κ N =
      originalDoubleIdealActionSwappedSheaf ι κ N := by
  unfold originalDoubleIdealActionSheaf originalDoubleIdealActionSwappedSheaf
  rw [originalDoubleIdealAction_exchange ι κ N]

end ArithCoh.DRR.Divisor
