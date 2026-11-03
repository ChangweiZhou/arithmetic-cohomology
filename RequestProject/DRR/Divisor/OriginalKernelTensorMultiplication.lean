module

public import RequestProject.DRR.Divisor.TwistTensor
public import RequestProject.SerreLambda.SheafTensorSectionExt

/-!
# The ACTUAL Cartier kernel inclusion is original ideal multiplication

The decisive missing normalization in the two-divisor S6 exchange is
not another abstract class identity: it is the assertion that the
repo's genuine

    twistDownTensorIso : I_D ⊗ N ≅ N(-D)

followed by the ORIGINAL kernel inclusion N(-D) -> N is exactly
the sheafified sectionwise multiplication

    (a tensor n) |-> (a as an O_X section) • n.

The source `idealMulPresheaf` and its factorization
`idealMulKernel_comp_ι` are ALREADY constructed and proved in
`Divisor.TwistTensor`. The actual sheafification adjunction
and `sheafTensorHomEquiv` normalize its unique sheaf extension.
We use the existing `sheafTensorSection_post` to retain this
normalization on every original pure tensor, then
`sheafTensorSection_hom_ext` to identify the whole sheaf map.

This is independent of the final DRR equality, global moving,
horizontal/vertical CUBE, or any chosen determinant scalar.

It supplies the single-step *actual kernel map compatibility*
needed to compare the two iterations under the original
threefold presheaf multiplication from Round 15. The separate
iterated-sheafTensor associator comparison, full double-kernel
exchange, supported quotient S6 determinants and Koszul sign
are still open. Checked on 2026-10-14 by a focused `lake env lean`
(no errors, no `sorry`) after repairing a missing `Limits` namespace
open and two reductions of the pure-tensor formula.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open scoped TensorProduct

namespace ArithCoh.DRR.Divisor

variable {X D : Scheme.{0}} (ι : D ⟶ X) (N : X.Modules)

/-- The ACTUAL sheafification of the original Cartier ideal
multiplication from the repo, with unchanged coefficient sheaf N.
It is the unique sheaf map whose pure-section action is
`idealMulPresheaf`, not an arbitrary line equivalence. -/
def originalIdealActionSheaf :
    sheafTensor (twistDown ι (SheafOfModules.unit X.ringCatSheaf)) N ⟶ N :=
  sheafTensorLift
    (twistDown ι (SheafOfModules.unit X.ringCatSheaf)) N N
    (idealMulPresheaf ι N)

/-- The genuine kernel/tensor sheaf isomorphism is normalized by
the SAME original presheaf multiplication that constructed it.
This identifies the actual adjunction mate, not a selected frame. -/
theorem twistDownTensorIso_homEquiv (hN : LocallyRankOne N) :
    sheafTensorHomEquiv
      (twistDown ι (SheafOfModules.unit X.ringCatSheaf)) N (twistDown ι N)
      (twistDownTensorIso ι N hN).hom =
        idealMulKernel ι N := by
  let adj := PresheafOfModules.sheafificationAdjunction
    (𝟙 X.ringCatSheaf.val)
  change adj.homEquiv _ _
      ((PresheafOfModules.sheafification
        (𝟙 X.ringCatSheaf.val)).map (idealMulKernel ι N) ≫
          adj.counit.app (twistDown ι N)) = _
  exact (adj.homEquiv _ (twistDown ι N)).apply_symm_apply
    (idealMulKernel ι N)

/-- Actual pure-tensor formula for the ORIGINAL sheafified ideal
action. It uses the constructed `sheafTensorLift` and the
already proved `idealMulPresheaf_tmul`. -/
theorem originalIdealActionSheaf_tmul
    (W : X.Opens)
    (a : Γ(twistDown ι (SheafOfModules.unit X.ringCatSheaf), W))
    (s : Γ(N, W)) :
    (originalIdealActionSheaf ι N).app W
      (sheafTensorSection
        (twistDown ι (SheafOfModules.unit X.ringCatSheaf)) N W
          (a ⊗ₜ[Γ(X, W)] s)) =
    (show Γ(N, W) from (show Γ(X, W) from (kernel.ι
      ((Scheme.Modules.pullbackPushforwardAdjunction ι).unit.app
        (SheafOfModules.unit X.ringCatSheaf))).app W a) • s) := by
  rw [sheafTensorSection_post, originalIdealActionSheaf, sheafTensorLift_spec]
  exact idealMulPresheaf_tmul ι N W a s

/-- THE genuine original single-Cartier kernel-inclusion map is the
sheafified ideal action. This is an equality of original O_X-module
morphisms, not a Picard class. It is proven on the sheafification
unit, with arbitrary global tensor-sheaf sections handled by
`sheafTensorSection_hom_ext` rather than falsely assuming
global pure-tensor surjectivity. -/
theorem twistDownTensorIso_comp_originalKernelInclusion
    (hN : LocallyRankOne N) :
    (twistDownTensorIso ι N hN).hom ≫
        (insertionSequence ι N).f =
      originalIdealActionSheaf ι N := by
  apply sheafTensorSection_hom_ext
  intro W a s
  let z := a ⊗ₜ[Γ(X, W)] s
  have hIso := sheafTensorSection_post
    (twistDownTensorIso ι N hN).hom W z
  rw [twistDownTensorIso_homEquiv ι N hN] at hIso
  have hKernel := congrArg
    (fun f => (f.app (op W)) z)
    (idealMulKernel_comp_ι ι N)
  change
    ((insertionSequence ι N).f).app W
      ((idealMulKernel ι N).app (op W) z) =
        (idealMulPresheaf ι N).app (op W) z at hKernel
  have hLift := sheafTensorSection_post
    (originalIdealActionSheaf ι N) W z
  rw [originalIdealActionSheaf, sheafTensorLift_spec] at hLift
  calc
    ((twistDownTensorIso ι N hN).hom ≫
        (insertionSequence ι N).f).app W
        (sheafTensorSection
          (twistDown ι (SheafOfModules.unit X.ringCatSheaf)) N W z) =
      ((insertionSequence ι N).f).app W
        ((twistDownTensorIso ι N hN).hom.app W
          (sheafTensorSection
            (twistDown ι (SheafOfModules.unit X.ringCatSheaf)) N W z)) := rfl
    _ = ((insertionSequence ι N).f).app W
      ((idealMulKernel ι N).app (op W) z) := by rw [hIso]; rfl
    _ = (idealMulPresheaf ι N).app (op W) z := hKernel
    _ = (originalIdealActionSheaf ι N).app W
        (sheafTensorSection
          (twistDown ι (SheafOfModules.unit X.ringCatSheaf)) N W z) := hLift.symm

end ArithCoh.DRR.Divisor
