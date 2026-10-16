module

public import RequestProject.Faltings.Calculus.OriginalHorizontalVerticalLocalCore
public import RequestProject.DRR.Divisor.OriginalKernelTensorMultiplicationCore

/-! The actual full-fibre meeting ideal tensored with a line sheaf is the
literal restriction kernel. Its comparison carries the kernel inclusion to
native ideal multiplication, including the original pure-section formula.
The existing checked tensor comparison is reused without a new construction. -/

@[expose] public noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.DRR.Divisor ArithCoh.RelativeCanonical
open ArithCoh.SerreLambda
open scoped TensorProduct

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]

/-- The literal ideal-tensor comparison for the actual horizontal meeting
inside the full fibre. The target is the actual adjunction-unit kernel. -/
def originalHorizontalVerticalMeeting_idealTensorIso
    (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
    (v : Spec (CommRingCat.of (𝓞 K)))
    (L : (C.f.fiber v).Modules) (hL : LocallyRankOne L) :
    sheafTensor (immersionIdealSheaf
      (originalHorizontalVerticalMeetingToVerticalFibre C E v)) L ≅
      twistDown (originalHorizontalVerticalMeetingToVerticalFibre C E v) L :=
  twistDownIdealTensorIso
    (originalHorizontalVerticalMeetingToVerticalFibre C E v) L hL

/-- The existing original ideal action, transported by the canonical
unit-kernel/immersion-ideal comparison, with its native coefficient action. -/
def originalHorizontalVerticalMeeting_idealAction
    (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
    (v : Spec (CommRingCat.of (𝓞 K))) (L : (C.f.fiber v).Modules) :
    sheafTensor (immersionIdealSheaf
      (originalHorizontalVerticalMeetingToVerticalFibre C E v)) L ⟶ L :=
  (sheafTensorIso
    (twistDownUnitIso
      (originalHorizontalVerticalMeetingToVerticalFibre C E v)).symm
    (Iso.refl L)).hom ≫
    originalIdealActionSheaf
      (originalHorizontalVerticalMeetingToVerticalFibre C E v) L

/-- This is an equality of the actual module-sheaf maps: the tensor
comparison followed by restriction-kernel inclusion is ideal multiplication. -/
theorem originalHorizontalVerticalMeeting_idealTensorIso_comp_inclusion
    (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
    (v : Spec (CommRingCat.of (𝓞 K)))
    (L : (C.f.fiber v).Modules) (hL : LocallyRankOne L) :
    (originalHorizontalVerticalMeeting_idealTensorIso C E v L hL).hom ≫
        (insertionSequence
          (originalHorizontalVerticalMeetingToVerticalFibre C E v) L).f =
      originalHorizontalVerticalMeeting_idealAction C E v L := by
  let a := originalHorizontalVerticalMeetingToVerticalFibre C E v
  change
    ((sheafTensorIso (twistDownUnitIso a).symm (Iso.refl L)).hom ≫
      (twistDownTensorIso a L hL).hom) ≫ (insertionSequence a L).f =
    (sheafTensorIso (twistDownUnitIso a).symm (Iso.refl L)).hom ≫
      originalIdealActionSheaf a L
  rw [Category.assoc, twistDownTensorIso_comp_originalKernelInclusion]

private theorem meetingUnitIso_inv_comp_inclusion
    (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
    (v : Spec (CommRingCat.of (𝓞 K))) :
    (twistDownUnitIso
      (originalHorizontalVerticalMeetingToVerticalFibre C E v)).inv ≫
      kernel.ι ((Scheme.Modules.pullbackPushforwardAdjunction
        (originalHorizontalVerticalMeetingToVerticalFibre C E v)).unit.app
          (SheafOfModules.unit (C.f.fiber v).ringCatSheaf)) =
      immersionIdealInclusion
        (originalHorizontalVerticalMeetingToVerticalFibre C E v) := by
  simp [twistDownUnitIso, immersionIdealInclusion, Category.assoc, kernelCompMono]

/-- On every original pure section tensor, the action is multiplication by
the actual included ideal section. No global pure-tensor surjectivity is used. -/
theorem originalHorizontalVerticalMeeting_idealAction_tmul
    (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
    (v : Spec (CommRingCat.of (𝓞 K))) (L : (C.f.fiber v).Modules)
    (U : (C.f.fiber v).Opens)
    (i : Γ(immersionIdealSheaf
      (originalHorizontalVerticalMeetingToVerticalFibre C E v), U))
    (s : Γ(L, U)) :
    (originalHorizontalVerticalMeeting_idealAction C E v L).app U
      (sheafTensorSection (immersionIdealSheaf
        (originalHorizontalVerticalMeetingToVerticalFibre C E v)) L U
          (i ⊗ₜ[Γ(C.f.fiber v, U)] s)) =
      (show Γ(C.f.fiber v, U) from
        (immersionIdealInclusion
          (originalHorizontalVerticalMeetingToVerticalFibre C E v)).app U i) • s := by
  let a := originalHorizontalVerticalMeetingToVerticalFibre C E v
  change (originalIdealActionSheaf a L).app U
    ((sheafTensorMap (twistDownUnitIso a).inv (𝟙 L)).app U
      (sheafTensorSection (immersionIdealSheaf a) L U
        (i ⊗ₜ[Γ(C.f.fiber v, U)] s))) = _
  rw [sheafTensorSection_map]
  change (originalIdealActionSheaf a L).app U
    (sheafTensorSection (twistDown a (SheafOfModules.unit
      (C.f.fiber v).ringCatSheaf)) L U
        ((twistDownUnitIso a).inv.app U i ⊗ₜ[Γ(C.f.fiber v, U)] s)) = _
  rw [originalIdealActionSheaf_tmul]
  have h := congrArg (fun f => f.app U i)
    (meetingUnitIso_inv_comp_inclusion C E v)
  change (kernel.ι ((Scheme.Modules.pullbackPushforwardAdjunction a).unit.app
    (SheafOfModules.unit (C.f.fiber v).ringCatSheaf))).app U
      ((twistDownUnitIso a).inv.app U i) =
        (immersionIdealInclusion a).app U i at h
  exact congrArg (fun t : Γ(C.f.fiber v, U) => t • s) h

end ArithCoh.Faltings.Calculus
