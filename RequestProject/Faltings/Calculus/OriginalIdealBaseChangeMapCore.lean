module

public import RequestProject.Faltings.Calculus.OriginalHorizontalMeetingAffineKernelCore
public import RequestProject.RelativeCanonical.OriginalRelativeConormalFramesCore
public import RequestProject.RelativeCanonical.ConormalSheaf
public import RequestProject.RelativeCanonical.PullbackUnit
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Inclusion-normalized base-change map of immersion ideals
A canonical inclusion-normalized map for any commutative square, constructed
from the genuine sheaf kernel and pullback/pushforward adjunction.
No local-isomorphism, flatness, or desired-global-isomorphism assumption occurs.
The final IsIso assertion is deliberately not claimed here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.DRR.Divisor ArithCoh.RelativeCanonical
open Opposite
open scoped TensorProduct

namespace ArithCoh.Faltings.Calculus.OriginalIdealBaseChangeMapCore

private theorem structureSheafMap_comp
    {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    structureSheafMap (f ≫ g) =
      structureSheafMap g ≫ (Scheme.Modules.pushforward g).map (structureSheafMap f) ≫
        (Scheme.Modules.pushforwardComp f g).hom.app
          (SheafOfModules.unit X.ringCatSheaf) := by
  apply Scheme.Modules.hom_ext
  intro U
  ext s
  rfl

private theorem structureSheafMap_congr
    {X Y : Scheme.{0}} {f g : X ⟶ Y} (h : f = g) :
    structureSheafMap f ≫ (Scheme.Modules.pushforwardCongr h).hom.app
      (SheafOfModules.unit X.ringCatSheaf) = structureSheafMap g := by
  subst g
  apply Scheme.Modules.hom_ext
  intro U
  change Scheme.Modules.Hom.app (structureSheafMap f) U ≫
      (Scheme.Modules.presheaf (SheafOfModules.unit X.ringCatSheaf)).map
        (𝟙 (op (f ⁻¹ᵁ U))) =
    Scheme.Modules.Hom.app (structureSheafMap f) U
  have hid :=
    (Scheme.Modules.presheaf (SheafOfModules.unit X.ringCatSheaf)).map_id
      (op (f ⁻¹ᵁ U))
  exact (congrArg (fun a => Scheme.Modules.Hom.app (structureSheafMap f) U ≫ a) hid).trans
    (Category.comp_id (Scheme.Modules.Hom.app (structureSheafMap f) U))

private theorem idealSectionsIso_inv_inclusion
    {X Y : Scheme.{0}} (i : X ⟶ Y) (U : Y.Opens) :
    (idealSectionsIso i U).inv ≫
      (SheafOfModules.evaluation Y.ringCatSheaf (op U)).map (immersionIdealInclusion i) =
      ModuleCat.ofHom (RingHom.ker (i.app U).hom).subtype := by
  simp only [idealSectionsIso, Iso.trans_inv, immersionIdealInclusion, Category.assoc,
    PreservesKernel.iso_inv_ι, ModuleCat.kernelIsoKer_inv_kernel_ι]
  rfl

private theorem idealSectionsIso_hom_inclusion
    {X Y : Scheme.{0}} (i : X ⟶ Y) (U : Y.Opens) :
    (idealSectionsIso i U).hom ≫
      ModuleCat.ofHom (RingHom.ker (i.app U).hom).subtype =
      (SheafOfModules.evaluation Y.ringCatSheaf (op U)).map (immersionIdealInclusion i) := by
  apply (cancel_epi (idealSectionsIso i U).inv).mp
  rw [Iso.inv_hom_id_assoc, idealSectionsIso_inv_inclusion]

section Square

variable {W D Y X : Scheme.{0}}
  (k : W ⟶ D) (m : W ⟶ Y) (i : D ⟶ X) (j : Y ⟶ X)
  (hw : k ≫ i = m ≫ j)

/-- The actual square induces this map of pushed-forward structure modules. -/
private def squareTargetMap :
    (Scheme.Modules.pushforward i).obj (SheafOfModules.unit D.ringCatSheaf) ⟶
      (Scheme.Modules.pushforward j).obj
        ((Scheme.Modules.pushforward m).obj (SheafOfModules.unit W.ringCatSheaf)) :=
  (Scheme.Modules.pushforward i).map (structureSheafMap k) ≫
    (Scheme.Modules.pushforwardComp k i).hom.app (SheafOfModules.unit W.ringCatSheaf) ≫
    (Scheme.Modules.pushforwardCongr hw).hom.app (SheafOfModules.unit W.ringCatSheaf) ≫
    (Scheme.Modules.pushforwardComp m j).inv.app (SheafOfModules.unit W.ringCatSheaf)

private theorem squareTargetMap_comm :
    structureSheafMap i ≫ squareTargetMap k m i j hw =
      structureSheafMap j ≫ (Scheme.Modules.pushforward j).map (structureSheafMap m) := by
  calc
    _ = (structureSheafMap i ≫ (Scheme.Modules.pushforward i).map (structureSheafMap k) ≫
        (Scheme.Modules.pushforwardComp k i).hom.app
          (SheafOfModules.unit W.ringCatSheaf)) ≫
        (Scheme.Modules.pushforwardCongr hw).hom.app (SheafOfModules.unit W.ringCatSheaf) ≫
        (Scheme.Modules.pushforwardComp m j).inv.app
          (SheafOfModules.unit W.ringCatSheaf) := by
      simp only [squareTargetMap, Category.assoc]
    _ = structureSheafMap (k ≫ i) ≫
        (Scheme.Modules.pushforwardCongr hw).hom.app (SheafOfModules.unit W.ringCatSheaf) ≫
        (Scheme.Modules.pushforwardComp m j).inv.app
          (SheafOfModules.unit W.ringCatSheaf) := by rw [← structureSheafMap_comp]
    _ = structureSheafMap (m ≫ j) ≫
        (Scheme.Modules.pushforwardComp m j).inv.app
          (SheafOfModules.unit W.ringCatSheaf) := by
      rw [← Category.assoc, structureSheafMap_congr hw]
    _ = _ := by
      rw [structureSheafMap_comp]
      simp only [Category.assoc, Iso.hom_inv_id_app]
      exact congrArg (fun a => structureSheafMap j ≫ a)
        (Category.comp_id ((Scheme.Modules.pushforward j).map (structureSheafMap m)))

include hw

private theorem squareIdeal_zero :
    (immersionIdealInclusion i ≫ structureSheafMap j) ≫
      (Scheme.Modules.pushforward j).map (structureSheafMap m) = 0 := by
  rw [Category.assoc, ← squareTargetMap_comm k m i j hw,
    ← Category.assoc, immersionIdealInclusion_comp, zero_comp]

/-- The adjoint-side canonical ideal map, before taking pullback. -/
def idealSquarePushforwardMap :
    immersionIdealSheaf i ⟶
      (Scheme.Modules.pushforward j).obj (immersionIdealSheaf m) :=
  kernel.lift ((Scheme.Modules.pushforward j).map (structureSheafMap m))
      (immersionIdealInclusion i ≫ structureSheafMap j)
      (private_decl% squareIdeal_zero k m i j hw) ≫
    (PreservesKernel.iso (Scheme.Modules.pushforward j) (structureSheafMap m)).inv

@[reassoc]
theorem idealSquarePushforwardMap_comp_inclusion :
    idealSquarePushforwardMap k m i j hw ≫
      (Scheme.Modules.pushforward j).map (immersionIdealInclusion m) =
        immersionIdealInclusion i ≫ structureSheafMap j := by
  simp only [idealSquarePushforwardMap, immersionIdealInclusion, Category.assoc,
    PreservesKernel.iso_inv_ι, kernel.lift_ι]

/-- The canonical adjoint-side map retains the original ring map on the
original native kernels, rather than introducing arbitrary local coordinates. -/
theorem idealSquarePushforwardMap_native_sections
    (U : X.Opens) (x : RingHom.ker (i.app U).hom) :
    ((idealSectionsIso m (j ⁻¹ᵁ U)).hom
      ((idealSquarePushforwardMap k m i j hw).app U ((idealSectionsIso i U).inv x)) :
        Γ(Y, j ⁻¹ᵁ U)) = (j.app U).hom x := by
  have hleft := congrArg (fun a => a
    ((idealSquarePushforwardMap k m i j hw).app U ((idealSectionsIso i U).inv x)))
      (idealSectionsIso_hom_inclusion m (j ⁻¹ᵁ U))
  have hright := congrArg (fun a => a x) (idealSectionsIso_inv_inclusion i U)
  have hmap := congrArg (fun a => a.app U ((idealSectionsIso i U).inv x))
    (idealSquarePushforwardMap_comp_inclusion k m i j hw)
  change ((idealSectionsIso m (j ⁻¹ᵁ U)).hom
    ((idealSquarePushforwardMap k m i j hw).app U ((idealSectionsIso i U).inv x)) :
      Γ(Y, j ⁻¹ᵁ U)) =
    (immersionIdealInclusion m).app (j ⁻¹ᵁ U)
      ((idealSquarePushforwardMap k m i j hw).app U ((idealSectionsIso i U).inv x)) at hleft
  change (immersionIdealInclusion i).app U ((idealSectionsIso i U).inv x) =
    (x : Γ(X, U)) at hright
  change (immersionIdealInclusion m).app (j ⁻¹ᵁ U)
      ((idealSquarePushforwardMap k m i j hw).app U ((idealSectionsIso i U).inv x)) =
    (j.app U).hom ((immersionIdealInclusion i).app U ((idealSectionsIso i U).inv x)) at hmap
  rw [hleft, hmap, hright]

/-- The actual global base-change ideal map, obtained without local choices. -/
def idealSquarePullbackMap :
    (Scheme.Modules.pullback j).obj (immersionIdealSheaf i) ⟶ immersionIdealSheaf m :=
  ((Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv _ _).symm
    (idealSquarePushforwardMap k m i j hw)

/-- Inclusion normalization is a theorem of the canonical global map itself. -/
@[reassoc]
theorem idealSquarePullbackMap_comp_inclusion :
    idealSquarePullbackMap k m i j hw ≫ immersionIdealInclusion m =
      (Scheme.Modules.pullback j).map (immersionIdealInclusion i) ≫
        (pullbackUnitIso j).hom := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_right]
  simp only [idealSquarePullbackMap, Equiv.apply_symm_apply,
    idealSquarePushforwardMap_comp_inclusion]
  rw [Adjunction.homEquiv_naturality_left]
  change immersionIdealInclusion i ≫ structureSheafMap j =
    immersionIdealInclusion i ≫
      (SheafOfModules.pullbackPushforwardAdjunction j.toRingCatSheafHom).homEquiv _ _
        (SheafOfModules.pullbackObjUnitToUnit j.toRingCatSheafHom)
  rw [SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit]
  rfl

/-- The inclusion normalization uniquely determines the canonical map. -/
theorem idealSquarePullbackMap_unique
    (a : (Scheme.Modules.pullback j).obj (immersionIdealSheaf i) ⟶ immersionIdealSheaf m)
    (ha : a ≫ immersionIdealInclusion m =
      (Scheme.Modules.pullback j).map (immersionIdealInclusion i) ≫
        (pullbackUnitIso j).hom) :
    a = idealSquarePullbackMap k m i j hw := by
  apply (cancel_mono (immersionIdealInclusion m)).mp
  exact ha.trans (idealSquarePullbackMap_comp_inclusion k m i j hw).symm

end Square

variable {K : Type} [Field K] [NumberField K]

/-- Specialization to the original meeting and original full vertical fibre. -/
def originalHorizontalVerticalMeeting_idealPullbackMap
    (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
    (v : Spec (CommRingCat.of (𝓞 K))) :
    (Scheme.Modules.pullback (C.f.fiberι v)).obj (immersionIdealSheaf E.ι) ⟶
      immersionIdealSheaf (originalHorizontalVerticalMeetingToVerticalFibre C E v) :=
  idealSquarePullbackMap ((originalHorizontalCartierToBase C E).fiberι v)
    (originalHorizontalVerticalMeetingToVerticalFibre C E v) E.ι (C.f.fiberι v)
    (originalHorizontalVerticalMeeting_isPullback C E v).w

@[reassoc]
theorem originalHorizontalVerticalMeeting_idealPullbackMap_comp_inclusion
    (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
    (v : Spec (CommRingCat.of (𝓞 K))) :
    originalHorizontalVerticalMeeting_idealPullbackMap C E v ≫
      immersionIdealInclusion (originalHorizontalVerticalMeetingToVerticalFibre C E v) =
    (Scheme.Modules.pullback (C.f.fiberι v)).map (immersionIdealInclusion E.ι) ≫
      (pullbackUnitIso (C.f.fiberι v)).hom :=
  idealSquarePullbackMap_comp_inclusion _ _ _ _ _

/-- The canonical global map's adjoint agrees on one-tensors with the already
checked native affine kernel comparison. The remaining compatibility is the
transport from these adjoint-side coordinates to the restricted pullback sheaf. -/
theorem originalMeeting_adjoint_native_one_tmul
    (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
    (v : Spec (CommRingCat.of (𝓞 K))) (U : C.X.Opens) (hU : IsAffineOpen U) :
    let j := C.f.fiberι v
    let m := originalHorizontalVerticalMeetingToVerticalFibre C E v
    let k := (originalHorizontalCartierToBase C E).fiberι v
    let hw := (originalHorizontalVerticalMeeting_isPullback C E v).w
    let S := Γ(C.X, U)
    let B := Γ(C.f.fiber v, j ⁻¹ᵁ U)
    letI : Algebra S B := (j.app U).hom.toAlgebra
    ∀ x : RingHom.ker (E.ι.app U).hom,
      (originalHorizontalVerticalMeeting_affineKernelTensorEquiv C E v U hU).symm
        ((1 : B) ⊗ₜ[S] x) =
      (idealSectionsIso m (j ⁻¹ᵁ U)).hom
        ((idealSquarePushforwardMap k m E.ι j hw).app U ((idealSectionsIso E.ι U).inv x)) := by
  dsimp only
  intro x
  apply Subtype.ext
  rw [originalHorizontalVerticalMeeting_affineKernelTensorEquiv_symm_tmul,
    idealSquarePushforwardMap_native_sections, one_mul]

end ArithCoh.Faltings.Calculus.OriginalIdealBaseChangeMapCore
