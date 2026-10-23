module

public import RequestProject.Faltings.Calculus.AffineClosedPullbackKernel
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-! The original closed-pullback section kernel on a genuine affine
neighborhood, and the resulting actual ideal-sheaf comap formula. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace ArithCoh.Faltings.Calculus

/-- The true closed-pullback kernel on an actual affine neighborhood of
an arbitrary base scheme. The section maps are the original scheme maps. -/
theorem closedPullback_app_kernel_on_affineOpen
    {X Y S T : Scheme} {f : T ⟶ S} [IsClosedImmersion f]
    {g : Y ⟶ X} {iX : X ⟶ S} [IsAffineHom iX] {iY : Y ⟶ T}
    (H : IsPullback g iY iX f) (U : S.Opens) (hU : IsAffineOpen U) :
    RingHom.ker (g.app (iX ⁻¹ᵁ U)).hom =
      (RingHom.ker (f.app U).hom).map (iX.app U).hom := by
  have heq : g ⁻¹ᵁ (iX ⁻¹ᵁ U) = iY ⁻¹ᵁ (f ⁻¹ᵁ U) :=
    congrArg (fun φ : Y ⟶ S => φ ⁻¹ᵁ U) H.w
  have hY : g ⁻¹ᵁ (iX ⁻¹ᵁ U) =
      g ⁻¹ᵁ (iX ⁻¹ᵁ U) ⊓ iY ⁻¹ᵁ (f ⁻¹ᵁ U) :=
    (inf_eq_left.mpr heq.le).symm
  haveI := isIso_pushoutSection_of_isAffineOpen H
    (show f ⁻¹ᵁ U ≤ f ⁻¹ᵁ U from le_rfl)
    (show iX ⁻¹ᵁ U ≤ iX ⁻¹ᵁ U from le_rfl)
    hY hU (hU.preimage f) (hU.preimage iX)
  have Hs := (isIso_pushoutSection_iff H
    (show f ⁻¹ᵁ U ≤ f ⁻¹ᵁ U from le_rfl)
    (show iX ⁻¹ᵁ U ≤ iX ⁻¹ᵁ U from le_rfl) hY).mp inferInstance
  have hs : Function.Surjective (f.appLE U (f ⁻¹ᵁ U) le_rfl).hom := by
    simpa only [Scheme.Hom.appLE_eq_app] using f.app_surjective U hU
  have hk := ringPushout_kernel_of_surjective _ _ _ _ Hs hs
  simpa only [Scheme.Hom.appLE_eq_app] using hk

/-- Pulling back the original ideal sheaf extends its actual section
ideal on every affine preimage. No comap/stalk compatibility is assumed. -/
theorem idealSheaf_comap_ideal_on_affinePreimage
    {X Y : Scheme} (f : X ⟶ Y) [IsAffineHom f]
    (I : Y.IdealSheafData) (U : Y.Opens) (hU : IsAffineOpen U) :
    (I.comap f).ideal ⟨f ⁻¹ᵁ U, hU.preimage f⟩ =
      (I.ideal ⟨U, hU⟩).map (f.app U).hom := by
  change (pullback.fst f I.subschemeι).ker.ideal
      ⟨f ⁻¹ᵁ U, hU.preimage f⟩ = _
  rw [Scheme.Hom.ker_apply,
    closedPullback_app_kernel_on_affineOpen (IsPullback.of_hasPullback f I.subschemeι) U hU,
    I.ker_subschemeι_app ⟨U, hU⟩]

end ArithCoh.Faltings.Calculus


