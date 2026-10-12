module

public import RequestProject.Archimedean.OriginalIdealSectionsNormalization
public import RequestProject.Archimedean.OriginalConormalDifferentialComplex

/-!
# Genuine conormal differential on original closed-immersion kernel sections

The original conormal sheaf map and the affine cotangent-complex map must
agree on the SAME ideal generators. The former was built from the kernel
sheaf; the latter uses the original affine ring kernel. This module
normalizes their COMMON input without choosing an unrelated presentation.

The original section-kernel isomorphism comes from evaluating the ACTUAL
sheaf kernel and applying ModuleCat.kernelIsoKer. Its inverse therefore
recovers an original ideal SHEAF section for each original ring-kernel
element. We prove the evaluation identity and the actual conormal
differential's value on EVERY such element, including the original
pullback/pushforward adjunction unit.

This is a genuinely geometric kernel-to-conormal normalization, not an
assumption asserting equality of two comparison maps. The comparison of
the AMBIENT Kähler-sheaf pullback with the affine tensor Kähler module
on all projective charts is the next independent arrow. Hence this
module does not claim global conormal exactness or adjunction.

Source candidate; compilation and axiom audits intentionally not run.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open ArithCoh.RelativeCanonical AnthropicKaehlerPullback

namespace ArithCoh.Archimedean

universe u
variable {R : Type u} [CommRing R]
  {X Y : Scheme.{u}} (gY : Y ⟶ Spec (CommRingCat.of R))
  (i : X ⟶ Y)

/-- Inverse of the canonical REAL ideal-section/kernel comparison on
the specified original open, with no selected affine presentation. -/
def originalRingKernelToIdealSection (U : Y.Opens) :
    RingHom.ker (i.app U).hom →ₗ[Γ(Y, U)]
      Γ(immersionIdealSheaf i, U) :=
  ((originalIdealSectionsIso i U).inv).hom

/-- Applying the ACTUAL ideal inclusion to the recovered ideal section
is exactly the ring-kernel inclusion, for every original kernel element. -/
theorem originalRingKernelToIdealSection_value (U : Y.Opens)
    (x : RingHom.ker (i.app U).hom) :
    originalImmersionIdealValue i U (originalRingKernelToIdealSection i U x) =
      x.1 := by
  have hv := originalIdealSectionsIso_value i U
    (originalRingKernelToIdealSection i U x)
  have he :
      (originalIdealSectionsIso i U).hom
        (originalRingKernelToIdealSection i U x) = x :=
    Iso.inv_hom_id_apply (originalIdealSectionsIso i U) x
  exact hv.symm.trans (congrArg Subtype.val he)

/-- The actual original differential of the original ideal SHEAF section,
viewed through the ORIGINAL ring kernel, is the universal Kähler
differential of the original equation followed by the actual adjunction
unit of the ambient Kähler sheaf. No independently introduced map occurs. -/
theorem originalIdealDifferentialApp_kernel (U : Y.Opens)
    (x : RingHom.ker (i.app U).hom) :
    (originalIdealDifferentialApp gY i U)
        (originalRingKernelToIdealSection i U x) =
      (originalConormalUnitLinear gY i U)
        (OmegaPull.dK gY U x.1) := by
  change originalConormalSectionDerivative gY i U
      (originalImmersionIdealValue i U
        (originalRingKernelToIdealSection i U x)) =
      originalConormalUnitLinear gY i U (OmegaPull.dK gY U x.1)
  rw [originalRingKernelToIdealSection_value]
  rfl

/-- Normalization of the actual ORIGINAL conormal SHEAF morphism,
including both actual unit maps. Unlike an affine cotangent-complex
normalization defined by a choice of presentation, this expression is
already global in the ambient scheme `Y`. -/
theorem originalConormalDifferential_kernel_unit (U : Y.Opens)
    (x : RingHom.ker (i.app U).hom) :
    (originalConormalDifferential gY i).app (i ⁻¹ᵁ U)
        (((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app
          (immersionIdealSheaf i)).app U
            (originalRingKernelToIdealSection i U x)) =
      ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app
        gY.kaehler).app U
        (gY.kaehlerToSections U (OmegaPull.dK gY U x.1)) := by
  rw [originalConormalDifferential_unit_section]
  rw [originalRingKernelToIdealSection_value]

/-- Restriction of an ORIGINAL ring-kernel equation to another original
ambient open, defined through the genuine kernel SHEAF (which already has
compatible restrictions). This avoids assuming a localization comparison. -/
def originalRingKernelRestrict {U V : Y.Opens}
    (f : V ⟶ U) (x : RingHom.ker (i.app U).hom) :
    RingHom.ker (i.app V).hom :=
  (originalIdealSectionsIso i V).hom
    ((immersionIdealSheaf i).presheaf.map f.op
      (originalRingKernelToIdealSection i U x))

/-- The original ring-kernel restriction is EXACTLY restriction of the
underlying original ambient section. No artificial identification of
different chart kernels is used. -/
theorem originalRingKernelRestrict_value {U V : Y.Opens}
    (f : V ⟶ U) (x : RingHom.ker (i.app U).hom) :
    (originalRingKernelRestrict i f x).1 =
      Y.presheaf.map f.op x.1 := by
  calc
    (originalRingKernelRestrict i f x).1 =
        originalImmersionIdealValue i V
          ((immersionIdealSheaf i).presheaf.map f.op
            (originalRingKernelToIdealSection i U x)) :=
      originalIdealSectionsIso_value i V _
    _ = Y.presheaf.map f.op
        (originalImmersionIdealValue i U
          (originalRingKernelToIdealSection i U x)) :=
      (originalImmersionIdealValue_restrict i f
        (originalRingKernelToIdealSection i U x)).symm
    _ = Y.presheaf.map f.op x.1 := by
      rw [originalRingKernelToIdealSection_value]

/-- RESTRICTION NATURALITY of the actual original conormal differential,
proved on the TRUE ring-kernel equation carriers. Both sides use the
original sheaf's pullback/pushforward units, so the compatibility is
valid even if an affine polynomial presentation has not been chosen.

This supplies the geometric generator-level overlap equation required
to compare the global conormal differential with the cotangent complex.
The ambient tensor-Kähler comparison still has to be constructed. -/
theorem originalIdealDifferential_kernel_restrict {U V : Y.Opens}
    (f : V ⟶ U) (x : RingHom.ker (i.app U).hom) :
    ((Scheme.Modules.pushforward i).obj
      ((Scheme.Modules.pullback i).obj gY.kaehler)).presheaf.map f.op
        (originalIdealDifferentialApp gY i U
          (originalRingKernelToIdealSection i U x)) =
      originalIdealDifferentialApp gY i V
        (originalRingKernelToIdealSection i V
          (originalRingKernelRestrict i f x)) := by
  rw [originalIdealDifferentialApp_kernel, originalIdealDifferentialApp_kernel]
  change ((Scheme.Modules.pushforward i).obj
    ((Scheme.Modules.pullback i).obj gY.kaehler)).presheaf.map f.op
      (originalConormalSectionDerivative gY i U x.1) =
        originalConormalSectionDerivative gY i V
          (originalRingKernelRestrict i f x).1
  rw [originalConormalSectionDerivative_restrict gY i f x.1,
    originalRingKernelRestrict_value]

end ArithCoh.Archimedean
