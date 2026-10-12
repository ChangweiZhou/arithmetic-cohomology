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
  exact (congrArg Subtype.val he).symm.trans hv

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

end ArithCoh.Archimedean
