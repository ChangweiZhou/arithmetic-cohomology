import RequestProject.Archimedean.OriginalConormalDifferential
import RequestProject.Archimedean.OriginalIdealSectionsNormalization

/-! The actual global conormal differential on the canonical section attached
to an element of the original structural kernel. No coordinate identification
or differential compatibility is assumed. -/

noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
open ArithCoh.RelativeCanonical AnthropicKaehlerPullback
namespace ArithCoh.Archimedean
universe u
variable {A : Type u} [CommRing A] {X Y : Scheme.{u}}
  (gY : Y ⟶ Spec (CommRingCat.of A)) (i : X ⟶ Y)

theorem originalIdealSectionsIso_inv_value (U : Y.Opens)
    (a : RingHom.ker (i.app U).hom) :
    originalImmersionIdealValue i U ((originalIdealSectionsIso i U).inv a) =
      (a : Γ(Y, U)) := by
  have h := originalIdealSectionsIso_value i U ((originalIdealSectionsIso i U).inv a)
  have he : (originalIdealSectionsIso i U).hom
      ((originalIdealSectionsIso i U).inv a) = a :=
    ConcreteCategory.congr_hom (originalIdealSectionsIso i U).inv_hom_id a
  rw [he] at h
  exact h.symm

theorem originalConormalDifferential_unit_kernel (U : Y.Opens)
    (a : RingHom.ker (i.app U).hom) :
    (originalConormalDifferential gY i).app (i ⁻¹ᵁ U)
      (((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app
        (immersionIdealSheaf i)).app U ((originalIdealSectionsIso i U).inv a)) =
      ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app gY.kaehler).app U
        (gY.kaehlerToSections U (OmegaPull.dK gY U (a : Γ(Y, U)))) := by
  rw [originalConormalDifferential_unit_section, originalIdealSectionsIso_inv_value]

end ArithCoh.Archimedean
