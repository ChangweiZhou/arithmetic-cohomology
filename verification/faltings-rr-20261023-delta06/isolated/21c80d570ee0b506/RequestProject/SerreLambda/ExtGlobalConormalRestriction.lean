module

public import RequestProject.SerreLambda.ExtIdealBaseChange

/-! The actual conormal class section comes from the original pullback unit
I → i_*i^*I. Its restriction square is a square of the existing sheaf map,
before imposing affine coordinates or choosing an equation basis. -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace ArithCoh.SerreLambda
open ArithCoh.RelativeCanonical

universe u
variable {X Y : Scheme.{u}} (i : X ⟶ Y)

/-- The actual pullback unit sends a genuine kernel section to a section
of the existing global conormal sheaf on the inverse-image open. -/
def immersionConormalClassSection (U : Y.Opens)
    (x : RingHom.ker (i.app U).hom) : Γ(immersionConormalSheaf i, i ⁻¹ᵁ U) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app
    (immersionIdealSheaf i)).app U ((idealSectionsIso i U).inv x)

/-- Naturality of that actual sheaf unit gives restriction of every class
section, with the literal ambient kernel restriction as its input map. -/
theorem immersionConormalClassSection_restriction {U V : Y.Opens}
    (h : V ≤ U) (x : RingHom.ker (i.app U).hom) :
    immersionConormalClassSection i V (idealKernelCoeffMap i h x) =
      (immersionConormalSheaf i).presheaf.map
        (homOfLE (i.preimage_mono h)).op (immersionConormalClassSection i U x) := by
  let η := (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app
    (immersionIdealSheaf i)
  have hx : (idealSectionsIso i V).inv (idealKernelCoeffMap i h x) =
      (immersionIdealSheaf i).presheaf.map (homOfLE h).op
        ((idealSectionsIso i U).inv x) := by
    apply (idealSectionsIso i V).toLinearEquiv.injective
    change (idealSectionsIso i V).hom
        ((idealSectionsIso i V).inv (idealKernelCoeffMap i h x)) =
      (idealSectionsIso i V).hom
        ((immersionIdealSheaf i).presheaf.map (homOfLE h).op
          ((idealSectionsIso i U).inv x))
    rw [Iso.inv_hom_id_apply]
    apply Subtype.ext
    exact (idealSectionsIso_restriction_inv i h x).symm
  change η.app V ((idealSectionsIso i V).inv (idealKernelCoeffMap i h x)) = _
  rw [hx]
  exact PresheafOfModules.naturality_apply η.val (homOfLE h).op
    ((idealSectionsIso i U).inv x)

end ArithCoh.SerreLambda
