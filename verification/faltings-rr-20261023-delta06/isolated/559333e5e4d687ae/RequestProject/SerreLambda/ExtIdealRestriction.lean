module

public import RequestProject.RelativeCanonical.IdealSections

/-! Naturality of the actual ideal-section comparison under open restriction.
The comparison is fixed by the genuine sheaf kernel inclusion. No affine or
quasicoherence hypothesis is required for this first geometric square. -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace ArithCoh.SerreLambda
open ArithCoh.RelativeCanonical

universe u
variable {X Y : Scheme.{u}} (i : X ⟶ Y)

/-- The affine-coordinate kernel identification commutes with the actual
ideal inclusion, already on every open. -/
theorem idealSectionsIso_hom_inclusion (U : Y.Opens) :
    (idealSectionsIso i U).hom ≫
        ModuleCat.ofHom (RingHom.ker (i.app U).hom).subtype =
      (SheafOfModules.evaluation Y.ringCatSheaf (op U)).map (immersionIdealInclusion i) := by
  dsimp only [idealSectionsIso, Iso.trans_hom]
  rw [Category.assoc]
  erw [ModuleCat.kernelIsoKer_hom_ker_subtype]
  rw [PreservesKernel.iso_hom, kernelComparison_comp_ι]
  rfl

/-- The underlying coordinate is precisely the actual ideal inclusion. -/
theorem idealSectionsIso_val (U : Y.Opens) (x : Γ(immersionIdealSheaf i, U)) :
    ((idealSectionsIso i U).hom x).val = (immersionIdealInclusion i).val.app (op U) x :=
by
  simpa only [ModuleCat.comp_apply] using
    (DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp (idealSectionsIso_hom_inclusion i U)) x)

/-- The actual ideal-section isomorphism intertwines actual open restriction
with restriction of the underlying ambient ring element. -/
theorem idealSectionsIso_restriction {U V : Y.Opens} (h : V ≤ U)
    (x : Γ(immersionIdealSheaf i, U)) :
    ((idealSectionsIso i V).hom
        ((immersionIdealSheaf i).presheaf.map (homOfLE h).op x)).val =
      Y.presheaf.map (homOfLE h).op (((idealSectionsIso i U).hom x).val) := by
  rw [idealSectionsIso_val, idealSectionsIso_val]
  exact PresheafOfModules.naturality_apply (immersionIdealInclusion i).val (homOfLE h).op x

/-- The same square on a genuine chart-kernel element, using the inverse
of the actual section comparison. -/
theorem idealSectionsIso_restriction_inv {U V : Y.Opens} (h : V ≤ U)
    (x : RingHom.ker (i.app U).hom) :
    ((idealSectionsIso i V).hom
        ((immersionIdealSheaf i).presheaf.map (homOfLE h).op
          ((idealSectionsIso i U).inv x))).val =
      Y.presheaf.map (homOfLE h).op x.val := by
  rw [idealSectionsIso_restriction, Iso.inv_hom_id_apply]

end ArithCoh.SerreLambda
