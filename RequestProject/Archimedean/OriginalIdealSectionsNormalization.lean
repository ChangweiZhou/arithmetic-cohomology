import RequestProject.Archimedean.OriginalImmersionIdealSectionValues
import RequestProject.Archimedean.ActualAffineConormalSheaf

/-! The canonical kernel-section comparison preserves the literal original
structural section. This fixes its coefficient normalization for the actual
conormal differential. -/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open ArithCoh.RelativeCanonical
namespace ArithCoh.Archimedean
universe u
variable {X Y : Scheme.{u}} (i : X ⟶ Y)

theorem originalIdealSectionsIso_value (U : Y.Opens)
    (x : Γ(immersionIdealSheaf i, U)) :
    ((originalIdealSectionsIso i U).hom x : Γ(Y, U)) =
      originalImmersionIdealValue i U x := by
  let E := SheafOfModules.evaluation Y.ringCatSheaf (op U)
  have h : (originalIdealSectionsIso i U).hom ≫
      ModuleCat.ofHom (RingHom.ker (i.app U).hom).subtype =
        (immersionIdealInclusion i).val.app (op U) := by
    change ((PreservesKernel.iso E (structureSheafMap i)).hom ≫
      (ModuleCat.kernelIsoKer (E.map (structureSheafMap i))).hom) ≫
      ModuleCat.ofHom (LinearMap.ker (E.map (structureSheafMap i)).hom).subtype =
        E.map (kernel.ι (structureSheafMap i))
    rw [Category.assoc, ModuleCat.kernelIsoKer_hom_ker_subtype,
      PreservesKernel.iso_hom, kernelComparison_comp_ι]
  exact ConcreteCategory.congr_hom h x

end ArithCoh.Archimedean
