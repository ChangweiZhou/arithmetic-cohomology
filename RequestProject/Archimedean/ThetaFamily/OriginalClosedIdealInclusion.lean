import RequestProject.Archimedean.OriginalClosedImmersionIdealComparison

/-! The canonical comparison of the two actual closed-immersion ideal
modules preserves their original inclusions. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ArithCoh.RelativeCanonical
namespace ArithCoh.Archimedean.ThetaFamily

/-- The existing kernel comparison carries the literal inclusion of the
ideal-data module to the literal immersion-kernel inclusion. -/
theorem originalClosedIdealIso_inclusion {X Y : Scheme.{0}}
    (f : X ⟶ Y) [IsClosedImmersion f] :
    (originalClosedImmersion_idealModulesIso f).hom ≫ f.ker.toModulesι =
      immersionIdealInclusion f := by
  change (originalClosedImmersion_idealModulesIso f).hom ≫
    kernel.ι (structureSheafMap f.imageι) = kernel.ι (structureSheafMap f)
  simp only [originalClosedImmersion_idealModulesIso, id_eq, Iso.trans_hom,
    Category.assoc, kernelCompMono_hom, kernel.lift_ι, kernel.congr_hom]

theorem originalClosedIdealIso_inv_inclusion {X Y : Scheme.{0}}
    (f : X ⟶ Y) [IsClosedImmersion f] :
    (originalClosedImmersion_idealModulesIso f).inv ≫ immersionIdealInclusion f =
      f.ker.toModulesι := by
  rw [← originalClosedIdealIso_inclusion f, ← Category.assoc,
    Iso.inv_hom_id, Category.id_comp]

end ArithCoh.Archimedean.ThetaFamily
