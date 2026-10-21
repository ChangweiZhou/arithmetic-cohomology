module

/- Private bounded import/prefix compatibility cut of exact revision 868295142f2171d99ca747acc42b32e15d655e9b. Existing declaration bodies are unchanged. SOURCE ONLY until a source-bound receipt records acceptance. -/

public import RequestProject.RelativeCanonical.ConormalSheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Mathlib.Algebra.Category.ModuleCat.Kernels
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.Algebra.Module.FinitePresentation

/-! Literal sections of the existing immersion ideal sheaf, retaining its inclusion.
This comparison uses evaluation of the categorical kernel; quasicoherence and
spreading remain separate and reuse accepted donors. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
namespace ArithCoh.Faltings.Calculus
open ArithCoh.RelativeCanonical
variable {X Y : Scheme.{0}} (i : X ⟶ Y) (U : Y.Opens)

/-- The existing sheaf kernel's sections are precisely the native ring-map kernel. -/
def immersionIdealSectionsIso :
    (SheafOfModules.evaluation Y.ringCatSheaf (op U)).obj (immersionIdealSheaf i) ≅
      ModuleCat.of Γ(Y,U) (RingHom.ker (i.app U).hom) := by
  let E := SheafOfModules.evaluation Y.ringCatSheaf (op U)
  change E.obj (kernel (structureSheafMap i)) ≅
    ModuleCat.of _ (LinearMap.ker (E.map (structureSheafMap i)).hom)
  exact PreservesKernel.iso E (structureSheafMap i) ≪≫
    ModuleCat.kernelIsoKer (E.map (structureSheafMap i))

/-- The comparison preserves the literal original ideal inclusion, not only the objects. -/
theorem immersionIdealSectionsIso_inv_inclusion :
    (immersionIdealSectionsIso i U).inv ≫
      (SheafOfModules.evaluation Y.ringCatSheaf (op U)).map (immersionIdealInclusion i) =
    ModuleCat.ofHom (RingHom.ker (i.app U).hom).subtype := by
  simp [immersionIdealSectionsIso, immersionIdealInclusion, Category.assoc]
  rfl

/-- On a Noetherian affine chart the actual ideal section module is finitely presented. -/
theorem immersionIdealSections_finitePresentation [IsLocallyNoetherian Y]
    (hU : IsAffineOpen U) : Module.FinitePresentation Γ(Y,U) Γ(immersionIdealSheaf i,U) := by
  letI := IsLocallyNoetherian.component_noetherian (X := Y) ⟨U,hU⟩
  letI : Module.Finite Γ(Y,U) (RingHom.ker (i.app U).hom) := inferInstance
  letI : Module.FinitePresentation Γ(Y,U) (RingHom.ker (i.app U).hom) :=
    Module.finitePresentation_of_finite Γ(Y,U) (RingHom.ker (i.app U).hom)
  exact Module.FinitePresentation.of_equiv
    (immersionIdealSectionsIso i U).symm.toLinearEquiv
end ArithCoh.Faltings.Calculus
