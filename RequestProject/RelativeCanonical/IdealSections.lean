module
public import RequestProject.RelativeCanonical.ConormalSheaf
public import Mathlib.Algebra.Category.ModuleCat.Kernels
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits

/-! The sections of the actual kernel ideal sheaf are the kernel ideal of the
actual structure-sheaf map. The comparison is induced by preservation of kernels. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
namespace ArithCoh.RelativeCanonical
universe u
variable {X Y : Scheme.{u}} (i : X ⟶ Y)

/-- Actual sections of the ideal sheaf agree linearly with the actual chart kernel. -/
def idealSectionsIso (U : Y.Opens) :
    ModuleCat.of Γ(Y, U) Γ(immersionIdealSheaf i, U) ≅
      ModuleCat.of Γ(Y, U) (RingHom.ker (i.app U).hom) :=
  PreservesKernel.iso (SheafOfModules.evaluation Y.ringCatSheaf (op U)) (structureSheafMap i) ≪≫
    ModuleCat.kernelIsoKer ((SheafOfModules.evaluation Y.ringCatSheaf (op U)).map
      (structureSheafMap i))

end ArithCoh.RelativeCanonical
