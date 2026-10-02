module
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree

/-!
# The actual conormal sheaf of a scheme morphism

For a closed immersion i, take the kernel ideal of O_Y → i_*O_X and pull it
back to X. This is the standard actual module-sheaf construction; its local
identification with I/I² is a separate comparison theorem, not a structure field.
-/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace ArithCoh.RelativeCanonical
universe u
variable {X Y : Scheme.{u}} (i : X ⟶ Y)

/-- The actual morphism of O_Y-modules induced by the scheme morphism. -/
def structureSheafMap :
    SheafOfModules.unit Y.ringCatSheaf ⟶
      (Scheme.Modules.pushforward i).obj (SheafOfModules.unit X.ringCatSheaf) :=
  SheafOfModules.unitToPushforwardObjUnit i.toRingCatSheafHom

/-- The actual sheaf kernel, constructed in the abelian category of modules. -/
def immersionIdealSheaf : Y.Modules := kernel (structureSheafMap i)

/-- The actual conormal module sheaf on the source, defined as i*I. -/
def immersionConormalSheaf : X.Modules :=
  (Scheme.Modules.pullback i).obj (immersionIdealSheaf i)

/-- The ideal inclusion is an actual monomorphism of sheaves. -/
def immersionIdealInclusion : immersionIdealSheaf i ⟶ SheafOfModules.unit Y.ringCatSheaf :=
  kernel.ι (structureSheafMap i)

instance immersionIdealInclusion_mono : Mono (immersionIdealInclusion i) :=
  inferInstanceAs (Mono (kernel.ι (structureSheafMap i)))

@[simp] theorem immersionIdealInclusion_comp :
    immersionIdealInclusion i ≫ structureSheafMap i = 0 :=
  kernel.condition _

end ArithCoh.RelativeCanonical
