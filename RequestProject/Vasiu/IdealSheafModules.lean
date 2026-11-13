module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree

@[expose] public section

/-! # The actual module sheaf of an ideal-sheaf datum

The closed subscheme already attached to an `IdealSheafData` gives the
canonical map from the structure sheaf to its direct image. Its kernel
is an actual `Scheme.Modules` object on the original scheme.
-/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}} (I : X.IdealSheafData)

/-- The structure-sheaf map of the original closed subscheme. -/
def toSubschemeModules :
    (SheafOfModules.unit X.ringCatSheaf : X.Modules) ⟶
      (Scheme.Modules.pushforward I.subschemeι).obj
        (SheafOfModules.unit I.subscheme.ringCatSheaf) :=
  SheafOfModules.unitToPushforwardObjUnit I.subschemeι.toRingCatSheafHom

@[simp]
theorem toSubschemeModules_app (U : X.Opens) (r : Γ(X, U)) :
    Scheme.Modules.Hom.app I.toSubschemeModules U r = I.subschemeι.app U r := rfl

/-- The actual ideal module sheaf, defined by the original closed immersion. -/
def toModules : X.Modules := kernel I.toSubschemeModules

/-- Its canonical inclusion in the structure sheaf. -/
def toModulesι :
    I.toModules ⟶ (SheafOfModules.unit X.ringCatSheaf : X.Modules) :=
  kernel.ι I.toSubschemeModules

instance : Mono I.toModulesι := by
  change Mono (kernel.ι I.toSubschemeModules)
  infer_instance

@[reassoc (attr := simp)]
theorem toModulesι_toSubschemeModules :
    I.toModulesι ≫ I.toSubschemeModules = 0 :=
  kernel.condition I.toSubschemeModules

@[simp]
theorem subschemeι_app_toModulesι (U : X.Opens) (s : Γ(I.toModules, U)) :
    I.subschemeι.app U (I.toModulesι.app U s) = 0 := by
  have h := congrArg (fun f => Scheme.Modules.Hom.app f U s)
    I.toModulesι_toSubschemeModules
  simpa only [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.zero_app,
    CategoryTheory.comp_apply, toSubschemeModules_app] using h

end AlgebraicGeometry.Scheme.IdealSheafData

-- (moved out of module) #print axioms AlgebraicGeometry.Scheme.IdealSheafData.toModules
-- (moved out of module) #print axioms AlgebraicGeometry.Scheme.IdealSheafData.subschemeι_app_toModulesι
