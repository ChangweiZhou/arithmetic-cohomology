module
public import RequestProject.RelativeCanonical.ConormalSheaf
public import RequestProject.ClosedImmersion.ProjectivePushforward
public import RequestProject.TwistGeneration.KernelClosure

/-! Quasicoherence of the actual arithmetic-surface embedding ideal, derived
from the already-proved closed-immersion and kernel machinery. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
local instance (X : Scheme.{0}) :
    HasWeakSheafify (_root_.Opens.grothendieckTopology X) AddCommGrpCat.{0} :=
  HasSheafify.isRightAdjoint
local instance (X : Scheme.{0}) (U : X.Opens) :
    HasSheafify ((_root_.Opens.grothendieckTopology X).over U) AddCommGrpCat.{0} :=
  CategoryTheory.instHasSheafifyOfPreservesLimitsForgetOfHasFiniteLimitsOfSmallOppositeCover
    (J := (_root_.Opens.grothendieckTopology X).over U) (D := AddCommGrpCat.{0})
local instance (X : Scheme.{0}) (U : X.Opens) :
    ((_root_.Opens.grothendieckTopology X).over U).WEqualsLocallyBijective AddCommGrpCat.{0} :=
  inferInstance

namespace ArithCoh.RelativeCanonical
variable {K : Type} [Field K] [NumberField K]

/-- The structure module has its tautological genuine local rank-one frame. -/
def structureModuleFrame (X : Scheme.{0}) (U : X.Opens) :
    ArithCoh.Curves.ModuleTrivialOn (SheafOfModules.unit X.ringCatSheaf) U where
  e _ _ := LinearEquiv.refl _ _
  res _ _ _ _ _ := rfl

theorem arithmeticIdeal_isQuasicoherent
    (C : ArithCoh.Curves.ProjectiveFlatRelativeCurve K) :
    (immersionIdealSheaf C.embedding).IsQuasicoherent := by
  haveI : (SheafOfModules.unit (ArithCoh.Projective.space (𝓞 K) C.dimension).ringCatSheaf).IsQuasicoherent :=
    SheafOfModules.Presentation.isQuasicoherent (SheafOfModules.presentationUnit)
  haveI := ArithCoh.ClosedImmersion.arithmeticCurve_pushforward_isQuasicoherent_of_localFrames
    C (SheafOfModules.unit C.X.ringCatSheaf)
    (fun x => ⟨⊤, by trivial, ⟨structureModuleFrame C.X ⊤⟩⟩)
  exact ArithCoh.TwistGeneration.kernel_isQuasicoherent (structureSheafMap C.embedding)

end ArithCoh.RelativeCanonical
