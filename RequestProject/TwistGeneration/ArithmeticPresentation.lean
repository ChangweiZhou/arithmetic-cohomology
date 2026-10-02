module
public import RequestProject.TwistGeneration.FinitePresentationConstruction
public import RequestProject.TwistGeneration.ProjectiveKernels
public import RequestProject.ClosedImmersion.ProjectivePushforward

/-! Actual finite twist presentation of the arithmetic closed-immersion direct image. -/
@[expose] public section
noncomputable section
set_option synthInstance.maxHeartbeats 5000
open CategoryTheory Limits AlgebraicGeometry NumberField
open ArithCoh.Projective ArithCoh.Curves ArithCoh.ClosedImmersion

local instance arithmeticPresentation_hasSheafify (X : Scheme.{0}) :
    HasSheafify (_root_.Opens.grothendieckTopology X) AddCommGrpCat.{0} :=
  CategoryTheory.instHasSheafifyOfPreservesLimitsForgetOfHasFiniteLimitsOfSmallOppositeCover
    (J := _root_.Opens.grothendieckTopology X) (D := AddCommGrpCat.{0})
local instance arithmeticPresentation_hasWeakSheafify (X : Scheme.{0}) :
    HasWeakSheafify (_root_.Opens.grothendieckTopology X) AddCommGrpCat.{0} :=
  HasSheafify.isRightAdjoint

namespace ArithCoh.TwistGeneration
variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K)
  (L : C.X.Modules)
  (hL : ∀ x : C.X, ∃ U : C.X.Opens, x ∈ U ∧ Nonempty (ModuleTrivialOn L U))

/-- The finite presentation of i_*L is constructed from the actual arithmetic geometry and
pointwise line-bundle frames, not supplied as an assumption. -/
def arithmeticCurveFiniteTwistPresentation :
    FiniteTwistPresentation (𝓞 K) C.dimension ((Scheme.Modules.pushforward C.embedding).obj L) := by
  haveI := arithmeticCurve_pushforward_isFinitePresentation_of_localFrames C L hL
  exact finiteTwistPresentation (𝓞 K) C.dimension _

/-- Its actual next kernel is genuinely finitely presented over the arithmetic base. -/
theorem arithmeticCurve_initialKernel_isFinitePresentation :
    (kernel (arithmeticCurveFiniteTwistPresentation C L hL).map).IsFinitePresentation := by
  haveI := arithmeticCurve_pushforward_isFinitePresentation_of_localFrames C L hL
  exact twistSum_kernel_isFinitePresentation (𝓞 K) C.dimension _
    (arithmeticCurveFiniteTwistPresentation C L hL).map

end ArithCoh.TwistGeneration
