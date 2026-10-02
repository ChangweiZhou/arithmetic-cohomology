module
public import RequestProject.TwistGeneration.ResolutionLinearSequences
public import RequestProject.TwistGeneration.ArithmeticPresentation
public import RequestProject.TwistGeneration.ProjectiveGlobalGeneration

/-! Principal S3B endpoint for the actual projective arithmetic curve. -/
@[expose] public section
noncomputable section
set_option synthInstance.maxHeartbeats 5000
open CategoryTheory Limits AlgebraicGeometry NumberField
open ArithCoh.Projective ArithCoh.Curves ArithCoh.ClosedImmersion
local instance arithmeticResolution_hasSheafify (X : Scheme.{0}) :
    HasSheafify (_root_.Opens.grothendieckTopology X) AddCommGrpCat.{0} :=
  CategoryTheory.instHasSheafifyOfPreservesLimitsForgetOfHasFiniteLimitsOfSmallOppositeCover
    (J := _root_.Opens.grothendieckTopology X) (D := AddCommGrpCat.{0})
local instance arithmeticResolution_hasWeakSheafify (X : Scheme.{0}) :
    HasWeakSheafify (_root_.Opens.grothendieckTopology X) AddCommGrpCat.{0} :=
  HasSheafify.isRightAdjoint

namespace ArithCoh.TwistGeneration
variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K)
  (L : C.X.Modules)
  (hL : ∀ x : C.X, ∃ U : C.X.Opens, x ∈ U ∧ Nonempty (ModuleTrivialOn L U))

/-- The actual finite partial twist resolution is constructed from geometry and local frames,
for every finite depth. It is not a resolution supplied as an input. -/
def arithmeticCurveFiniteTwistResolution (d : ℕ) :
    ComposableArrows (space (𝓞 K) C.dimension).Modules (d+3) := by
  haveI := arithmeticCurve_pushforward_isFinitePresentation_of_localFrames C L hL
  exact finiteTwistResolution (𝓞 K) C.dimension
    ((Scheme.Modules.pushforward C.embedding).obj L) d

/-- The constructed actual arithmetic partial complex is exact. -/
theorem arithmeticCurveFiniteTwistResolution_exact (d : ℕ) :
    (arithmeticCurveFiniteTwistResolution C L hL d).Exact := by
  haveI := arithmeticCurve_pushforward_isFinitePresentation_of_localFrames C L hL
  exact finiteTwistResolution_exact (𝓞 K) C.dimension
    ((Scheme.Modules.pushforward C.embedding).obj L) d

/-- Actual cohomology sequences of the arithmetic resolution rows retain the canonical O_K action. -/
def arithmeticCurveResolutionLinearSequence (j q : ℕ) :
    ComposableArrows (ModuleCat (𝓞 K)) 5 := by
  haveI := arithmeticCurve_pushforward_isFinitePresentation_of_localFrames C L hL
  exact resolutionCohomologyLinearSequence (𝓞 K) C.dimension
    ((Scheme.Modules.pushforward C.embedding).obj L) j q

/-- Each canonical arithmetic linear cohomology sequence is exact. -/
theorem arithmeticCurveResolutionLinearSequence_exact (j q : ℕ) :
    (arithmeticCurveResolutionLinearSequence C L hL j q).Exact := by
  haveI := arithmeticCurve_pushforward_isFinitePresentation_of_localFrames C L hL
  exact resolutionCohomologyLinearSequence_exact (𝓞 K) C.dimension
    ((Scheme.Modules.pushforward C.embedding).obj L) j q

end ArithCoh.TwistGeneration
