import RequestProject.ClosedImmersion.GlobalCoherence
import RequestProject.ClosedImmersion.ProjectiveChartModules
import RequestProject.ClosedImmersion.DerivedTransport
import RequestProject.ClosedImmersion.FiniteLineBundleAtlas
import RequestProject.ClosedImmersion.ProjectiveLinePushforwardCore
import FaltingsOriginalArithmeticPushforwardCut

/-! Closed-immersion pushforward on the one canonical projective-space implementation. -/
noncomputable section
set_option synthInstance.maxHeartbeats 5000
universe u
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

local instance (X : Scheme.{u}) :
    HasSheafify (_root_.Opens.grothendieckTopology X) AddCommGrpCat.{u} :=
  CategoryTheory.instHasSheafifyOfPreservesLimitsForgetOfHasFiniteLimitsOfSmallOppositeCover
    (J := _root_.Opens.grothendieckTopology X) (D := AddCommGrpCat.{u})

local instance (X : Scheme.{u}) (U : X.Opens) :
    HasSheafify ((_root_.Opens.grothendieckTopology X).over U) AddCommGrpCat.{u} :=
  CategoryTheory.instHasSheafifyOfPreservesLimitsForgetOfHasFiniteLimitsOfSmallOppositeCover
    (J := (_root_.Opens.grothendieckTopology X).over U) (D := AddCommGrpCat.{u})

local instance (X : Scheme.{u}) :
    HasWeakSheafify (_root_.Opens.grothendieckTopology X) AddCommGrpCat.{u} :=
  HasSheafify.isRightAdjoint

local instance (X : Scheme.{u}) (U : X.Opens) :
    HasWeakSheafify ((_root_.Opens.grothendieckTopology X).over U) AddCommGrpCat.{u} :=
  HasSheafify.isRightAdjoint

namespace ArithCoh.ClosedImmersion
open ArithCoh.Curves ArithCoh.Projective
variable {R : Type} [CommRing R] [IsNoetherianRing R] {N : ℕ}
  {X : Scheme} [X.IsSeparated] (i : X ⟶ space R N) [IsClosedImmersion i]
  (L : X.Modules) {𝔘 : FiniteAffineCover X} (A : LineBundleAtlas L 𝔘)

omit [IsNoetherianRing R] in
include A in
/-- The canonical projective direct image is also quasicoherent. -/
theorem projective_pushforward_isQuasicoherent :
    ((Scheme.Modules.pushforward i).obj L).IsQuasicoherent :=
  closedImmersion_pushforward_isQuasicoherent i L A

section ArithmeticCurve
open NumberField
variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K)

/-- Actual quasicoherence follows for the same pointwise locally free arithmetic input. -/
theorem arithmeticCurve_pushforward_isQuasicoherent_of_localFrames
    (L : C.X.Modules)
    (hL : ∀ x : C.X, ∃ U : C.X.Opens, x ∈ U ∧ Nonempty (ModuleTrivialOn L U)) :
    ((Scheme.Modules.pushforward C.embedding).obj L).IsQuasicoherent := by
  haveI := arithmeticCurve_pushforward_isFinitePresentation_of_localFrames C L hL
  infer_instance

end ArithmeticCurve

end ArithCoh.ClosedImmersion
