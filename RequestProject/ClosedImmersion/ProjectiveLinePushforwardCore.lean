module

public import RequestProject.ClosedImmersion.LinePushforwardFinitePresentationCore
public import RequestProject.ClosedImmersion.FiniteLineBundleAtlasCore
public import RequestProject.Round4E.ProjectiveCurve
public import Mathlib.AlgebraicGeometry.Noetherian

/-! Actual projective line-sheaf pushforward finite presentation, using the original proof.
Verification status is recorded in the accompanying focused receipt. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory
namespace ArithCoh.ClosedImmersion
open ArithCoh.Curves ArithCoh.Projective
variable (R : Type) [CommRing R] (N : ℕ)

/-- The already constructed projective space is locally Noetherian over a Noetherian base. -/
theorem projectiveSpace_isLocallyNoetherian [IsNoetherianRing R] :
    IsLocallyNoetherian (space R N) := by
  haveI := structureMap_isProper R N
  exact LocallyOfFiniteType.isLocallyNoetherian (structureMap R N)

variable {R N} [IsNoetherianRing R] {X : Scheme} [X.IsSeparated]
  (i : X ⟶ space R N) [IsClosedImmersion i]
  (L : X.Modules) {𝔘 : FiniteAffineCover X} (A : LineBundleAtlas L 𝔘)

include A in
/-- CI5/CI6 for the canonical projective target and a genuinely locally free line bundle. -/
theorem projective_pushforward_isFinitePresentation :
    SheafOfModules.IsFinitePresentation ((Scheme.Modules.pushforward i).obj L) := by
  haveI := projectiveSpace_isLocallyNoetherian R N
  exact closedImmersion_pushforward_isFinitePresentation i L A

end ArithCoh.ClosedImmersion
