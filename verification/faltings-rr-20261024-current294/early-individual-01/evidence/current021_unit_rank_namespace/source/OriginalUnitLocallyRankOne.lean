/- Exact existing public unit-rank declaration moved
out of the positive-section owner; no proof or declaration change. -/
import RequestProject.RelativeCanonical.PullbackLocalFramesCore

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory TopologicalSpace
open ArithCoh.RelativeCanonical
namespace ArithCoh.Faltings.Calculus

/-- The actual structure sheaf has its tautological rank-one frame. -/
theorem originalUnit_locallyRankOne (X : Scheme.{0}) :
    LocallyRankOne (SheafOfModules.unit X.ringCatSheaf) := by
  intro x
  refine ⟨⊤, trivial, ⟨?_⟩⟩
  exact (Scheme.Modules.restrictFunctorIsoPullback (⊤ : X.Opens).ι).app _ ≪≫
    pullbackUnitIso (⊤ : X.Opens).ι

end ArithCoh.Faltings.Calculus
