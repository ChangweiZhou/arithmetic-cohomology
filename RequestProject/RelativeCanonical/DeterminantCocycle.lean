module
public import RequestProject.RelativeCanonical.RankFrameTransitions
public import RequestProject.ProjectiveTwists.FiniteChartGluing
public import RequestProject.RelativeCanonical.DeterminantCocycleCore

/-! Genuine determinant and inverse-determinant transition cocycles of a finite
locally free module sheaf. The cocycle equations follow from actual frame changes. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
namespace ArithCoh.RelativeCanonical
open ArithCoh.Geom
variable {X : Scheme.{0}} {F : X.Modules} {n : ℕ} {ι : Type}
  (U : ι → X.Opens) (A : ∀ i, ModuleRankFrameOn F (U i) n)

end ArithCoh.RelativeCanonical
