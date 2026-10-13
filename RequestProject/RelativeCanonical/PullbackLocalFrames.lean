module
public import RequestProject.RelativeCanonical.PullbackUnit
public import RequestProject.ProjectiveTwists.PNTwist
public import Mathlib.AlgebraicGeometry.Restrict
public import RequestProject.RelativeCanonical.PullbackLocalFramesCore

/-! Genuine local rank-one frames under pullback. All comparisons are actual
module-sheaf isomorphisms, built from functorial pullback and the structure unit. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
namespace ArithCoh.RelativeCanonical
variable {X Y : Scheme.{0}}

/-- The canonical projective twists have actual local rank-one sheaf frames. -/
theorem pnTwist_locallyRankOne (R : Type) [CommRing R] (N : ℕ) (n : ℤ) :
    LocallyRankOne (ArithCoh.Projective.PNTwist R N n) := by
  intro x
  have hx : x ∈ ⨆ j, ArithCoh.Projective.standardOpen R N j := by
    rw [ArithCoh.Projective.standardOpen_covers]
    trivial
  obtain ⟨j, hj⟩ := Opens.mem_iSup.mp hx
  exact ⟨_, hj, ⟨ArithCoh.Projective.PNTwist_restrict R N n j⟩⟩

end ArithCoh.RelativeCanonical
