module
public import RequestProject.RelativeCanonical.PullbackLocalFramesCore
public import RequestProject.ProjectiveTwists.PNTwist

/-! Genuine local rank-one frames under pullback, plus the projective-twist
instance. The core frame definitions live in `PullbackLocalFramesCore`;
this module adds the `PNTwist` application. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
namespace ArithCoh.RelativeCanonical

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
