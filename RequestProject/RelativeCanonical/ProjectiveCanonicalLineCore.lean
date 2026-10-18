module
public import RequestProject.ProjectiveTwists.PNTwist
public import RequestProject.RelativeCanonical.PullbackLocalFramesCore

/-! Original canonical projective twist and genuine coordinate-chart frames. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
namespace ArithCoh.Projective
variable (R : Type) [CommRing R]
/-- The canonical projective twist, with its fixed standard-coordinate normalization. -/
abbrev omegaPN (N : ℕ) := PNTwist R N (-((N : ℤ) + 1))
@[simp] theorem omegaPN_one : omegaPN R 1 = PNTwist R 1 (-2) := rfl
end ArithCoh.Projective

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
