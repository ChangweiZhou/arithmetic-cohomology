module
public import RequestProject.ProjectiveTwists.CoordinateOverlap
public import RequestProject.ProjectiveTwists.FiniteChartTrivial
/-! Actual projective twisting sheaf, assembled from proven tuple gluing and coordinate units. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open ArithCoh.Geom
namespace ArithCoh.Projective
variable (R : Type) [CommRing R] (N : ℕ)

/-- Actual `O(n)` on Mathlib's `Proj R[X₀,...,X_N]`, glued by `(X_j/X_i)^n`. -/
def PNTwist (n : ℤ) : (space R N).Modules :=
  chartModule (standardOpen R N) (coordinatePowerCocycle R N n)

/-- Canonical coordinate function in the `X_i^n` frame on every subopen of `D₊(X_i)`. -/
abbrev twistChartSections (n : ℤ) (i : Fin (N + 1))
    {W : (space R N).Opens} (hi : W ≤ standardOpen R N i) :
    Γ(PNTwist R N n, W) ≃ₗ[Γ(space R N, W)] Γ(space R N, W) :=
  chartSections (coordinatePowerCocycle R N n) i hi

/-- Actual sheaf restriction is free of rank one on each coordinate chart. -/
def PNTwist_restrict (n : ℤ) (i : Fin (N + 1)) :
    (PNTwist R N n).restrict (standardOpen R N i).ι ≅
      SheafOfModules.unit (standardOpen R N i).toScheme.ringCatSheaf :=
  chartRestrictIso (coordinatePowerCocycle R N n) i

/-- Coordinate functions commute with genuine sheaf restrictions. -/
lemma twistChartSections_res (n : ℤ) (i : Fin (N + 1))
    {W W' : (space R N).Opens} (hi : W ≤ standardOpen R N i) (h : W' ≤ W)
    (s : Γ(PNTwist R N n, W)) :
    twistChartSections R N n i (h.trans hi)
      ((PNTwist R N n).presheaf.map (homOfLE h).op s) =
        resO h (twistChartSections R N n i hi s) :=
  chartSections_res (coordinatePowerCocycle R N n) i hi h s

/-- Transition functions of the actual sheaf are the actual ratio powers. -/
lemma PNTwist_transition (n : ℤ) (i j : Fin (N + 1))
    {W : (space R N).Opens} (h : W ≤ standardOpen R N i ⊓ standardOpen R N j)
    (s : Γ(PNTwist R N n, W)) :
    twistChartSections R N n i (h.trans inf_le_left) s =
      resO h (↑(coordinateRatioUnit R N i j ^ n)) *
        twistChartSections R N n j (h.trans inf_le_right) s :=
  chartSections_transition (coordinatePowerCocycle R N n) i j h s

/-- `O(0)` is isomorphic to the actual structure-module sheaf, using the proved coordinate cover. -/
def PNTwist_zero_iso : PNTwist R N 0 ≅ SheafOfModules.unit (space R N).ringCatSheaf :=
  chartOneIso (standardOpen R N) (coordinatePowerCocycle R N 0)
    (coordinatePowerCocycle_zero R N) (standardOpen_covers R N)

end ArithCoh.Projective
