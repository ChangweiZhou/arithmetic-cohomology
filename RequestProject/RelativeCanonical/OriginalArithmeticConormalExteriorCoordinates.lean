import RequestProject.RelativeCanonical.OriginalArithmeticConormalDeterminantLines
import RequestProject.RelativeCanonical.ConormalExteriorFramesCore

/-! The actual arithmetic conormal frame has normalized exterior coordinates.
The original determinant cocycle is its literal change of coordinates. The
intrinsic sheafification comparison remains a separate construction. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.RelativeCanonical ArithCoh.Geom
namespace ArithCoh.Mumford.OriginalConormal
variable {K : Type} [Field K] [NumberField K]

/-- Exterior coordinates of the original arithmetic embedding conormal frame. -/
def arithmeticConormalExteriorCoordinate (C : LCIProjectiveFlatRelativeCurve K)
    (i : C.regularImmersion.ι) (W : C.X.Opens) (hi : W ≤ conormalCover C i) :
    (⋀[Γ(C.X, W)]^C.codimension Γ(immersionConormalSheaf C.embedding, W)) ≃ₗ[Γ(C.X, W)]
      Γ(C.X, W) :=
  determinantFrame (sectionFrameBasis (conormalCover C) (conormalCoordinates C) i W hi)

/-- The ordered wedge of the actual conormal frame has coordinate one. -/
theorem arithmeticConormalExteriorCoordinate_generator_one
    (C : LCIProjectiveFlatRelativeCurve K) (i : C.regularImmersion.ι)
    (W : C.X.Opens) (hi : W ≤ conormalCover C i) :
    arithmeticConormalExteriorCoordinate C i W hi
      (exteriorPower.ιMulti Γ(C.X, W) C.codimension
        (sectionFrameBasis (conormalCover C) (conormalCoordinates C) i W hi)) = 1 :=
  determinantFrame_ιMulti_self _

/-- On every common open, the original global determinant cocycle is exactly
 the change between the two genuine conormal exterior coordinates. -/
theorem arithmeticConormalExteriorCoordinate_transition
    (C : LCIProjectiveFlatRelativeCurve K) (i j : C.regularImmersion.ι)
    (W : C.X.Opens) (hi : W ≤ conormalCover C i) (hj : W ≤ conormalCover C j)
    (x : ⋀[Γ(C.X, W)]^C.codimension Γ(immersionConormalSheaf C.embedding, W)) :
    arithmeticConormalExteriorCoordinate C i W hi x =
      resO (le_inf hi hj)
        ((determinantCocycle (conormalCover C) (conormalCoordinates C)).transition i j) *
      arithmeticConormalExteriorCoordinate C j W hj x := by
  change determinantFrame (sectionFrameBasis (conormalCover C) (conormalCoordinates C) i W hi) x = _
  rw [conormalExteriorFrame_transition (conormalCover C) (conormalCoordinates C) i j W hi hj]
  have ht := frameTransitionDet_res (conormalCover C) (conormalCoordinates C)
    i j (conormalCover C i ⊓ conormalCover C j) W inf_le_left inf_le_right (le_inf hi hj)
  change resO (le_inf hi hj)
    ((determinantCocycle (conormalCover C) (conormalCoordinates C)).transition i j) =
      (frameTransitionMatrix (conormalCover C) (conormalCoordinates C) i j W hi hj).det at ht
  simpa only [arithmeticConormalExteriorCoordinate, ht]

end ArithCoh.Mumford.OriginalConormal
