import Iut.SourceFaithful.Algebra.PullbackTwistCounitKernel
/-! SOURCE ONLY. Literal composition of the structure-sheaf coefficient maps.
The original sourceLevel_comp theorem supplies the actual all-level map equality. -/
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open AlgebraicGeometry.LocallyRingedSpace
universe u
namespace Iut.SourceFaithful.SourceSectionComposition
open PullbackTwistCounitKernel
variable {X Y Z : LocallyRingedSpace.{u}} (f : Y ⟶ X) (g : Z ⟶ Y)

theorem sourcePreimage_comp (V : Opens X.toPresheafedSpace) :
    sourcePreimage (g ≫ f) V = sourcePreimage g (sourcePreimage f V) := rfl

/-- No new coefficient map is chosen: these are the actual c.app maps. -/
theorem sourceSection_comp {V : Opens X.toPresheafedSpace}
    (x : X.presheaf.obj (op V)) :
    sourceSection (g ≫ f) x = sourceSection g (sourceSection f x) := rfl
end Iut.SourceFaithful.SourceSectionComposition
#print axioms Iut.SourceFaithful.SourceSectionComposition.sourcePreimage_comp
#print axioms Iut.SourceFaithful.SourceSectionComposition.sourceSection_comp
