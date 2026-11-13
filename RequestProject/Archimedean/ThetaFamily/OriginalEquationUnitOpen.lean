import RequestProject.Archimedean.ThetaFamily.OriginalDivisorRatioFrames

/-! Actual inversion on the complement of a global Cartier equation. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
namespace ArithCoh.Archimedean.ThetaFamily
variable {X : Scheme.{0}}

theorem originalEquation_isUnit_on_basicOpen (H : Γ(X, ⊤))
    (V : X.Opens) (hV : V ≤ X.basicOpen H) :
    IsUnit (X.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op H) := by
  have hu := (X.toRingedSpace.isUnit_res_basicOpen H).map
    (X.presheaf.map (homOfLE hV).op).hom
  change IsUnit (X.presheaf.map (homOfLE hV).op
    (X.presheaf.map (homOfLE (X.basicOpen_le H)).op H)) at hu
  have hc : X.presheaf.map (homOfLE hV).op
      (X.presheaf.map (homOfLE (X.basicOpen_le H)).op H) =
      X.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op H := by
    rw [← CommRingCat.comp_apply, ← Functor.map_comp]
    rfl
  exact hc ▸ hu

/-- The unit is chosen from a proved actual basic-open inversion. -/
def originalEquationUnit (H : Γ(X, ⊤)) (V : X.Opens)
    (hV : V ≤ X.basicOpen H) : (Γ(X, V))ˣ :=
  (originalEquation_isUnit_on_basicOpen H V hV).unit

theorem originalEquationUnit_val (H : Γ(X, ⊤)) (V : X.Opens)
    (hV : V ≤ X.basicOpen H) :
    (originalEquationUnit H V hV : Γ(X, V)) =
      X.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op H :=
  (originalEquation_isUnit_on_basicOpen H V hV).unit_spec

end ArithCoh.Archimedean.ThetaFamily
