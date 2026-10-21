import GateAFormalChartSections
/-! UNVERIFIED DRAFT. Transport inverse sheaf maps only along an equality of
the SAME original morphisms, to apply the checked neighboring-chart equation. -/
noncomputable section
open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry
universe u
namespace Iut.SourceFaithful.GateAEqualOpenSectionMaps
variable {X Y : PresheafedSpace CommRingCat.{u}}
  (m n : X ⟶ Y) [PresheafedSpace.IsOpenImmersion m]
  [PresheafedSpace.IsOpenImmersion n]

theorem image_eq_of_eq (h : m=n) (U : Opens X) :
    (PresheafedSpace.IsOpenImmersion.opensFunctor m).obj U =
      (PresheafedSpace.IsOpenImmersion.opensFunctor n).obj U := by
  subst n
  rfl

/-- Equal original open immersions induce the same inverse section map.
Only their literally equal image opens are transported. -/
theorem invApp_eq_of_eq (h : m=n) (U : Opens X)
    (s : X.presheaf.obj (op U)) :
    (Y.presheaf.map (eqToHom (congrArg op (image_eq_of_eq m n h U)))).hom
      ((PresheafedSpace.IsOpenImmersion.invApp m U).hom s) =
    (PresheafedSpace.IsOpenImmersion.invApp n U).hom s := by
  subst n
  change (Y.presheaf.map (𝟙 (op
    ((PresheafedSpace.IsOpenImmersion.opensFunctor m).obj U)))).hom
      ((PresheafedSpace.IsOpenImmersion.invApp m U).hom s) = _
  rw [Y.presheaf.map_id]
  rfl
end Iut.SourceFaithful.GateAEqualOpenSectionMaps
#print axioms Iut.SourceFaithful.GateAEqualOpenSectionMaps.invApp_eq_of_eq
