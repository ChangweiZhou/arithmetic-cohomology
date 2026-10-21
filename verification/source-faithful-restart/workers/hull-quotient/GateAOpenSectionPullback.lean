import GateAFormalChartSections
/-! UNVERIFIED DRAFT. Pull an inverse-image-open section back through the
original open immersion. This avoids assuming an invApp composition formula. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry
universe u
namespace Iut.SourceFaithful.GateAOpenSectionPullback
variable {X Y : PresheafedSpace CommRingCat.{u}} (f : X ⟶ Y)
  [PresheafedSpace.IsOpenImmersion f]

/-- Actual preimage of a subopen of the image lies in the original open. -/
theorem preimage_le (U : Opens X) (V : Opens Y)
    (h : V ≤ (PresheafedSpace.IsOpenImmersion.opensFunctor f).obj U) :
    (Opens.map f.base).obj V ≤ U := by
  intro x hx
  obtain ⟨y, hy, he⟩ := h hx
  have heq : y = x :=
    (PresheafedSpace.IsOpenImmersion.base_open (f := f)).injective he
  exact heq ▸ hy

/-- Restricting the original inverse section and pulling it back through f
recovers precisely the original section restricted to the preimage open. -/
theorem pullback_restricted_invApp (U : Opens X) (V : Opens Y)
    (h : V ≤ (PresheafedSpace.IsOpenImmersion.opensFunctor f).obj U)
    (s : X.presheaf.obj (op U)) :
    (f.c.app (op V)).hom
      ((Y.presheaf.map (homOfLE h).op).hom
        ((PresheafedSpace.IsOpenImmersion.invApp f U).hom s)) =
    (X.presheaf.map (homOfLE (preimage_le f U V h)).op).hom s := by
  have hn := f.c.naturality (homOfLE h).op
  have hi := PresheafedSpace.IsOpenImmersion.invApp_app f U
  change ((PresheafedSpace.IsOpenImmersion.invApp f U ≫
    Y.presheaf.map (homOfLE h).op) ≫ f.c.app (op V)).hom s = _
  rw [Category.assoc, hn, ← Category.assoc, hi]
  simp only [TopCat.Presheaf.pushforward_obj_map]
  apply congrArg (fun k : X.presheaf.obj (op U) ⟶
    X.presheaf.obj (op ((Opens.map f.base).obj V)) => k.hom s)
  exact (X.presheaf.map_comp _ _).symm.trans (by congr 1)

end Iut.SourceFaithful.GateAOpenSectionPullback
#print axioms Iut.SourceFaithful.GateAOpenSectionPullback.pullback_restricted_invApp
