import Mathlib.Geometry.RingedSpace.OpenImmersion

noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
universe u
namespace Iut.SourceFaithful.SectionOpenTransport

set_option backward.isDefEq.respectTransparency false in
/-- Section pullback commutes with replacing both opens by proved-equal opens. -/
theorem transport_direct_section {X Y : LocallyRingedSpace.{u}} (f : Y ⟶ X)
    (On Wn : Opens X) (Om Wm : Opens Y) (hOn : On = Wn) (hOm : Om = Wm)
    (hle : Om ≤ (Opens.map f.base).obj On)
    (hle' : Wm ≤ (Opens.map f.base).obj Wn)
    (t : X.presheaf.obj (op On)) :
    (Y.presheaf.map (eqToHom (congrArg op hOm))).hom
      ((Y.presheaf.map (homOfLE hle).op).hom ((f.c.app (op On)).hom t)) =
    (Y.presheaf.map (homOfLE hle').op).hom
      ((f.c.app (op Wn)).hom
        ((X.presheaf.map (eqToHom (congrArg op hOn))).hom t)) := by
  cases hOn
  cases hOm
  simp only [eqToHom_refl]
  rw [Y.presheaf.map_id (op Om), X.presheaf.map_id (op On)]
  rfl

end Iut.SourceFaithful.SectionOpenTransport
#print axioms Iut.SourceFaithful.SectionOpenTransport.transport_direct_section
