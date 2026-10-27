import Mathlib.Algebra.Ring.Equiv
noncomputable section
namespace Iut.SourceFaithful.SectionConjugation
variable {A B C D E F : Type*}
  [CommRing A] [CommRing B] [CommRing C] [CommRing D] [CommRing E] [CommRing F]
/-- Coordinate equivalences cancel from the induced map on chart sections. -/
theorem cancel_coordinates (gn : A ≃+* B) (gm : C ≃+* D)
    (jn : A ≃+* E) (jm : C ≃+* F) (f : A →+* C) :
    (gm.symm.trans jm).toRingHom.comp
      (((gm.toRingHom.comp f).comp gn.symm.toRingHom).comp
        (gn.symm.trans jn).symm.toRingHom) =
      (jm.toRingHom.comp f).comp jn.symm.toRingHom := by
  ext x
  simp
end Iut.SourceFaithful.SectionConjugation
#print axioms Iut.SourceFaithful.SectionConjugation.cancel_coordinates
