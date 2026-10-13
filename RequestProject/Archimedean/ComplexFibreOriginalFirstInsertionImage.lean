import RequestProject.Archimedean.ComplexFibreOriginalPointInsertionH1

/-!
# The first original insertion quotient as the image of restriction

The first term of the checked two-point filtration is the actual coimage
of restriction at p on the original kernel twist at q. Its canonical image
comparison and monomorphic map into the actual supported restriction sheaf
retain the literal quotient projection. No Cartier frame or epimorphism is
assumed for these map-level constructions, including at coincident points.

The final H1 consumer explicitly requires local frames of the actual twisted
coefficient. This file does not construct those frames or identify the total
kernel with a product ideal.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.DRR.Divisor

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (p q : ComplexRationalPoint C σ) (L : C.X.Modules)

/-- The literal first restriction, acting on the original second-point kernel. -/
abbrev complexFibreOriginalFirstRestrictionUnit :=
  (Scheme.Modules.pullbackPushforwardAdjunction p.val).unit.app
    (twistDown q.val (complexLine C σ L))

/-- Canonical coimage-to-image comparison for the first original quotient. -/
def complexFibreOriginalFirstInsertionImageIso :
    (complexFibreOriginalPointInsertionFiltration C σ p q L).X₁ ≅
      image (complexFibreOriginalFirstRestrictionUnit C σ p q L) :=
  Abelian.coimageIsoImage' (complexFibreOriginalFirstRestrictionUnit C σ p q L)

/-- The comparison carries the original cokernel projection to the actual
image factor of the same restriction unit. -/
@[reassoc (attr := simp)]
theorem complexFibreOriginalFirstInsertionImageIso_π :
    cokernel.π (firstInsertion p.val q.val (complexLine C σ L)) ≫
        (complexFibreOriginalFirstInsertionImageIso C σ p q L).hom =
      factorThruImage (complexFibreOriginalFirstRestrictionUnit C σ p q L) := by
  rw [complexFibreOriginalFirstInsertionImageIso, Abelian.coimageIsoImage'_hom]
  exact cokernel.π_desc _ _ _

/-- The actual first quotient maps canonically into the original supported
restriction sheaf; this does not assert that the map is surjective. -/
abbrev complexFibreOriginalFirstInsertionSupportedMap :
    (complexFibreOriginalPointInsertionFiltration C σ p q L).X₁ ⟶
      restrictQuot p.val (twistDown q.val (complexLine C σ L)) :=
  Abelian.factorThruCoimage (complexFibreOriginalFirstRestrictionUnit C σ p q L)

/-- Its composite with the original quotient projection is literal restriction. -/
@[reassoc (attr := simp)]
theorem complexFibreOriginalFirstInsertionSupportedMap_π :
    cokernel.π (firstInsertion p.val q.val (complexLine C σ L)) ≫
        complexFibreOriginalFirstInsertionSupportedMap C σ p q L =
      complexFibreOriginalFirstRestrictionUnit C σ p q L :=
  Abelian.coimage.fac (complexFibreOriginalFirstRestrictionUnit C σ p q L)

/-- The supported map is a monomorphism on the original sheaf carrier. -/
instance complexFibreOriginalFirstInsertionSupportedMap_mono :
    Mono (complexFibreOriginalFirstInsertionSupportedMap C σ p q L) :=
  inferInstanceAs (Mono (Abelian.factorThruCoimage
    (complexFibreOriginalFirstRestrictionUnit C σ p q L)))

/-- The image comparison identifies this same supported map with the original
image inclusion, rather than merely identifying the two object classes. -/
theorem complexFibreOriginalFirstInsertionImageIso_hom_ι :
    (complexFibreOriginalFirstInsertionImageIso C σ p q L).hom ≫
        image.ι (complexFibreOriginalFirstRestrictionUnit C σ p q L) =
      complexFibreOriginalFirstInsertionSupportedMap C σ p q L := by
  apply (cancel_epi (cokernel.π
    (firstInsertion p.val q.val (complexLine C σ L)))).mp
  rw [← Category.assoc, complexFibreOriginalFirstInsertionImageIso_π,
    image.fac, complexFibreOriginalFirstInsertionSupportedMap_π]

variable
  [hExtX : HasExt.{0}
    (CategoryTheory.Sheaf (Opens.grothendieckTopology (complexFibre C σ)) AddCommGrpCat.{0})]
  [hExtP : HasExt.{0}
    (CategoryTheory.Sheaf (Opens.grothendieckTopology (Spec (CommRingCat.of ℂ))) AddCommGrpCat.{0})]
  [hInjP : EnoughInjectives
    (CategoryTheory.Sheaf (Opens.grothendieckTopology (Spec (CommRingCat.of ℂ))) AddCommGrpCat.{0})]

include hExtP hInjP in
/-- Exact remaining frame interface for the checked supported-H1 consumer.
The frames are required on the actual kernel twist, not on a replacement line. -/
theorem complexFibreOriginalPointInsertionFiltration_first_H1_of_twistFrames
    (hTwist : LocallyRankOne (twistDown q.val (complexLine C σ L))) :
    Subsingleton ((modAb
      (complexFibreOriginalPointInsertionFiltration C σ p q L).X₁).H' 1 ⊤) := by
  letI : IsClosedImmersion p.val := complexFibreOriginalPoint_isClosedImmersion C σ p
  exact insertionCokernel_H1_subsingleton p.val
    (twistDown q.val (complexLine C σ L)) hTwist

end ArithCoh.Archimedean
