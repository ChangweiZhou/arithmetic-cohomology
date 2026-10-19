import Mathlib.AlgebraicGeometry.Restrict

/-! The actual intersection chart is constructed from the two original
geometric factorizations. It is not extra comparison data. -/

noncomputable section
open AlgebraicGeometry CategoryTheory

namespace ArithCoh.RelativeCanonical

variable {X Y : Scheme.{0}} {U V : Y.Opens}
variable (f : X ⟶ Y) (a : X ⟶ U.toScheme) (b : X ⟶ V.toScheme)
variable (ha : f = a ≫ U.ι) (hb : f = b ≫ V.ι)

include ha hb in
/-- Two actual chart factorizations force the image into their actual
intersection. -/
theorem originalChartIntersection_range :
    Set.range f ⊆ Set.range (U ⊓ V).ι := by
  rintro x ⟨y, rfl⟩
  rw [Scheme.Opens.range_ι]
  change f y ∈ U ∧ f y ∈ V
  constructor
  · simpa only [ha, Scheme.Hom.comp_apply, Scheme.Opens.ι_apply] using (a y).property
  · simpa only [hb, Scheme.Hom.comp_apply, Scheme.Opens.ι_apply] using (b y).property

/-- The canonical actual lift into the intersection of the two original
charts, constructed by the open immersion universal property. -/
def originalChartIntersectionLift : X ⟶ (U ⊓ V).toScheme :=
  IsOpenImmersion.lift (U ⊓ V).ι f (originalChartIntersection_range f a b ha hb)

@[reassoc (attr := simp)]
theorem originalChartIntersectionLift_fac :
    originalChartIntersectionLift f a b ha hb ≫ (U ⊓ V).ι = f :=
  IsOpenImmersion.lift_fac _ _ _

/-- The left induced chart map is the given actual chart map. -/
theorem originalChartIntersectionLift_left :
    originalChartIntersectionLift f a b ha hb ≫
      Y.homOfLE (inf_le_left : U ⊓ V ≤ U) = a := by
  apply (cancel_mono U.ι).mp
  rw [Category.assoc, Scheme.homOfLE_ι, originalChartIntersectionLift_fac]
  exact ha

/-- The right induced chart map is the given actual chart map. -/
theorem originalChartIntersectionLift_right :
    originalChartIntersectionLift f a b ha hb ≫
      Y.homOfLE (inf_le_right : U ⊓ V ≤ V) = b := by
  apply (cancel_mono V.ι).mp
  rw [Category.assoc, Scheme.homOfLE_ι, originalChartIntersectionLift_fac]
  exact hb

end ArithCoh.RelativeCanonical
