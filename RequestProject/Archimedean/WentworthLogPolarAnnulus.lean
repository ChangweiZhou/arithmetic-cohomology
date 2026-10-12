module

public import RequestProject.Archimedean.WentworthLogPolarIntegral

set_option autoImplicit false

/-!
# Genuine round annuli and the null angular slit

Plane uses the product norm, so a round Euclidean annulus is deliberately
specified by sqrt(x²+y²), not by Metric.ball for that product norm.
The parameters a,b are logarithmic radii; physical radii are exp a, exp b.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthCollar
open MeasureTheory Set

/-- The Euclidean radius in Cartesian coordinates. -/
def roundRadius (z : Plane) : ℝ := Real.sqrt (z.1 ^ 2 + z.2 ^ 2)

/-- The complete closed round annulus with logarithmic radii a and b. -/
def roundAnnulus (a b : ℝ) : Set Plane :=
  {z | Real.exp a ≤ roundRadius z ∧ roundRadius z ≤ Real.exp b}

/-- Its injective logarithmic chart omits only the negative-real angular seam. -/
theorem logPolar_image_annulus (a b : ℝ) :
    logPolar '' (Icc a b ×ˢ Ioo (-Real.pi) Real.pi) =
      roundAnnulus a b ∩ polarCoord.source := by
  ext z
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hr : radialExp p ∈ polarCoord.target := ⟨Real.exp_pos _, hp.2⟩
    have he : polarCoord (logPolar p) = radialExp p := polarCoord.right_inv hr
    have hrad : roundRadius (logPolar p) = Real.exp p.1 := congrArg Prod.fst he
    refine ⟨?_, polarCoord.map_target hr⟩
    change Real.exp a ≤ roundRadius (logPolar p) ∧ roundRadius (logPolar p) ≤ Real.exp b
    rw [hrad]
    exact ⟨Real.exp_le_exp.mpr hp.1.1, Real.exp_le_exp.mpr hp.1.2⟩
  · rintro ⟨hz, hsource⟩
    have ht := polarCoord.map_source hsource
    have hr : 0 < (polarCoord z).1 := ht.1
    have hz' : Real.exp a ≤ (polarCoord z).1 ∧ (polarCoord z).1 ≤ Real.exp b := hz
    refine ⟨(Real.log (polarCoord z).1, (polarCoord z).2), ⟨?_, ht.2⟩, ?_⟩
    · exact ⟨(Real.le_log_iff_exp_le hr).mpr hz'.1, (Real.log_le_iff_le_exp hr).mpr hz'.2⟩
    · change polarCoord.symm (Real.exp (Real.log (polarCoord z).1), (polarCoord z).2) = z
      rw [Real.exp_log hr]
      exact polarCoord.left_inv hsource

/-- The image is almost everywhere the complete annulus for actual Cartesian area. -/
theorem logPolar_image_annulus_ae (a b : ℝ) :
    logPolar '' (Icc a b ×ˢ Ioo (-Real.pi) Real.pi) =ᵐ[volume] roundAnnulus a b := by
  rw [logPolar_image_annulus]
  exact inter_ae_eq_left_of_ae_eq_univ polarCoord_source_ae_eq_univ

/-- Removing the actual null seam does not change any Cartesian area integral. -/
theorem integral_roundAnnulus_eq_image (a b : ℝ) (g : Plane → ℝ) :
    (∫ z in roundAnnulus a b, g z) =
      ∫ z in logPolar '' (Icc a b ×ˢ Ioo (-Real.pi) Real.pi), g z :=
  (setIntegral_congr_set (logPolar_image_annulus_ae a b)).symm

end ArithCoh.Archimedean.WentworthCollar
end
