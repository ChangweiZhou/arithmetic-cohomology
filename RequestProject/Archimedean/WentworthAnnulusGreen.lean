module

public import RequestProject.Archimedean.WentworthLogPolarAnnulus
public import RequestProject.Archimedean.WentworthCollarGreenShift

set_option autoImplicit false

/-!
# Green's formula on a complete actual Euclidean annulus

Actual Cartesian area, the actual Cartesian Laplacian and the actual
logarithmic radial flux are related by proved coordinate transformations.
The angular slit is removed using its established area-nullity.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthCollar
open MeasureTheory Set

/-- The open angular seam in the chart can be closed without changing product area. -/
theorem logAnnulus_rectangle_ae (a b : ℝ) :
    Icc a b ×ˢ Ioo (-Real.pi) Real.pi =ᵐ[volume]
      Icc (a, -Real.pi) (b, Real.pi) := by
  rw [← Icc_prod_Icc]
  exact Measure.set_prod_ae_eq (ae_eq_refl (Icc a b)) Ioo_ae_eq_Icc

/-- Green's first identity on the full genuine Euclidean annulus. -/
theorem roundAnnulus_green {u : Plane → ℝ} (hu : ContDiff ℝ 2 u)
    (a b : ℝ) (hab : a ≤ b) :
    (∫ z in roundAnnulus a b, energy u z + u z * laplace u z) =
      normalFlux (logPullback u) (2 * Real.pi) b -
        normalFlux (logPullback u) (2 * Real.pi) a := by
  rw [integral_roundAnnulus_eq_image]
  rw [integral_green_logPolar hu _ (measurableSet_Icc.prod measurableSet_Ioo)
    (fun p hp => ⟨Set.mem_univ _, hp.2⟩)]
  rw [setIntegral_congr_set (logAnnulus_rectangle_ae a b)]
  have h := periodic_collar_green_shift (contDiff_logPullback hu) (2 * Real.pi)
    (by positivity) (logPullback_periodic u) a b (-Real.pi) hab
  have hend : -Real.pi + 2 * Real.pi = Real.pi := by ring
  rw [hend] at h
  exact h

/-- For an actual Cartesian harmonic field, the end-flux difference is its
nonnegative Dirichlet energy on the entire round annulus. -/
theorem roundAnnulus_harmonic_energy {u : Plane → ℝ} (hu : ContDiff ℝ 2 u)
    (a b : ℝ) (hab : a ≤ b) (hharm : ∀ z ∈ roundAnnulus a b, laplace u z = 0) :
    normalFlux (logPullback u) (2 * Real.pi) b -
        normalFlux (logPullback u) (2 * Real.pi) a =
      ∫ z in roundAnnulus a b, energy u z := by
  rw [← roundAnnulus_green hu a b hab]
  have hm : MeasurableSet (roundAnnulus a b) := by
    unfold roundAnnulus roundRadius
    measurability
  apply setIntegral_congr_fun hm
  intro z hz
  change energy u z + u z * laplace u z = energy u z
  rw [hharm z hz, mul_zero, add_zero]

end ArithCoh.Archimedean.WentworthCollar
end
