module

public import RequestProject.Archimedean.WentworthDiskExhaustion
public import RequestProject.Archimedean.WentworthAnnulusGreen
public import RequestProject.Archimedean.WentworthSmallCircleFlux

set_option autoImplicit false

/-!
# Genuine Euclidean disk Green formula

The identity is derived from the full-annulus formula, actual area exhaustion,
and the proved disappearance of the original smooth field's small-circle flux.
No inner-boundary or Green identity is supplied as a hypothesis.
-/

@[expose] public noncomputable section
namespace ArithCoh.Archimedean.WentworthCollar
open MeasureTheory Set Filter
open scoped Topology

private theorem continuous_greenIntegrand {u : Plane → ℝ} (hu : ContDiff ℝ 2 u) :
    Continuous (fun z => energy u z + u z * laplace u z) := by
  have he : Continuous (energy u) :=
    ((contDiff_dx hu).continuous.pow 2).add ((contDiff_dy hu).continuous.pow 2)
  have hxx : Continuous (dx (dx u)) :=
    ((contDiff_dx hu).continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hyy : Continuous (dy (dy u)) :=
    ((contDiff_dy hu).continuous_fderiv (by norm_num)).clm_apply continuous_const
  exact he.add (hu.continuous.mul (hxx.add hyy))

/-- Actual first Green identity on the whole round disk of radius exp b. -/
theorem roundDisk_green {u : Plane → ℝ} (hu : ContDiff ℝ 2 u) (b : ℝ) :
    (∫ z in roundDisk b, energy u z + u z * laplace u z) =
      normalFlux (logPullback u) (2 * Real.pi) b := by
  have hn : Tendsto (fun n : ℕ => -(n : ℝ)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
  have hbulk := tendsto_integral_roundAnnulus_nat (continuous_greenIntegrand hu) b
  have hc : Tendsto (fun _ : ℕ => normalFlux (logPullback u) (2 * Real.pi) b) atTop
      (𝓝 (normalFlux (logPullback u) (2 * Real.pi) b)) := tendsto_const_nhds
  have hflux := hc.sub ((tendsto_normalFlux_logPullback_atBot hu).comp hn)
  have he : (fun n : ℕ => ∫ z in roundAnnulus (-(n : ℝ)) b,
      energy u z + u z * laplace u z) =ᶠ[atTop]
      (fun n : ℕ => normalFlux (logPullback u) (2 * Real.pi) b -
        normalFlux (logPullback u) (2 * Real.pi) (-(n : ℝ))) := by
    filter_upwards [hn.eventually_le_atBot b] with n hnb
    exact roundAnnulus_green hu _ b hnb
  have h := tendsto_nhds_unique_of_eventuallyEq hbulk hflux he
  simpa only [sub_zero] using h

/-- The disk boundary flux equals the original harmonic field's actual area energy. -/
theorem roundDisk_harmonic_energy {u : Plane → ℝ} (hu : ContDiff ℝ 2 u) (b : ℝ)
    (hharm : ∀ z ∈ roundDisk b, laplace u z = 0) :
    normalFlux (logPullback u) (2 * Real.pi) b = ∫ z in roundDisk b, energy u z := by
  rw [← roundDisk_green hu b]
  apply setIntegral_congr_fun (isCompact_roundDisk b).measurableSet
  intro z hz
  change energy u z + u z * laplace u z = energy u z
  rw [hharm z hz, mul_zero, add_zero]

/-- Positivity follows from the actual disk Green theorem, with no supplied positivity law. -/
theorem roundDisk_harmonic_flux_nonneg {u : Plane → ℝ} (hu : ContDiff ℝ 2 u) (b : ℝ)
    (hharm : ∀ z ∈ roundDisk b, laplace u z = 0) :
    0 ≤ normalFlux (logPullback u) (2 * Real.pi) b := by
  rw [roundDisk_harmonic_energy hu b hharm]
  exact setIntegral_nonneg (isCompact_roundDisk b).measurableSet (fun z _ => energy_nonneg u z)

end ArithCoh.Archimedean.WentworthCollar
end
