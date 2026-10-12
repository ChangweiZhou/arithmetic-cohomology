module

public import RequestProject.Archimedean.WentworthBilinearSmallFlux
public import RequestProject.Archimedean.WentworthDiskExhaustion

set_option autoImplicit false

/-! Actual bilinear disk Green identity and symmetry of the genuine harmonic boundary flux. -/

@[expose] public noncomputable section
namespace ArithCoh.Archimedean.WentworthCollar
open MeasureTheory Set Filter
open scoped Topology

private theorem continuous_mixedGreenIntegrand {u v : Plane → ℝ} (hu : ContDiff ℝ 2 u)
    (hv : ContDiff ℝ 2 v) : Continuous (fun z => mixedEnergy u v z + u z * laplace v z) := by
  have he : Continuous (mixedEnergy u v) :=
    ((contDiff_dx hu).continuous.mul (contDiff_dx hv).continuous).add
      ((contDiff_dy hu).continuous.mul (contDiff_dy hv).continuous)
  have hxx : Continuous (dx (dx v)) :=
    ((contDiff_dx hv).continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hyy : Continuous (dy (dy v)) :=
    ((contDiff_dy hv).continuous_fderiv (by norm_num)).clm_apply continuous_const
  exact he.add (hu.continuous.mul (hxx.add hyy))

/-- The actual bilinear first Green identity on the whole round disk. -/
theorem roundDisk_bilinear_green {u v : Plane → ℝ} (hu : ContDiff ℝ 2 u)
    (hv : ContDiff ℝ 2 v) (b : ℝ) :
    (∫ z in roundDisk b, mixedEnergy u v z + u z * laplace v z) =
      mixedNormalFlux (logPullback u) (logPullback v) (2 * Real.pi) b := by
  have hn : Tendsto (fun n : ℕ => -(n : ℝ)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
  have hbulk := tendsto_integral_roundAnnulus_nat (continuous_mixedGreenIntegrand hu hv) b
  have hc : Tendsto (fun _ : ℕ => mixedNormalFlux (logPullback u) (logPullback v) (2 * Real.pi) b)
      atTop (𝓝 (mixedNormalFlux (logPullback u) (logPullback v) (2 * Real.pi) b)) := tendsto_const_nhds
  have hflux := hc.sub ((tendsto_mixedNormalFlux_logPullback_atBot hu hv).comp hn)
  have he : (fun n : ℕ => ∫ z in roundAnnulus (-(n : ℝ)) b,
      mixedEnergy u v z + u z * laplace v z) =ᶠ[atTop]
      (fun n : ℕ => mixedNormalFlux (logPullback u) (logPullback v) (2 * Real.pi) b -
        mixedNormalFlux (logPullback u) (logPullback v) (2 * Real.pi) (-(n : ℝ))) := by
    filter_upwards [hn.eventually_le_atBot b] with n hnb
    exact roundAnnulus_bilinear_green hu hv _ b hnb
  have h := tendsto_nhds_unique_of_eventuallyEq hbulk hflux he
  simpa only [sub_zero] using h

/-- If the second original field is harmonic, its mixed normal pairing is the
actual gradient pairing integrated over the disk. -/
theorem roundDisk_mixed_harmonic_energy {u v : Plane → ℝ} (hu : ContDiff ℝ 2 u)
    (hv : ContDiff ℝ 2 v) (b : ℝ) (hvH : ∀ z ∈ roundDisk b, laplace v z = 0) :
    mixedNormalFlux (logPullback u) (logPullback v) (2 * Real.pi) b =
      ∫ z in roundDisk b, mixedEnergy u v z := by
  rw [← roundDisk_bilinear_green hu hv b]
  apply setIntegral_congr_fun (isCompact_roundDisk b).measurableSet
  intro z hz
  change mixedEnergy u v z + u z * laplace v z = mixedEnergy u v z
  rw [hvH z hz, mul_zero, add_zero]

/-- Symmetry of actual harmonic normal data is derived from actual disk geometry. -/
theorem roundDisk_harmonic_mixedFlux_symm {u v : Plane → ℝ} (hu : ContDiff ℝ 2 u)
    (hv : ContDiff ℝ 2 v) (b : ℝ)
    (huH : ∀ z ∈ roundDisk b, laplace u z = 0) (hvH : ∀ z ∈ roundDisk b, laplace v z = 0) :
    mixedNormalFlux (logPullback u) (logPullback v) (2 * Real.pi) b =
      mixedNormalFlux (logPullback v) (logPullback u) (2 * Real.pi) b := by
  rw [roundDisk_mixed_harmonic_energy hu hv b hvH, roundDisk_mixed_harmonic_energy hv hu b huH]
  apply setIntegral_congr_fun (isCompact_roundDisk b).measurableSet
  intro z _
  exact mixedEnergy_symm u v z

end ArithCoh.Archimedean.WentworthCollar
end
