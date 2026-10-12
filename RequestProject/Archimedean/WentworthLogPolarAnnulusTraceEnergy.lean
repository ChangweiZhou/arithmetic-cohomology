module

public import RequestProject.Archimedean.WentworthRoundDiskRadialTraceEnergy
public import RequestProject.Archimedean.WentworthLogPolarAnnulus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

set_option autoImplicit false

/-!
# Exact Euclidean annulus energy behind the smooth trace difference

The inner/outer boundary traces are the existing genuine probability-Haar
L² classes. The right side is now the actual Cartesian Euclidean Dirichlet
energy on the round annulus, NOT an abstract operator model or an
unjustified conformal-invariance assumption.

The proof uses three already constructed geometric facts:
* the log-polar Jacobian with its exp(2t) density;
* omission of the measure-zero angular seam on (-π,π);
* periodicity of both actual log-polar partial derivatives.

In particular, it preserves the factors 2π and the two physical radii.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthCollar

open MeasureTheory Set

/-- The genuine log-polar Dirichlet density is angularly periodic:
this is derived from the actual field and its differentiated
periodicity, rather than assumed for an auxiliary energy function. -/
theorem logPullback_energy_periodic
    (u : Plane → ℝ) (hu : ContDiff ℝ 2 u) (t : ℝ) :
    Function.Periodic
      (fun θ => energy (logPullback u) (t, θ)) (2 * Real.pi) := by
  have hdiff : Differentiable ℝ (logPullback u) :=
    differentiable_logPullback (hu.differentiable (by norm_num))
  have hx := dx_periodic hdiff (2 * Real.pi) (logPullback_periodic u) t
  have hy := dy_periodic hdiff (2 * Real.pi) (logPullback_periodic u) t
  intro θ
  change dx (logPullback u) (t, θ + 2 * Real.pi) ^ 2 +
    dy (logPullback u) (t, θ + 2 * Real.pi) ^ 2 =
    dx (logPullback u) (t, θ) ^ 2 +
      dy (logPullback u) (t, θ) ^ 2
  have hxθ : dx (logPullback u) (t, θ + 2 * Real.pi) =
      dx (logPullback u) (t, θ) := hx θ
  have hyθ : dy (logPullback u) (t, θ + 2 * Real.pi) =
      dy (logPullback u) (t, θ) := hy θ
  rw [hxθ, hyθ]

/-- Integrating the actual density over the physical interval [0,2π]
is identical to integrating over the injective polar strip (-π,π).
The equality is exact, even though the change-of-variables chart
removes the angular seam. -/
theorem logPullback_energy_integral_full_period_eq_strip
    (u : Plane → ℝ) (hu : ContDiff ℝ 2 u) (t : ℝ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      energy (logPullback u) (t, θ)) =
      ∫ θ in -Real.pi..Real.pi,
        energy (logPullback u) (t, θ) := by
  have hp := logPullback_energy_periodic u hu t
  convert hp.intervalIntegral_add_eq (0 : ℝ) (-Real.pi) using 1 <;> ring

/-- Exact Fubini and polar-area identification for the actual Cartesian
energy on the *entire* round annulus. The two radial endpoints
may coincide; there is no lost factor exp(2t) or 2π. -/
theorem logPullback_double_energy_eq_roundAnnulus
    (u : Plane → ℝ) (hu : ContDiff ℝ 2 u)
    (a b : ℝ) (hab : a ≤ b) :
    (∫ t in a..b, ∫ θ in (0 : ℝ)..(2 * Real.pi),
      energy (logPullback u) (t, θ)) =
      ∫ z in roundAnnulus a b, energy u z := by
  let S : Set Plane := Icc a b ×ˢ Ioo (-Real.pi) Real.pi
  have hs : MeasurableSet S := measurableSet_Icc.prod measurableSet_Ioo
  have hstrip : S ⊆ logPolarStrip := by
    rintro p ⟨hp, hθ⟩
    exact ⟨Set.mem_univ _, hθ⟩
  have hEnergy : Continuous (energy (logPullback u)) :=
    continuous_energy (contDiff_logPullback hu)
  have hBig : IntegrableOn (energy (logPullback u))
      (Icc a b ×ˢ Icc (-Real.pi) Real.pi) :=
    hEnergy.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  have hSubset :
      S ⊆ Icc a b ×ˢ Icc (-Real.pi) Real.pi := by
    rintro p ⟨ht, hθ⟩
    exact ⟨ht, Ioo_subset_Icc_self hθ⟩
  have hInt : IntegrableOn (energy (logPullback u)) S :=
    hBig.mono_set hSubset
  have hProd :
      (∫ p in S, energy (logPullback u) p) =
      ∫ t in Icc a b, ∫ θ in Ioo (-Real.pi) Real.pi,
        energy (logPullback u) (t, θ) := by
    change (∫ p in Icc a b ×ˢ Ioo (-Real.pi) Real.pi,
      energy (logPullback u) p) = _
    rw [Measure.volume_eq_prod ℝ ℝ]
    exact setIntegral_prod (energy (logPullback u)) (by
      simpa only [Measure.volume_eq_prod ℝ ℝ] using hInt)
  have hAngle (t : ℝ) :
      (∫ θ in Ioo (-Real.pi) Real.pi,
        energy (logPullback u) (t, θ)) =
        ∫ θ in -Real.pi..Real.pi, energy (logPullback u) (t, θ) := by
    rw [intervalIntegral.integral_of_le
      (show -Real.pi ≤ Real.pi by linarith [Real.pi_pos])]
    exact setIntegral_congr_set (Ioo_ae_eq_Ioc :
      Ioo (-Real.pi) Real.pi =ᵐ[volume] Ioc (-Real.pi) Real.pi)
  have hAngular :
      (∫ t in Icc a b, ∫ θ in Ioo (-Real.pi) Real.pi,
        energy (logPullback u) (t, θ)) =
        ∫ t in Icc a b, ∫ θ in -Real.pi..Real.pi,
          energy (logPullback u) (t, θ) := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro t _
    exact hAngle t
  have hRadial :
      (∫ t in Icc a b, ∫ θ in -Real.pi..Real.pi,
        energy (logPullback u) (t, θ)) =
        ∫ t in a..b, ∫ θ in -Real.pi..Real.pi,
          energy (logPullback u) (t, θ) := by
    rw [intervalIntegral.integral_of_le hab]
    exact (setIntegral_congr_set
      (Ioc_ae_eq_Icc : Ioc a b =ᵐ[volume] Icc a b)).symm
  have hArea :
      (∫ z in roundAnnulus a b, energy u z) =
      ∫ p in S, energy (logPullback u) p := by
    calc
      _ = ∫ z in logPolar '' S, energy u z := by
        simpa only [S] using integral_roundAnnulus_eq_image a b (energy u)
      _ = _ := integral_energy_logPolar
        (hu.differentiable (by norm_num)) S hs hstrip
  calc
    (∫ t in a..b, ∫ θ in (0 : ℝ)..(2 * Real.pi),
      energy (logPullback u) (t, θ)) =
        ∫ t in a..b, ∫ θ in -Real.pi..Real.pi,
          energy (logPullback u) (t, θ) := by
            apply intervalIntegral.integral_congr
            intro t _
            exact logPullback_energy_integral_full_period_eq_strip u hu t
    _ = ∫ p in S, energy (logPullback u) p :=
      (hProd.trans (hAngular.trans hRadial)).symm
    _ = ∫ z in roundAnnulus a b, energy u z := hArea.symm

/-- The geometric Wentworth collar trace inequality, at the original
smooth Cartesian level, now has the *actual Euclidean annulus energy*
on its right-hand side. The boundary norm is probability-Haar L². -/
theorem roundDiskTrace_sub_norm_sq_le_annulusEnergy
    (u : Plane → ℝ) (hu : ContDiff ℝ 2 u)
    (a b : ℝ) (hab : a < b) :
    ‖roundDiskTrace u hu b - roundDiskTrace u hu a‖ ^ 2 ≤
      (2 * Real.pi)⁻¹ * ((b - a) *
        (∫ z in roundAnnulus a b, energy u z)) := by
  have h := roundDiskTrace_sub_norm_sq_le_logBulkEnergy u hu a b hab
  rwa [logPullback_double_energy_eq_roundAnnulus u hu a b hab.le] at h

/-- Zero inner trace gives the anchored smooth Sobolev estimate with
no abstract trace space or boundary operator as an input. -/
theorem roundDiskTrace_zero_anchor_norm_sq_le_annulusEnergy
    (u : Plane → ℝ) (hu : ContDiff ℝ 2 u)
    (a b : ℝ) (hab : a < b)
    (hzero : roundDiskTrace u hu a = 0) :
    ‖roundDiskTrace u hu b‖ ^ 2 ≤
      (2 * Real.pi)⁻¹ * ((b - a) *
        (∫ z in roundAnnulus a b, energy u z)) := by
  simpa only [hzero, sub_zero] using
    roundDiskTrace_sub_norm_sq_le_annulusEnergy u hu a b hab

end ArithCoh.Archimedean.WentworthCollar
end
