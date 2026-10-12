module

public import RequestProject.Archimedean.WentworthLogPolarAnnulusTraceEnergy

set_option autoImplicit false

/-!
# The true radial L² mass of a smooth real Cartesian field

This is the value-mass analogue of the existing energy change-of-variables
proof, but it retains the exp(2t) Jacobian rather than canceling it
conformally. The equality is on the actual round annulus, with the angular
seam removed only on a null set. The resulting inequality bounds the flat
cylinder value mass by a constant depending on the INNER radius.

All fields here are the literal real Cartesian functions, not prescribed
boundary values or an abstract Sobolev extension operator.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthCollar

open MeasureTheory Set

/-- A genuine real Cartesian field produces an angularly periodic squared
value density, retaining the polar Jacobian at fixed logarithmic radius. -/
theorem logPullback_weighted_sq_periodic
    (u : Plane → ℝ) (t : ℝ) :
    Function.Periodic
      (fun θ => Real.exp (2 * t) * (logPullback u (t, θ)) ^ 2)
      (2 * Real.pi) := by
  intro θ
  change Real.exp (2 * t) * logPullback u (t, θ + 2 * Real.pi) ^ 2 =
    Real.exp (2 * t) * logPullback u (t, θ) ^ 2
  have hp : logPullback u (t, θ + 2 * Real.pi) =
      logPullback u (t, θ) := logPullback_periodic u t θ
  rw [hp]

/-- The weighted value mass on one complete angular period is the same
on the injective polar strip; the original Cartesian periodicity is proved. -/
theorem logPullback_weighted_sq_full_period_eq_strip
    (u : Plane → ℝ) (t : ℝ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      Real.exp (2 * t) * (logPullback u (t, θ)) ^ 2) =
      ∫ θ in -Real.pi..Real.pi,
        Real.exp (2 * t) * (logPullback u (t, θ)) ^ 2 := by
  have hp := logPullback_weighted_sq_periodic u t
  convert hp.intervalIntegral_add_eq (0 : ℝ) (-Real.pi) using 1 <;> ring

/-- The actual Cartesian annulus squared value integral is the
exp(2t)-weighted cylinder squared mass, using proved geometric
Jacobian, the injective strip, angular periodicity, and Fubini. -/
theorem logPullback_weighted_sq_mass_eq_roundAnnulus
    (u : Plane → ℝ) (hu : ContDiff ℝ 2 u)
    (a b : ℝ) (hab : a ≤ b) :
    (∫ t in a..b, ∫ θ in (0 : ℝ)..(2 * Real.pi),
      Real.exp (2 * t) * (logPullback u (t, θ)) ^ 2) =
        ∫ z in roundAnnulus a b, (u z) ^ 2 := by
  let S : Set Plane := Icc a b ×ˢ Ioo (-Real.pi) Real.pi
  have hs : MeasurableSet S := measurableSet_Icc.prod measurableSet_Ioo
  have hstrip : S ⊆ logPolarStrip := by
    rintro p ⟨_, hp⟩
    exact ⟨Set.mem_univ _, hp⟩
  have hWeighted : Continuous (fun p : Plane =>
      Real.exp (2 * p.1) * (logPullback u p) ^ 2) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul
      ((contDiff_logPullback hu).continuous.pow 2)
  have hBig : IntegrableOn (fun p : Plane =>
      Real.exp (2 * p.1) * (logPullback u p) ^ 2)
      (Icc a b ×ˢ Icc (-Real.pi) Real.pi) :=
    hWeighted.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  have hSubset : S ⊆ Icc a b ×ˢ Icc (-Real.pi) Real.pi := by
    rintro p ⟨ht, hθ⟩
    exact ⟨ht, Ioo_subset_Icc_self hθ⟩
  have hInt : IntegrableOn (fun p : Plane =>
      Real.exp (2 * p.1) * (logPullback u p) ^ 2) S :=
    hBig.mono_set hSubset
  have hProd :
      (∫ p in S, Real.exp (2 * p.1) * (logPullback u p) ^ 2) =
      ∫ t in Icc a b, ∫ θ in Ioo (-Real.pi) Real.pi,
        Real.exp (2 * t) * (logPullback u (t, θ)) ^ 2 := by
    change (∫ p in Icc a b ×ˢ Ioo (-Real.pi) Real.pi,
      Real.exp (2 * p.1) * (logPullback u p) ^ 2) = _
    rw [Measure.volume_eq_prod ℝ ℝ]
    exact setIntegral_prod _ (by
      simpa only [Measure.volume_eq_prod ℝ ℝ] using hInt)
  have hAngle (t : ℝ) :
      (∫ θ in Ioo (-Real.pi) Real.pi,
        Real.exp (2 * t) * (logPullback u (t, θ)) ^ 2) =
      ∫ θ in -Real.pi..Real.pi,
        Real.exp (2 * t) * (logPullback u (t, θ)) ^ 2 := by
    rw [intervalIntegral.integral_of_le
      (show -Real.pi ≤ Real.pi by linarith [Real.pi_pos])]
    exact setIntegral_congr_set (Ioo_ae_eq_Ioc :
      Ioo (-Real.pi) Real.pi =ᵐ[volume] Ioc (-Real.pi) Real.pi)
  have hAngular :
      (∫ t in Icc a b, ∫ θ in Ioo (-Real.pi) Real.pi,
        Real.exp (2 * t) * (logPullback u (t, θ)) ^ 2) =
      ∫ t in Icc a b, ∫ θ in -Real.pi..Real.pi,
        Real.exp (2 * t) * (logPullback u (t, θ)) ^ 2 := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro t _
    exact hAngle t
  have hRadial :
      (∫ t in Icc a b, ∫ θ in -Real.pi..Real.pi,
        Real.exp (2 * t) * (logPullback u (t, θ)) ^ 2) =
      ∫ t in a..b, ∫ θ in -Real.pi..Real.pi,
        Real.exp (2 * t) * (logPullback u (t, θ)) ^ 2 := by
    rw [intervalIntegral.integral_of_le hab]
    exact (setIntegral_congr_set
      (Ioc_ae_eq_Icc : Ioc a b =ᵐ[volume] Icc a b)).symm
  have hArea :
      (∫ z in roundAnnulus a b, (u z) ^ 2) =
        ∫ p in S, Real.exp (2 * p.1) * (logPullback u p) ^ 2 := by
    calc
      _ = ∫ z in logPolar '' S, (u z) ^ 2 := by
        simpa only [S] using
          integral_roundAnnulus_eq_image a b (fun z : Plane => (u z) ^ 2)
      _ = _ := integral_image_logPolar S hs hstrip
        (fun z : Plane => (u z) ^ 2)
  calc
    (∫ t in a..b, ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Real.exp (2 * t) * (logPullback u (t, θ)) ^ 2) =
      ∫ t in a..b, ∫ θ in -Real.pi..Real.pi,
        Real.exp (2 * t) * (logPullback u (t, θ)) ^ 2 := by
        apply intervalIntegral.integral_congr
        intro t _
        exact logPullback_weighted_sq_full_period_eq_strip u t
    _ = ∫ p in S, Real.exp (2 * p.1) * (logPullback u p) ^ 2 :=
      (hProd.trans (hAngular.trans hRadial)).symm
    _ = ∫ z in roundAnnulus a b, (u z) ^ 2 := hArea.symm

/-- The angular squared mass of the actual smooth radial field,
integrated in logarithmic radius, is controlled by the physical
Euclidean annulus mass. This gives the exact missing exp(2a) factor. -/
theorem logPullback_unweighted_sq_mass_bound
    (u : Plane → ℝ) (hu : ContDiff ℝ 2 u)
    (a b : ℝ) (hab : a ≤ b) :
    Real.exp (2 * a) *
      (∫ t in a..b, ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (logPullback u (t, θ)) ^ 2) ≤
      ∫ z in roundAnnulus a b, (u z) ^ 2 := by
  have hSquare : Continuous (fun p : Plane => (logPullback u p) ^ 2) :=
    ((contDiff_logPullback hu).continuous.pow 2)
  have hAvg : Continuous (fun t : ℝ =>
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (logPullback u (t, θ)) ^ 2) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun t θ : ℝ => (logPullback u (t, θ)) ^ 2)
      hSquare 0 (2 * Real.pi)
  have hWeightedAvg : Continuous (fun t : ℝ =>
      Real.exp (2 * t) * (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (logPullback u (t, θ)) ^ 2)) := by
    fun_prop
  have hPoint (t : ℝ) (ht : t ∈ Icc a b) :
      Real.exp (2 * a) * (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (logPullback u (t, θ)) ^ 2) ≤
      Real.exp (2 * t) * (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (logPullback u (t, θ)) ^ 2) := by
    have hmass : 0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (logPullback u (t, θ)) ^ 2 :=
      intervalIntegral.integral_nonneg
        (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
        (fun θ _ => sq_nonneg _)
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (by linarith [ht.1] : 2 * a ≤ 2 * t)) hmass
  have hComp :
      (∫ t in a..b,
        Real.exp (2 * a) * (∫ θ in (0 : ℝ)..(2 * Real.pi),
          (logPullback u (t, θ)) ^ 2)) ≤
      (∫ t in a..b,
        Real.exp (2 * t) * (∫ θ in (0 : ℝ)..(2 * Real.pi),
          (logPullback u (t, θ)) ^ 2)) := by
    exact intervalIntegral.integral_mono_on hab
      ((continuous_const.mul hAvg).intervalIntegrable a b)
      (hWeightedAvg.intervalIntegrable a b) hPoint
  calc
    Real.exp (2 * a) *
      (∫ t in a..b, ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (logPullback u (t, θ)) ^ 2) =
      (∫ t in a..b, Real.exp (2 * a) *
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          (logPullback u (t, θ)) ^ 2)) := by
        rw [intervalIntegral.integral_const_mul]
    _ ≤ (∫ t in a..b, Real.exp (2 * t) *
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          (logPullback u (t, θ)) ^ 2)) := hComp
    _ = (∫ t in a..b, ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Real.exp (2 * t) * (logPullback u (t, θ)) ^ 2) := by
        apply intervalIntegral.integral_congr
        intro t _
        change Real.exp (2 * t) *
          (∫ θ in (0 : ℝ)..(2 * Real.pi), logPullback u (t, θ) ^ 2) =
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            Real.exp (2 * t) * logPullback u (t, θ) ^ 2
        rw [intervalIntegral.integral_const_mul]
    _ = _ := logPullback_weighted_sq_mass_eq_roundAnnulus u hu a b hab

end ArithCoh.Archimedean.WentworthCollar
end
