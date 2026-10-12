module

public import RequestProject.Archimedean.WentworthLogPolarRadialEnergyIntegral
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

set_option autoImplicit false

/-!
# Angular integration of the actual smooth log-polar radial estimate

Both integrations are genuine interval Lebesgue integrals. The boundary
difference is evaluated on the same original Cartesian field at two
actual radii; the inner integral is the genuine squared gradient in
logarithmic coordinates, with no supplied boundary operator.

The first theorem integrates the previously proved raywise Cauchy bound
over the entire physical angular period. The second uses Fubini on the
compact rectangle, retaining the order of integrations explicitly.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthCollar

open MeasureTheory Set

/-- The squared radial boundary variation of an actual real C² field,
integrated over a full 2π period, is bounded by its genuine log-polar
energy. No periodicity or harmonicity hypothesis is needed here. -/
theorem logPullback_angular_radial_difference_sq_le_energy
    {u : Plane → ℝ} (hu : ContDiff ℝ 2 u)
    (a b : ℝ) (hab : a < b) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      (logPullback u (b, θ) - logPullback u (a, θ)) ^ 2) ≤
      (b - a) * (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ∫ t in a..b, energy (logPullback u) (t, θ)) := by
  have hW : Continuous (logPullback u) := (contDiff_logPullback hu).continuous
  have hEnergy : Continuous (energy (logPullback u)) :=
    continuous_energy (contDiff_logPullback hu)
  have hLeft : Continuous (fun θ : ℝ =>
      (logPullback u (b, θ) - logPullback u (a, θ)) ^ 2) :=
    ((hW.comp (continuous_const.prodMk continuous_id)).sub
      (hW.comp (continuous_const.prodMk continuous_id))).pow 2
  have hSwap : Continuous (fun p : Plane => energy (logPullback u) (p.2, p.1)) :=
    hEnergy.comp (continuous_snd.prodMk continuous_fst)
  have hInner : Continuous (fun θ : ℝ =>
      ∫ t in a..b, energy (logPullback u) (t, θ)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun θ t : ℝ => energy (logPullback u) (t, θ)) hSwap a b
  have hRight : Continuous (fun θ : ℝ =>
      (b - a) * (∫ t in a..b, energy (logPullback u) (t, θ))) :=
    continuous_const.mul hInner
  have hBound (θ : ℝ) :
      (logPullback u (b, θ) - logPullback u (a, θ)) ^ 2 ≤
        (b - a) * (∫ t in a..b, energy (logPullback u) (t, θ)) := by
    have hRadial :=
      logPullback_radial_difference_sq_le_cartesian_energy hu a b θ hab
    have hIdent :
        (∫ t in a..b, Real.exp (2 * t) * energy u (logPolar (t, θ))) =
        (∫ t in a..b, energy (logPullback u) (t, θ)) := by
      apply intervalIntegral.integral_congr
      intro t _
      exact (energy_logPullback (hu.differentiable (by norm_num)) (t, θ)).symm
    rwa [hIdent] at hRadial
  calc
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      (logPullback u (b, θ) - logPullback u (a, θ)) ^ 2) ≤
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (b - a) * (∫ t in a..b, energy (logPullback u) (t, θ)) := by
            apply intervalIntegral.integral_mono_on
              (show (0 : ℝ) ≤ 2 * Real.pi by positivity)
              (hLeft.intervalIntegrable _ _) (hRight.intervalIntegrable _ _)
            intro θ _
            exact hBound θ
    _ = (b - a) * (∫ θ in (0 : ℝ)..(2 * Real.pi),
          ∫ t in a..b, energy (logPullback u) (t, θ)) := by
      rw [intervalIntegral.integral_const_mul]

/-- Actual Fubini interchange on a compact smooth log-polar collar.
The proof uses continuity and integrability of the *derived*
Cartesian/log-polar energy density, not an integrability premise. -/
theorem logPullback_angular_radial_energy_fubini
    {u : Plane → ℝ} (hu : ContDiff ℝ 2 u)
    (a b : ℝ) (hab : a ≤ b) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      ∫ t in a..b, energy (logPullback u) (t, θ)) =
        ∫ t in a..b, ∫ θ in (0 : ℝ)..(2 * Real.pi),
          energy (logPullback u) (t, θ) := by
  have hEnergy : Continuous (energy (logPullback u)) :=
    continuous_energy (contDiff_logPullback hu)
  have hBig : IntegrableOn (energy (logPullback u))
      (Icc a b ×ˢ Icc (0 : ℝ) (2 * Real.pi)) :=
    hEnergy.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hIncl :
      uIoc a b ×ˢ uIoc (0 : ℝ) (2 * Real.pi) ⊆
        Icc a b ×ˢ Icc (0 : ℝ) (2 * Real.pi) := by
    intro p hp
    rcases hp with ⟨ht, hθ⟩
    simp only [uIoc_of_le hab,
      uIoc_of_le (show (0 : ℝ) ≤ 2 * Real.pi by positivity)] at ht hθ
    exact ⟨Ioc_subset_Icc_self ht, Ioc_subset_Icc_self hθ⟩
  have hProd : IntegrableOn (energy (logPullback u))
      (uIoc a b ×ˢ uIoc (0 : ℝ) (2 * Real.pi)) :=
    hBig.mono_set hIncl
  have hTheta : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hIntegrable : Integrable (energy (logPullback u))
      ((volume.restrict (Ioc a b)).prod
        (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi)))) := by
    simpa only [Measure.prod_restrict, ← Measure.volume_eq_prod,
      uIoc_of_le hab, uIoc_of_le hTheta, IntegrableOn] using hProd
  simp_rw [intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_of_le hTheta]
  exact (integral_integral_swap
    (f := fun t θ => energy (logPullback u) (t, θ)) hIntegrable).symm

/-- The preceding angular estimate is therefore an actual *bulk* energy
bound, integrated over both the angle and the logarithmic radius. -/
theorem logPullback_angular_difference_sq_le_bulk_energy
    {u : Plane → ℝ} (hu : ContDiff ℝ 2 u)
    (a b : ℝ) (hab : a < b) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      (logPullback u (b, θ) - logPullback u (a, θ)) ^ 2) ≤
      (b - a) * (∫ t in a..b, ∫ θ in (0 : ℝ)..(2 * Real.pi),
        energy (logPullback u) (t, θ)) := by
  calc
    _ ≤ (b - a) * (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ∫ t in a..b, energy (logPullback u) (t, θ)) :=
      logPullback_angular_radial_difference_sq_le_energy hu a b hab
    _ = _ := by rw [logPullback_angular_radial_energy_fubini hu a b hab.le]

end ArithCoh.Archimedean.WentworthCollar
end
