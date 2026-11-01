module
public import RequestProject.Jorgenson.Degeneration.SpinRadialPositiveDysonSchur
public import RequestProject.Jorgenson.Degeneration.SpinRadialL2JointMeasurability

/-! Actual measurable L2 trajectories of the constructed Gaussian series. -/
@[expose] public noncomputable section
open MeasureTheory
namespace ArithCoh.Jorgenson.Degeneration.Spin

def radialPositiveDysonEvolution (ℓ k : ℝ) (hℓ : ℓ ≠ 0) (t : ℝ) : RadialL2 →L[ℂ] RadialL2 :=
  if ht : 0 < t then radialPositiveDysonOperator ℓ k hℓ t ht else 0

theorem radialPositiveDysonEvolution_positive (ℓ k : ℝ) (hℓ : ℓ ≠ 0) {t : ℝ} (ht : 0 < t) :
    radialPositiveDysonEvolution ℓ k hℓ t = radialPositiveDysonOperator ℓ k hℓ t ht := by
  rw [radialPositiveDysonEvolution,dif_pos ht]

theorem radialPositiveDysonKernel_nonpos_time (ℓ k : ℝ) {t : ℝ} (ht : t ≤ 0) (x y : ℝ) :
    radialPositiveDysonKernel ℓ k t x y = 0 := by
  simp only [radialPositiveDysonKernel,radialPositiveDysonTerm_nonpos_time ℓ k _ ht,tsum_zero,mul_zero]

theorem radialPositiveDysonEvolution_ae (ℓ k : ℝ) (hℓ : ℓ ≠ 0) (t : ℝ) (u : RadialL2) :
    (radialPositiveDysonEvolution ℓ k hℓ t u : ℝ → ℂ) =ᵐ[volume]
      fun x => ∫ y, (radialPositiveDysonKernel ℓ k t x y : ℂ) * u y := by
  by_cases ht : 0 < t
  · rw [radialPositiveDysonEvolution_positive ℓ k hℓ ht]
    exact radialPositiveDysonOperator_ae ℓ k hℓ t ht u
  · simpa only [radialPositiveDysonEvolution,dif_neg ht,ContinuousLinearMap.zero_apply,
      radialPositiveDysonKernel_nonpos_time ℓ k (le_of_not_gt ht),Complex.ofReal_zero,zero_mul,integral_zero]
      using (Lp.coeFn_zero ℂ 2 (volume : Measure ℝ))

theorem radialPositiveDysonEvolution_stronglyMeasurable (ℓ k : ℝ) (hℓ : ℓ ≠ 0) (u : RadialL2) :
    StronglyMeasurable (fun t => radialPositiveDysonEvolution ℓ k hℓ t u) := by
  apply radialL2_stronglyMeasurable_of_joint
    (fun t => radialPositiveDysonEvolution ℓ k hℓ t u)
    (fun t x => ∫ y, (radialPositiveDysonKernel ℓ k t x y : ℂ) * u y)
  · have hm : Measurable (fun p : (ℝ × ℝ) × ℝ =>
        (radialPositiveDysonKernel ℓ k p.1.1 p.1.2 p.2 : ℂ) * u p.2) :=
      ((Complex.continuous_ofReal.measurable.comp (radialPositiveDysonKernel_measurable ℓ k hℓ)).comp
        (show Measurable (fun p : (ℝ × ℝ) × ℝ => (p.1.1,p.1.2,p.2)) from by fun_prop)).mul
          ((Lp.stronglyMeasurable u).measurable.comp measurable_snd)
    exact hm.stronglyMeasurable.integral_prod_right'.measurable
  · exact fun t => radialPositiveDysonEvolution_ae ℓ k hℓ t u

theorem radialPositiveDysonEvolution_norm (ℓ k : ℝ) (hℓ : ℓ ≠ 0) {t : ℝ} (ht : 0 < t) (u : RadialL2) :
    ‖radialPositiveDysonEvolution ℓ k hℓ t u‖ ≤ Real.exp (t / 2) * ‖u‖ := by
  rw [radialPositiveDysonEvolution_positive ℓ k hℓ ht]
  exact ((radialPositiveDysonOperator ℓ k hℓ t ht).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right (radialPositiveDysonOperator_norm ℓ k hℓ t ht) (norm_nonneg u))

end ArithCoh.Jorgenson.Degeneration.Spin
