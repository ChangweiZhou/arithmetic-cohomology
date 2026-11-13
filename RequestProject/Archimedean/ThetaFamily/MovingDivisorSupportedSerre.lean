import RequestProject.Archimedean.ThetaFamily.MovingDivisorCutoff
import RequestProject.Archimedean.ThetaFamily.MovingDivisorMultiplierCauchy
import RequestProject.Archimedean.ThetaFamily.AbelMovingPointSupportedIntegral
import RequestProject.Archimedean.ThetaFamily.ChosenChartDivisorLogCocycle

/-! The actual supported, oriented logarithmic integral. Its parameter derivative
is the original holomorphic coefficient, with the literal 2i and 2πi conventions. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField Set Metric MeasureTheory
open ArithCoh.Curves
open scoped Topology Distributions
namespace ArithCoh.Archimedean.ThetaFamily
open ChosenChartProduct

def movingDivisorSerreIntegral (r : ℝ) (hr : 0 < r) (f : ℂ → ℂ) (q : ℂ) : ℂ :=
  ∫ z : ℂ, ((2 : ℂ) * Complex.I) * movingDivisorCutoffDbar r hr z *
    divisorLogCocycle q z * f z

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (p : ComplexRationalPoint C σ)

/-- Support separation proves differentiation under this actual integral.
The shifted Cauchy identity fixes the positive divisor/Abel sign. -/
theorem movingDivisorSerreIntegral_hasDerivAt (r : ℝ) (hr : 0 < r)
    (hsub : ball (0 : ℂ) r ⊆ (complexFibreChosenChart C σ hSmooth p).chart.target)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (movingDivisorCutoffOpen r))
    {q : ℂ} (hq : ‖q‖ < r / 4) :
    HasDerivAt (movingDivisorSerreIntegral r hr f) (f q) q := by
  let D := chosenMovingDisk C σ hSmooth p r hr hsub
  let S := movingDivisorCutoffDbarSupport r hr
  let B : ℂ → ℂ := fun z => movingDivisorCutoffDbar r hr z * f z
  have hS := movingDivisorCutoffDbarSupport_isCompact r hr
  have hSD : S ⊆ D.movingPointAnnulus C σ hSmooth := by
    intro z hz
    have hz' := movingDivisorCutoffDbarSupport_subset_annulus r hr hz
    exact ⟨by simpa only [D, chosenMovingDisk, sub_zero] using hz'.1,
      by simpa only [D, chosenMovingDisk, mem_ball, dist_zero_right] using hz'.2⟩
  have hSΩ : S ⊆ movingDivisorCutoffOpen r := fun z hz =>
    (mem_movingDivisorCutoffOpen r z).mpr
      (movingDivisorCutoffDbarSupport_subset_annulus r hr hz).2
  have hB : ContinuousOn B S :=
    (movingDivisorCutoffDbar r hr).contDiff.continuous.continuousOn.mul
      (hf.continuousOn.mono hSΩ)
  have hq' : q ∈ ball D.center (D.radius / 4) := by
    simpa only [D, chosenMovingDisk, mem_ball, dist_zero_right] using hq
  have hd := D.movingPointLogIntegral_hasDerivAt C σ hSmooth hS hSD hB hq'
  have hzB (z : ℂ) (hz : z ∉ S) : B z = 0 := by
    simp only [B, movingDivisorCutoffDbar_eq_zero_of_notMem_support r hr hz, zero_mul]
  have hfun (w : ℂ) : movingDivisorSerreIntegral r hr f w =
      (Real.pi : ℂ)⁻¹ * ∫ z in S, B z * D.movingPointLogTransition C σ hSmooth w z := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun z hz => by rw [hzB z hz, zero_mul]), ← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun z => by
      dsimp only [movingDivisorSerreIntegral, B, D, chosenMovingDisk,
        AbelChartDisk.movingPointLogTransition, AbelChartDisk.movingPointTransition,
        divisorLogCocycle]
      simp only [sub_zero]
      field_simp)
  have hcoef : (Real.pi : ℂ)⁻¹ * (∫ z in S, B z * (-(z - q)⁻¹)) = f q := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun z hz => by rw [hzB z hz, zero_mul])]
    have hi : (∫ z : ℂ, B z * (-(z - q)⁻¹)) =
        -(∫ z : ℂ, (z - q)⁻¹ * B z) := by
      rw [← integral_neg]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun z => by dsimp only; ring)
    rw [hi]
    have hc := movingDivisor_multiplier_cauchy hf (movingDivisorCutoff r hr) q
    change (∫ z : ℂ, (z - q)⁻¹ * B z) = _ at hc
    rw [hc, movingDivisorCutoff_eq_one_of_norm_le r hr (by linarith)]
    have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp
  have hfinal := hd.const_mul (Real.pi : ℂ)⁻¹
  rw [hcoef] at hfinal
  exact hfinal.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun w => hfun w))

end ArithCoh.Archimedean.ThetaFamily
