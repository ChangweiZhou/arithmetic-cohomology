module
public import RequestProject.Jorgenson.Degeneration.SpinRadialPositiveDysonEnvelopeOperators
public import RequestProject.Jorgenson.Degeneration.SpinRadialPositiveDysonForcing
public import RequestProject.Jorgenson.Degeneration.SpinRadialConvolutionOperator

/-! The constructed literal positive-series kernel equation holds as a Bochner
identity on actual smooth compact tests in the original radial Hilbert space. -/
@[expose] public noncomputable section
open MeasureTheory Set
namespace ArithCoh.Jorgenson.Degeneration.Spin
open ArithCoh.Archimedean

theorem radialPositiveDysonEvolution_mild_test (ℓ k : ℝ) (hℓ : ℓ ≠ 0)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (f : RadialTest) :
    radialPositiveDysonEvolution ℓ k hℓ t (testL2 f) =
      radialShiftedGaussianEvolution (radialPotentialBound ℓ k) t (testL2 f) +
        ∫ s in (0 : ℝ)..t, radialShiftedGaussianEvolution (radialPotentialBound ℓ k) (t - s)
          (radialPositiveWeightMultiplier ℓ k hℓ (radialPositiveDysonEvolution ℓ k hℓ s (testL2 f))) := by
  let M := radialPotentialBound ℓ k
  have hM : 0 ≤ M := by dsimp [M,radialPotentialBound]; positivity
  let hK := radialShiftedGaussianComplexKernel_envelope M hM
  let hL := radialPositiveDysonWeightedKernel_envelope ℓ k hℓ
  let E := radialEnvelopeFamily hK
  let F := radialEnvelopeFamily hL
  have hE (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) : (E r).kernel = radialShiftedGaussianComplexKernel M r :=
    radialEnvelopeFamily_kernel hK hr hr1
  have hF (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) : (F r).kernel = radialPositiveDysonWeightedKernel ℓ k r :=
    radialEnvelopeFamily_kernel hL hr hr1
  let G := (radialPositiveDysonSchur ℓ k hℓ t ht).difference (E t)
  have hG (x y : ℝ) : G.kernel x y = measureHeatConvolution volume
      (radialShiftedGaussianComplexKernel M) (radialPositiveDysonWeightedKernel ℓ k) t x y := by
    change (radialPositiveDysonKernel ℓ k t x y : ℂ) - (E t).kernel x y = _
    rw [hE t ht ht1]
    exact radialPositiveDysonKernel_standard_convolution ℓ k hℓ ht x y
  have hpq : IntegrableOn (fun _ : ℝ => (1 : ℝ) * radialPositiveDysonEnvelopeConstant ℓ k) (Ioo 0 t) :=
    integrable_const _
  have hQ : IntegrableOn (fun s => (E (t - s)).operator ((F s).operator (testL2 f))) (Ioo 0 t) := by
    apply (radialPositiveDyson_shifted_forcing_integrable ℓ k hℓ t (testL2 f)).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    dsimp only [E,F]
    rw [radialEnvelopeFamily_shifted_operator M hM (sub_pos.mpr hs.2)
      ((sub_le_self t hs.1.le).trans ht1),radialEnvelopeFamily_positiveDyson_weighted_operator ℓ k hℓ hs.1 (hs.2.le.trans ht1)]
  have hh := radialHeatConvolution_operator_on_test hK hL ht1 hpq E F hE hF G hG f hQ
  have hi : (∫ s in Ioo 0 t, (E (t - s)).operator ((F s).operator (testL2 f))) =
      ∫ s in (0 : ℝ)..t, radialShiftedGaussianEvolution M (t - s)
        (radialPositiveWeightMultiplier ℓ k hℓ (radialPositiveDysonEvolution ℓ k hℓ s (testL2 f))) := by
    rw [intervalIntegral.integral_of_le ht.le,integral_Ioc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro s hs
    dsimp only [E,F]
    rw [radialEnvelopeFamily_shifted_operator M hM (sub_pos.mpr hs.2)
      ((sub_le_self t hs.1.le).trans ht1),radialEnvelopeFamily_positiveDyson_weighted_operator ℓ k hℓ hs.1 (hs.2.le.trans ht1)]
  rw [hi] at hh
  change ((radialPositiveDysonSchur ℓ k hℓ t ht).difference (E t)).operator (testL2 f) = _ at hh
  rw [L2SchurKernel.difference_operator,ContinuousLinearMap.sub_apply] at hh
  have he := radialEnvelopeFamily_shifted_operator M hM ht ht1
  change (E t).operator = radialShiftedGaussianEvolution M t at he
  rw [he] at hh
  rw [radialPositiveDysonEvolution_positive ℓ k hℓ ht]
  exact (sub_eq_iff_eq_add.mp hh).trans (by abel)

end ArithCoh.Jorgenson.Degeneration.Spin
