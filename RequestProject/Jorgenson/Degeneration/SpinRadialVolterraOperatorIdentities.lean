module
public import RequestProject.Jorgenson.Degeneration.SpinRadialConvolutionOperator
public import RequestProject.Jorgenson.Degeneration.SpinRadialVolterraKernelIdentities
public import RequestProject.Jorgenson.Degeneration.SpinRadialResolventForcing

/-! # Literal spin Volterra kernel identities hold as actual L² Bochner identities -/
@[expose] public noncomputable section
open MeasureTheory Filter Set
namespace ArithCoh.Jorgenson.Degeneration.Spin
open ArithCoh.Archimedean

theorem spinRadialCorrectionEvolution_integral_test (ℓ k : ℝ) (hℓ : ℓ ≠ 0)
    {t : ℝ} (ht : 0 < t) (hT : t ≤ spinRadialResidualTime ℓ k) (f : RadialTest) :
    spinRadialCorrectionEvolution ℓ k hℓ t (testL2 f) =
      ∫ s in Ioo 0 t, radialGaussianEvolution (t - s) (spinRadialResolventAction ℓ k hℓ s (testL2 f)) := by
  have hτ1 : spinRadialResidualTime ℓ k ≤ 1 := min_le_left _ _
  let A := radialEnvelopeFamily spinRadialFreeGaussian_envelope
  let B := radialEnvelopeFamily (spinRadialResolventKernel_envelope ℓ k hℓ)
  have hA (r : ℝ) (hr : 0 < r) (hrT : r ≤ spinRadialResidualTime ℓ k) :
      (A r).kernel = (fun x y => (radialGaussianKernel r x y : ℂ)) :=
    radialEnvelopeFamily_kernel spinRadialFreeGaussian_envelope hr (hrT.trans hτ1)
  have hB (r : ℝ) (hr : 0 < r) (hrT : r ≤ spinRadialResidualTime ℓ k) :
      (B r).kernel = spinRadialResolventKernel ℓ k r :=
    radialEnvelopeFamily_kernel (spinRadialResolventKernel_envelope ℓ k hℓ) hr hrT
  have hpq : IntegrableOn (fun s => (1 : ℝ) * (2 * spinRadialResidualConstant ℓ k / Real.sqrt s)) (Ioo 0 t) := by
    simpa only [one_mul, div_eq_mul_inv] using
      (integrableOn_chartHeatTime_inv_sqrt ht).const_mul (2 * spinRadialResidualConstant ℓ k)
  have hQ : IntegrableOn (fun s => (A (t - s)).operator ((B s).operator (testL2 f))) (Ioo 0 t) := by
    apply (spinRadialResolvent_heat_integrable ℓ k hℓ ht (testL2 f)).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    dsimp only [A, B]
    rw [radialEnvelopeFamily_gaussian_operator (sub_pos.mpr hs.2)
      (((sub_le_self t hs.1.le).trans hT).trans hτ1), radialEnvelopeFamily_resolvent_operator]
  have hh := radialHeatConvolution_operator_on_test
    (radialEnvelope_restrict_time spinRadialFreeGaussian_envelope hτ1)
    (spinRadialResolventKernel_envelope ℓ k hℓ) hT hpq A B hA hB
    (spinRadialCorrectionSchur ℓ k hℓ t ht hT)
    (spinRadialCorrectionSchur_kernel_convolution ℓ k hℓ ht hT) f hQ
  have hi : (∫ s in Ioo 0 t, (A (t - s)).operator ((B s).operator (testL2 f))) =
      ∫ s in Ioo 0 t, radialGaussianEvolution (t - s) (spinRadialResolventAction ℓ k hℓ s (testL2 f)) := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro s hs
    dsimp only [A, B]
    rw [radialEnvelopeFamily_gaussian_operator (sub_pos.mpr hs.2)
      (((sub_le_self t hs.1.le).trans hT).trans hτ1), radialEnvelopeFamily_resolvent_operator]
  rw [hi] at hh
  rw [spinRadialCorrectionEvolution, dif_pos (show t ∈ Ioc 0 (spinRadialResidualTime ℓ k) from ⟨ht, hT⟩)]
  exact hh

theorem spinRadialResolventAction_integral_test (ℓ k : ℝ) (hℓ : ℓ ≠ 0)
    {t : ℝ} (ht : 0 < t) (hT : t ≤ spinRadialResidualTime ℓ k) (f : RadialTest) :
    spinRadialResolventAction ℓ k hℓ t (testL2 f) =
      radialPotentialMultiplier ℓ k hℓ (radialGaussianEvolution t (testL2 f)) -
        ∫ s in Ioo 0 t, radialPotentialMultiplier ℓ k hℓ
          (radialGaussianEvolution (t - s) (spinRadialResolventAction ℓ k hℓ s (testL2 f))) := by
  have hτ1 : spinRadialResidualTime ℓ k ≤ 1 := min_le_left _ _
  let A := radialEnvelopeFamily (spinRadialResidual_constant_envelope ℓ k hℓ)
  let B := radialEnvelopeFamily (spinRadialResolventKernel_envelope ℓ k hℓ)
  have hA (r : ℝ) (hr : 0 < r) (hrT : r ≤ spinRadialResidualTime ℓ k) :
      (A r).kernel = spinRadialResidualKernel ℓ k r :=
    radialEnvelopeFamily_kernel (spinRadialResidual_constant_envelope ℓ k hℓ) hr (hrT.trans hτ1)
  have hB (r : ℝ) (hr : 0 < r) (hrT : r ≤ spinRadialResidualTime ℓ k) :
      (B r).kernel = spinRadialResolventKernel ℓ k r :=
    radialEnvelopeFamily_kernel (spinRadialResolventKernel_envelope ℓ k hℓ) hr hrT
  have hpq : IntegrableOn (fun s => radialPotentialBound ℓ k *
      (2 * spinRadialResidualConstant ℓ k / Real.sqrt s)) (Ioo 0 t) := by
    have hh : IntegrableOn (fun s : ℝ =>
        (radialPotentialBound ℓ k * (2 * spinRadialResidualConstant ℓ k)) * (Real.sqrt s)⁻¹) (Ioo 0 t) :=
      (integrableOn_chartHeatTime_inv_sqrt ht).const_mul
        (radialPotentialBound ℓ k * (2 * spinRadialResidualConstant ℓ k))
    simpa only [div_eq_mul_inv, mul_assoc] using hh
  have hQ : IntegrableOn (fun s => (A (t - s)).operator ((B s).operator (testL2 f))) (Ioo 0 t) := by
    apply (spinRadialResolvent_potential_heat_integrable ℓ k hℓ ht (testL2 f)).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    dsimp only [A, B]
    rw [radialEnvelopeFamily_residual_operator ℓ k hℓ (sub_pos.mpr hs.2)
      (((sub_le_self t hs.1.le).trans hT).trans hτ1), radialEnvelopeFamily_resolvent_operator]
  have hh := radialHeatConvolution_operator_on_test
    (radialEnvelope_restrict_time (spinRadialResidual_constant_envelope ℓ k hℓ) hτ1)
    (spinRadialResolventKernel_envelope ℓ k hℓ) hT hpq A B hA hB
    ((spinRadialResidualSchur ℓ k hℓ t ht).difference (spinRadialResolventSchur ℓ k hℓ t ht hT))
    (spinRadialResidualDifference_kernel_convolution ℓ k hℓ ht hT) f hQ
  have hi : (∫ s in Ioo 0 t, (A (t - s)).operator ((B s).operator (testL2 f))) =
      ∫ s in Ioo 0 t, radialPotentialMultiplier ℓ k hℓ
        (radialGaussianEvolution (t - s) (spinRadialResolventAction ℓ k hℓ s (testL2 f))) := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro s hs
    dsimp only [A, B]
    rw [radialEnvelopeFamily_residual_operator ℓ k hℓ (sub_pos.mpr hs.2)
      (((sub_le_self t hs.1.le).trans hT).trans hτ1), radialEnvelopeFamily_resolvent_operator]
  rw [hi, L2SchurKernel.difference_operator, ContinuousLinearMap.sub_apply,
    spinRadialResidual_operator ℓ k hℓ t ht, ← radialGaussianEvolution_positive ht] at hh
  have hPhi : (spinRadialResolventSchur ℓ k hℓ t ht hT).operator (testL2 f) =
      spinRadialResolventAction ℓ k hℓ t (testL2 f) := by
    rw [spinRadialResolventAction, dif_pos (show t ∈ Ioc 0 (spinRadialResidualTime ℓ k) from ⟨ht, hT⟩)]
  rw [hPhi] at hh
  calc
    _ = radialPotentialMultiplier ℓ k hℓ (radialGaussianEvolution t (testL2 f)) -
        (radialPotentialMultiplier ℓ k hℓ (radialGaussianEvolution t (testL2 f)) -
          spinRadialResolventAction ℓ k hℓ t (testL2 f)) := by abel
    _ = _ := by rw [hh]

end ArithCoh.Jorgenson.Degeneration.Spin
