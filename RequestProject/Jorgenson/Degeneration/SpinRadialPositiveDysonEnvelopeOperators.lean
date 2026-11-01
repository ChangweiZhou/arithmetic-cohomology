module
public import RequestProject.Jorgenson.Degeneration.SpinRadialPositiveDysonWeightedEnvelope

/-! Concrete envelope slices act by the SAME shifted Gaussian and the actual
positive potential times the constructed series operator. -/
@[expose] public noncomputable section
open MeasureTheory
namespace ArithCoh.Jorgenson.Degeneration.Spin
open ArithCoh.Archimedean

theorem radialEnvelopeFamily_shifted_operator (M : ℝ) (hM : 0 ≤ M)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    (radialEnvelopeFamily (radialShiftedGaussianComplexKernel_envelope M hM) t).operator =
      radialShiftedGaussianEvolution M t := by
  let E := radialEnvelopeFamily (radialShiftedGaussianComplexKernel_envelope M hM) t
  have hE : E.kernel = radialShiftedGaussianComplexKernel M t :=
    radialEnvelopeFamily_kernel (radialShiftedGaussianComplexKernel_envelope M hM) ht ht1
  apply ContinuousLinearMap.ext
  intro u
  have ha := E.coeFn_toL2 u
  simp_rw [hE] at ha
  have hg := radialGaussianOperator_ae t ht u
  have hm := Lp.coeFn_smul (Real.exp (-M * t)) (radialGaussianEvolution t u)
  rw [radialGaussianEvolution_positive ht] at hm
  apply Lp.ext
  filter_upwards [ha,hg,hm] with x hax hgx hmx
  change E.operator u x = (Real.exp (-M * t) • radialGaussianEvolution t u : RadialL2) x
  rw [radialGaussianEvolution_positive ht]
  change E.operator u x = _ at hax
  rw [hax,hmx,Pi.smul_apply,hgx,Complex.real_smul]
  change (∫ y, ((Real.exp (-M * t) * radialGaussianKernel t x y : ℝ) : ℂ) * u y) = _
  simp_rw [Complex.ofReal_mul,mul_assoc]
  exact integral_const_mul _ _

theorem radialEnvelopeFamily_positiveDyson_weighted_operator (ℓ k : ℝ) (hℓ : ℓ ≠ 0)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (u : RadialL2) :
    (radialEnvelopeFamily (radialPositiveDysonWeightedKernel_envelope ℓ k hℓ) t).operator u =
      radialPositiveWeightMultiplier ℓ k hℓ (radialPositiveDysonEvolution ℓ k hℓ t u) := by
  let E := radialEnvelopeFamily (radialPositiveDysonWeightedKernel_envelope ℓ k hℓ) t
  have hE : E.kernel = radialPositiveDysonWeightedKernel ℓ k t :=
    radialEnvelopeFamily_kernel (radialPositiveDysonWeightedKernel_envelope ℓ k hℓ) ht ht1
  have ha := E.coeFn_toL2 u
  simp_rw [hE] at ha
  apply Lp.ext
  filter_upwards [ha,radialPositiveWeightMultiplier_ae ℓ k hℓ (radialPositiveDysonEvolution ℓ k hℓ t u),
    radialPositiveDysonEvolution_ae ℓ k hℓ t u] with x hax hwx hqx
  change E.operator u x = radialPositiveWeightMultiplier ℓ k hℓ (radialPositiveDysonEvolution ℓ k hℓ t u) x
  change E.operator u x = _ at hax
  rw [hax,hwx,hqx]
  change (∫ y, ((radialPositiveWeight ℓ k x : ℂ) * (radialPositiveDysonKernel ℓ k t x y : ℂ)) * u y) = _
  simp_rw [mul_assoc]
  exact integral_const_mul _ _

end ArithCoh.Jorgenson.Degeneration.Spin
