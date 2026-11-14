module
public import RequestProject.Jorgenson.Degeneration.SpinRadialCorrectedInitial
public import RequestProject.Jorgenson.Degeneration.SpinRadialL2JointMeasurability

/-! # Literal local Volterra corrections are strongly measurable L² time curves -/
@[expose] public noncomputable section
open MeasureTheory Filter Topology Set
namespace ArithCoh.Jorgenson.Degeneration.Spin
open ArithCoh.Archimedean

def spinRadialCorrectionLocalKernel (ℓ k t x y : ℝ) : ℂ :=
  if t ∈ Ioc 0 (spinRadialResidualTime ℓ k) then
    measureHeatParametrixTail (volume : Measure ℝ)
      (fun s a b => (radialGaussianKernel s a b : ℂ)) (spinRadialResidualKernel ℓ k) 0 t x y else 0

def spinRadialCorrectionEvolution (ℓ k : ℝ) (hℓ : ℓ ≠ 0) (t : ℝ) : RadialL2 →L[ℂ] RadialL2 :=
  if h : t ∈ Ioc 0 (spinRadialResidualTime ℓ k) then
    (spinRadialCorrectionSchur ℓ k hℓ t h.1 h.2).operator else 0

theorem spinRadialCorrectionLocalKernel_measurable (ℓ k : ℝ) (hℓ : ℓ ≠ 0) :
    Measurable (fun p : ℝ × ℝ × ℝ => spinRadialCorrectionLocalKernel ℓ k p.1 p.2.1 p.2.2) := by
  let F (n : ℕ) (p : ℝ × ℝ × ℝ) : ℂ :=
    if p.1 ∈ Ioc 0 (spinRadialResidualTime ℓ k) then
      measureHeatParametrixTerm (volume : Measure ℝ)
        (fun s a b => (radialGaussianKernel s a b : ℂ)) (spinRadialResidualKernel ℓ k) n p.1 p.2.1 p.2.2 else 0
  have hm (n : ℕ) : Measurable (F n) := by
    exact (measurable_measureHeatConvolution volume spinRadialFreeGaussian_envelope
      (envelope_measureHeatLeftSignedResidual volume (spinRadialResidualConstant_pos ℓ k).le
        (spinRadialResidual_envelope ℓ k hℓ) n)).piecewise
      (measurableSet_Ioc.preimage measurable_fst) measurable_const
  apply measurable_of_tendsto_metrizable
    (fun n => Finset.measurable_sum (Finset.range n) (fun j _ => hm j))
  apply tendsto_pi_nhds.mpr
  intro p
  by_cases hp : p.1 ∈ Ioc 0 (spinRadialResidualTime ℓ k)
  · simpa only [F, if_pos hp, spinRadialCorrectionLocalKernel, measureHeatParametrixTail, Nat.add_zero] using
      (spinRadialCorrectionTerms_summable ℓ k hℓ hp.1 hp.2 p.2.1 p.2.2).hasSum.tendsto_sum_nat
  · simp only [F, if_neg hp, Finset.sum_const_zero, spinRadialCorrectionLocalKernel]
    exact tendsto_const_nhds

theorem spinRadialCorrectionEvolution_ae (ℓ k : ℝ) (hℓ : ℓ ≠ 0) (t : ℝ) (u : RadialL2) :
    (spinRadialCorrectionEvolution ℓ k hℓ t u : ℝ → ℂ) =ᵐ[volume]
      fun x => ∫ y, spinRadialCorrectionLocalKernel ℓ k t x y * u y := by
  by_cases h : t ∈ Ioc 0 (spinRadialResidualTime ℓ k)
  · simpa only [spinRadialCorrectionEvolution, dif_pos h, spinRadialCorrectionLocalKernel, if_pos h,
      spinRadialCorrectionSchur, measureHeatParametrixSchurKernel] using
      (spinRadialCorrectionSchur ℓ k hℓ t h.1 h.2).coeFn_toL2 u
  · simpa only [spinRadialCorrectionEvolution, dif_neg h, ContinuousLinearMap.zero_apply,
      spinRadialCorrectionLocalKernel, if_neg h, zero_mul, integral_zero] using
      (Lp.coeFn_zero ℂ 2 (volume : Measure ℝ))

theorem spinRadialCorrectionEvolution_stronglyMeasurable (ℓ k : ℝ) (hℓ : ℓ ≠ 0) (u : RadialL2) :
    StronglyMeasurable (fun t => spinRadialCorrectionEvolution ℓ k hℓ t u) := by
  apply radialL2_stronglyMeasurable_of_joint
    (fun t => spinRadialCorrectionEvolution ℓ k hℓ t u)
    (fun t x => ∫ y, spinRadialCorrectionLocalKernel ℓ k t x y * u y)
  · have hm : Measurable (fun p : (ℝ × ℝ) × ℝ =>
        spinRadialCorrectionLocalKernel ℓ k p.1.1 p.1.2 p.2 * u p.2) :=
      ((spinRadialCorrectionLocalKernel_measurable ℓ k hℓ).comp
        (show Measurable (fun p : (ℝ × ℝ) × ℝ => (p.1.1, p.1.2, p.2)) from by fun_prop)).mul
        ((Lp.stronglyMeasurable u).measurable.comp measurable_snd)
    exact hm.stronglyMeasurable.integral_prod_right'.measurable
  · exact fun t => spinRadialCorrectionEvolution_ae ℓ k hℓ t u

end ArithCoh.Jorgenson.Degeneration.Spin
