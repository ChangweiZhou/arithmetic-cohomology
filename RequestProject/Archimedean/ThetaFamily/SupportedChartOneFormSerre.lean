module

public import RequestProject.Archimedean.ThetaFamily.SupportedChartOneForm
public import RequestProject.Archimedean.ThetaFamily.AbelCharacterSerreIntegral

/-!
# Exact Serre localization of a supported actual chart one-form

The constructed original Dolbeault class is paired against an actual
complementary holomorphic section. Its genuine transition law cancels the
original line coefficient in the one-form transition, leaving the actual
Jacobian density. The established finite-partition change-of-variables
theorem then gives the literal single-chart integral, with the positive
factor `2i`. No covariance, localization identity, or primitive is supplied
as an assumption.

-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Topology Distributions ComplexConjugate

namespace ArithCoh.Archimedean.ThetaFamily

/-- A compact chart test times a coefficient continuous on its chart is
integrable, even when that coefficient has no regularity outside the chart. -/
theorem supportedChartTest_mul_integrable {Ω : Opens ℂ} (u : 𝓓(Ω, ℂ))
    {F : ℂ → ℂ} (hF : ContinuousOn F Ω) : Integrable (fun z => u z * F z) := by
  have hc : Continuous (fun z => u z * F z) := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z ∈ tsupport u
    · exact u.contDiff.continuous.continuousAt.mul
        (hF.continuousAt (Ω.isOpen.mem_nhds (u.tsupport_subset hz)))
    · apply (continuousAt_const (y := (0 : ℂ))).congr_of_eventuallyEq
      exact (notMem_tsupport_iff_eventuallyEq.mp hz).mono (fun w hw => by
        change u w = 0 at hw
        simp only [hw, zero_mul])
  exact hc.integrable_of_hasCompactSupport u.hasCompactSupport.mul_right

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance supportedChartOneFormSerrePointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

/-- The actual analytic Serre pairing of the constructed original class is
the literal one-chart oriented integral. The partition, area density, and
line metric are the existing actual inputs to the global pairing. -/
theorem supportedChartOneForm_serrePairing_eq_integral
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (i : ComplexFibreLineFrameChartIndex C σ L)
    (u : 𝓓(complexFibreLineFrameTarget C σ hSmooth L i, ℂ))
    (s : ComplexFibreComplementaryHolomorphicSections C σ hSmooth L) :
    complexFibreIntegratedAnalyticSerrePairing C σ hSmooth L P A H
      (complexFibreOpenFormDolbeaultClass C σ hSmooth L
        (supportedChartOneForm C σ hSmooth L i u)) s =
      ∫ z : ℂ, ((2 : ℂ) * Complex.I) * u z * s.val i z := by
  classical
  let α := supportedChartOneForm C σ hSmooth L i u
  let q : ComplexFibreLineFrameChartIndex C σ L → ℂ → ℂ := fun j z =>
    ((2 : ℂ) * Complex.I) *
      complexFibreOriginalFormCoefficient C σ hSmooth L α j z * s.val j z
  have hself : ∀ z, q i z = ((2 : ℂ) * Complex.I) * u z * s.val i z := by
    intro z
    dsimp only [q, α]
    rw [supportedChartOneForm_originalCoefficient_self]
  have hcov : ∀ j k z, z ∈ ((complexFibreLineFrameChart C σ hSmooth L j).symm.trans
      (complexFibreLineFrameChart C σ hSmooth L k)).source →
      q j z = Complex.normSq (deriv
        ((complexFibreLineFrameChart C σ hSmooth L j).symm.trans
          (complexFibreLineFrameChart C σ hSmooth L k)) z) •
        q k (((complexFibreLineFrameChart C σ hSmooth L j).symm.trans
          (complexFibreLineFrameChart C σ hSmooth L k)) z) := by
    intro j k z hz
    have hg := complexFibreLineFrameCoefficient_ne_zero C σ hSmooth L j k z hz
    dsimp only [q]
    rw [complexFibreOriginalFormCoefficient_transition C σ hSmooth L α j k hz,
      s.property.2.1 j k z hz]
    simp only [Complex.real_smul, Complex.normSq_eq_conj_mul_self, Complex.star_def]
    field_simp [hg]
    <;> ring
  have htarget : ∀ j z, z ∉ (complexFibreLineFrameChart C σ hSmooth L j).target →
      q j z = 0 := by
    intro j z hz
    simp only [q, complexFibreOriginalFormCoefficient, dif_neg hz, mul_zero, zero_mul]
  have hsupport : ∀ j z, z ∈ (complexFibreLineFrameChart C σ hSmooth L j).target →
      (complexFibreLineFrameChart C σ hSmooth L j).symm z ∉
        (complexFibreLineFrameChart C σ hSmooth L i).source → q j z = 0 := by
    intro j z _hz hp
    have hzero := supportedChartOneForm_originalCoefficient_zero_off_compact
      C σ hSmooth L i u j z
      (fun hk => hp (complexFibreGlobalChartTestCompact_subset C σ hSmooth L i u hk))
    dsimp only [q, α]
    rw [hzero, mul_zero, zero_mul]
  have hint : ∀ j : P.frames, Integrable (fun z =>
      P.weight j ((complexFibreLineFrameChart C σ hSmooth L i).symm z) • q i z) := by
    intro j
    have hF : ContinuousOn (fun z =>
        (P.weight j ((complexFibreLineFrameChart C σ hSmooth L i).symm z) : ℂ) *
          (((2 : ℂ) * Complex.I) * s.val i z))
        (complexFibreLineFrameTarget C σ hSmooth L i) :=
      (Complex.continuous_ofReal.comp_continuousOn (P.smooth j i).continuousOn).mul
        (continuousOn_const.mul (s.property.1 i).continuousOn)
    have hi := supportedChartTest_mul_integrable u hF
    convert hi using 1
    funext z
    rw [hself]
    simp only [Complex.real_smul]
    ring
  rw [abelSerrePairing_smoothClass_eq_integral]
  calc
    _ = ∑ j : P.frames, ∫ z : ℂ,
        complexFibrePartitionChartWeight C σ hSmooth L P j z • q j.val z := by
      apply Finset.sum_congr rfl
      intro j _
      apply integral_congr_ae
      exact Eventually.of_forall (fun z => by simp only [q, α, Complex.real_smul])
    _ = ∫ z : ℂ, q i z :=
      complexFibreFrameDensity_integral_localization C σ hSmooth L P i q
        hcov htarget hsupport hint
    _ = ∫ z : ℂ, ((2 : ℂ) * Complex.I) * u z * s.val i z :=
      integral_congr_ae (Eventually.of_forall hself)

end ArithCoh.Archimedean.ThetaFamily
