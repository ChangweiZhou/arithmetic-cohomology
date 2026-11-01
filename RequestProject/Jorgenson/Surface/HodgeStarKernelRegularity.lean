module

public import RequestProject.Jorgenson.Surface.HodgeStarPairing
public import RequestProject.Jorgenson.Surface.HodgeStarAdjointCutoffCancellation
public import RequestProject.Jorgenson.Surface.HodgeStarFormL2SmoothReconstruction
public import RequestProject.Jorgenson.Surface.HodgeStarAbstract
public import RequestProject.Jorgenson.Surface.AtlasPort.AdjointMetricRecovery
public import RequestProject.Jorgenson.Surface.AtlasPort.IntegratedWeakAdjoint
public import RequestProject.Archimedean.ChartDpartialWeakCore
public import RequestProject.Archimedean.ChartWeakDbarDivision

/-!
# Weakly harmonic `(0,1)`-forms are smooth

On any `LineAtlas`, if `y` is in the domain of the Hilbert adjoint of the actual closed
Dolbeault operator with `∂̄* y = 0`, then `y` is the image of an original smooth `(0,1)`-form
(`adjoint_kernel_smooth`).

Proof (ported from the X_σ stack, `ComplexFibreIntegratedAdjointLocalization`,
`ComplexFibreHarmonicOneLocalRegularity`, `ComplexFibreIntegratedAdjointSmoothRegularity`, with the
algebraic global chart tests replaced by `complexFibreGlobalChartTestSection`): testing the adjoint
equation against the global lifts of `χᵢ t` gives the local weak equation
`∂(χᵢ Hᵢ yᵢ) = (∂χᵢ) Hᵢ yᵢ`; conjugation, the cutoff cancellation and the weak Weyl lemma
make `Hᵢ conj yᵢ` holomorphic where `χᵢ > 0`, and the form reconstruction glues the local smooth
representatives.
-/

@[expose] public noncomputable section

open Set MeasureTheory Filter Metric TopologicalSpace
open scoped InnerProductSpace ComplexConjugate ContDiff Distributions Topology

set_option linter.unusedSectionVars false

namespace ArithCoh.Archimedean.AtlasPort.HodgeStar

open ArithCoh.Archimedean ArithCoh.Archimedean.AtlasPort

/-- The two genuine test functions may have different prescribed open supports. -/
theorem chartTestL2_inner_mixed' {Ω Ω' : Opens ℂ}
    (f : 𝓓(Ω, ℂ)) (g : 𝓓(Ω', ℂ)) :
    inner ℂ (chartTestL2 f) (chartTestL2 g) = ∫ z, star (f z) * g z := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coeFn_chartTestL2 f, coeFn_chartTestL2 g] with z hf hg
  change inner ℂ (chartTestL2 f z) (chartTestL2 g z) = star (f z) * g z
  rw [hf, hg]
  simp only [RCLike.inner_apply, Complex.star_def, mul_comm]

theorem chartTest_conj_mul_integrable' {Ω : Opens ℂ} (t : 𝓓(Ω, ℂ))
    {F : ℂ → ℂ} (hF : ContinuousOn F Ω) : Integrable (fun z => star (t z) * F z) := by
  have hc : Continuous (fun z => star (t z) * F z) := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z ∈ tsupport t
    · exact (continuous_star.comp t.contDiff.continuous).continuousAt.mul
        (hF.continuousAt (Ω.isOpen.mem_nhds (t.tsupport_subset hz)))
    · apply (continuousAt_const (y := (0 : ℂ))).congr_of_eventuallyEq
      exact (notMem_tsupport_iff_eventuallyEq.mp hz).mono (fun w hw => by
        change t w = 0 at hw
        simp only [hw, star_zero, zero_mul])
  exact hc.integrable_of_hasCompactSupport
    ((t.hasCompactSupport.comp_left (g := star) (star_zero ℂ)).mul_right)

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] {𝔛 : LineAtlas 𝔐}
  (P : ComplexFibreFiniteFramePartition 𝔛) (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)

/-- The literal test `χᵢ t`, supported in the actual selected frame target. -/
def adjointPlaneCutoffTest (i : P.frames) (t : 𝓓((⊤ : Opens ℂ), ℂ)) :
    𝓓(complexFibreLineFrameTarget 𝔛 i.val, ℂ) :=
  chartSupportedComplexCoefficientTest
    (complexFibrePartitionComplexWeightTest 𝔛 P i) t t.contDiff.contDiffOn

theorem adjointPlaneCutoffTest_apply (i : P.frames) (t : 𝓓((⊤ : Opens ℂ), ℂ)) (z : ℂ) :
    adjointPlaneCutoffTest P i t z = (complexFibrePartitionChartWeight 𝔛 P i z : ℂ) * t z := rfl

/-- Reality of the partition converts its dbar into its partial. -/
theorem partitionComplexWeightTest_dpartial (i : P.frames) (z : ℂ) :
    chartDpartial _ (complexFibrePartitionComplexWeightTest 𝔛 P i) z =
      star (localDbar (complexFibrePartitionComplexWeightTest 𝔛 P i) z) := by
  have hc : chartConj _ (complexFibrePartitionComplexWeightTest 𝔛 P i) =
      complexFibrePartitionComplexWeightTest 𝔛 P i := by
    apply TestFunction.ext
    intro w
    change star ((complexFibrePartitionChartWeight 𝔛 P i w : ℝ) : ℂ) =
      (complexFibrePartitionChartWeight 𝔛 P i w : ℂ)
    simp only [Complex.star_def, Complex.conj_ofReal]
  rw [chartDpartial_eq_conj_dbar_conj, hc, chartConj_apply, chartDbar_apply]

theorem adjointPlaneCutoffTest_dbar (i : P.frames) (t : 𝓓((⊤ : Opens ℂ), ℂ)) (z : ℂ) :
    localDbar (adjointPlaneCutoffTest P i t) z =
      localDbar (complexFibrePartitionComplexWeightTest 𝔛 P i) z * t z +
        (complexFibrePartitionChartWeight 𝔛 P i z : ℂ) * localDbar t z :=
  localDbar_mul
    ((complexFibrePartitionComplexWeightTest 𝔛 P i).contDiff.differentiable (by simp) z)
    (t.contDiff.differentiable (by simp) z)

/-- The two local terms of the pairing of `∂̄(lift χᵢ t)` with a smooth form. -/
theorem adjointFormCutoff_pairing_smooth (i : P.frames) (t : 𝓓((⊤ : Opens ℂ), ℂ))
    (η : complexFibreOpenSmoothLineOneSubmodule 𝔛 ⊤) :
    inner ℂ
      (complexFibreSmoothFormToL2 𝔛 P H
        (complexFibreOpenLineDbar 𝔛 ⊤
          (complexFibreGlobalChartTestSection 𝔛 i.val (adjointPlaneCutoffTest P i t))))
      (complexFibreSmoothFormToL2 𝔛 P H η) =
      inner ℂ (chartTestL2 t)
        (complexFibreFormL2AdjointCutoffError 𝔛 P H i (complexFibreSmoothFormToL2 𝔛 P H η)) +
      inner ℂ (chartTestL2 (chartDbar ⊤ t))
        (complexFibreFormL2MetricCutoff 𝔛 P H i (complexFibreSmoothFormToL2 𝔛 P H η)) := by
  rw [complexFibreSmoothFormToL2_inner, formPairing_globalChartTestSection_dbar_left,
    complexFibreFormL2AdjointCutoffError_ofSmooth, complexFibreFormL2MetricCutoff_ofSmooth,
    chartTestL2_inner_mixed', chartTestL2_inner_mixed']
  rw [← integral_add
    (chartTest_conj_mul_integrable' t
      (complexFibreFormAdjointCutoffTest 𝔛 P H i η).contDiff.continuous.continuousOn)
    (chartTest_conj_mul_integrable' (chartDbar ⊤ t)
      (chartMulRealCoefficient (H.weight i.val) (H.smooth i.val)
        (complexFibrePartitionFormTest 𝔛 P i η)).contDiff.continuous.continuousOn)]
  apply integral_congr_ae
  filter_upwards [] with z
  rw [chartDbar_apply, adjointPlaneCutoffTest_dbar, complexFibreFormAdjointCutoffTest_apply,
    partitionComplexWeightTest_dpartial, chartMulRealCoefficient_apply,
    complexFibrePartitionFormTest_eq_weight_original, chartDbar_apply]
  simp only [star_add, star_mul, Complex.real_smul, Complex.star_def, Complex.conj_ofReal]
  ring

theorem adjointFormCutoff_pairing (i : P.frames) (t : 𝓓((⊤ : Opens ℂ), ℂ))
    (η : ComplexFibreFormL2 𝔛 P H) :
    inner ℂ
      (complexFibreSmoothFormToL2 𝔛 P H
        (complexFibreOpenLineDbar 𝔛 ⊤
          (complexFibreGlobalChartTestSection 𝔛 i.val (adjointPlaneCutoffTest P i t)))) η =
      inner ℂ (chartTestL2 t) (complexFibreFormL2AdjointCutoffError 𝔛 P H i η) +
      inner ℂ (chartTestL2 (chartDbar ⊤ t)) (complexFibreFormL2MetricCutoff 𝔛 P H i η) := by
  apply (complexFibreSmoothFormToL2_denseRange 𝔛 P H).induction_on
    (p := fun η => inner ℂ
      (complexFibreSmoothFormToL2 𝔛 P H
        (complexFibreOpenLineDbar 𝔛 ⊤
          (complexFibreGlobalChartTestSection 𝔛 i.val (adjointPlaneCutoffTest P i t)))) η =
      inner ℂ (chartTestL2 t) (complexFibreFormL2AdjointCutoffError 𝔛 P H i η) +
      inner ℂ (chartTestL2 (chartDbar ⊤ t)) (complexFibreFormL2MetricCutoff 𝔛 P H i η)) η
  · exact isClosed_eq (continuous_const.inner continuous_id)
      ((continuous_const.inner (complexFibreFormL2AdjointCutoffError 𝔛 P H i).continuous).add
        (continuous_const.inner (complexFibreFormL2MetricCutoff 𝔛 P H i).continuous))
  · exact adjointFormCutoff_pairing_smooth P H i t

/-- A weakly harmonic form satisfies the local weak `∂`-equation with the cutoff error. -/
theorem adjoint_kernel_hasWeakDpartial {y : ComplexFibreFormL2 𝔛 P H}
    (hy : (y, 0) ∈ (complexFibreIntegratedDbarOperator 𝔛 P A H).adjoint.graph) (i : P.frames) :
    ChartHasWeakDpartial (complexFibreFormL2MetricCutoff 𝔛 P H i y)
      (complexFibreFormL2AdjointCutoffError 𝔛 P H i y) := by
  intro t
  let s : ComplexFibreLineEnergySection 𝔛 P A H :=
    (complexFibreLineEnergySectionEquiv 𝔛 P A H).symm
      (complexFibreGlobalChartTestSection 𝔛 i.val (adjointPlaneCutoffTest P i t))
  have h := (mem_adjoint_graph_iff (complexFibreIntegratedDbarOperator_denseDomain 𝔛 P A H)
    y 0).mp hy ⟨complexFibreLineL2Embedding 𝔛 P A H s,
      complexFibreLineL2Embedding_mem_dbarDomain 𝔛 P A H s⟩
  rw [complexFibreIntegratedDbarOperator_onSmooth, inner_zero_left] at h
  have hf := congrArg (starRingEnd ℂ) (adjointFormCutoff_pairing P H i t y)
  simp only [map_add, inner_conj_symm] at hf
  change inner ℂ y (complexFibreLineL2SmoothDbar 𝔛 P H A s) = _ at hf
  rw [← h] at hf
  have hn : chartTestL2 (-(chartDbar ⊤ t)) = -chartTestL2 (chartDbar ⊤ t) :=
    (chartTestL2Linear ⊤).map_neg (chartDbar ⊤ t)
  rw [hn, inner_neg_right]
  linear_combination -hf

/-- Reality of the partition weight gives the conjugated cancellation. -/
theorem adjointCutoffCancellation_conj_ae (i : P.frames) (η : ComplexFibreFormL2 𝔛 P H) :
    ∀ᵐ z ∂volume,
      complexFibrePartitionComplexWeightTest 𝔛 P i z *
        chartL2Conj (complexFibreFormL2AdjointCutoffError 𝔛 P H i η) z =
      localDbar (complexFibrePartitionComplexWeightTest 𝔛 P i) z *
        chartL2Conj (complexFibreFormL2MetricCutoff 𝔛 P H i η) z := by
  filter_upwards [complexFibreAdjointCutoffCancellation_ae 𝔛 P H i η,
    coeFn_chartL2Conj (complexFibreFormL2AdjointCutoffError 𝔛 P H i η),
    coeFn_chartL2Conj (complexFibreFormL2MetricCutoff 𝔛 P H i η)]
    with z hz hE hU
  rw [hE, hU]
  have he := congrArg star hz
  rw [partitionComplexWeightTest_dpartial] at he
  simp only [star_mul, star_star] at he
  have hc : star (complexFibrePartitionComplexWeightTest 𝔛 P i z) =
      complexFibrePartitionComplexWeightTest 𝔛 P i z := by
    change star ((complexFibrePartitionChartWeight 𝔛 P i z : ℝ) : ℂ) = _
    simp only [Complex.star_def, Complex.conj_ofReal]
    rfl
  rw [hc] at he
  simpa only [mul_comm] using he

/-- Local smooth representatives of the coordinates of a weakly harmonic form. -/
theorem adjoint_kernel_coordinate_locally {y : ComplexFibreFormL2 𝔛 P H}
    (hy : (y, 0) ∈ (complexFibreIntegratedDbarOperator 𝔛 P A H).adjoint.graph)
    (i : P.frames) {a : ℂ} (ha : a ∈ complexFibrePartitionPositiveTarget 𝔛 P i) :
    ∃ r > 0, ball a r ⊆ complexFibrePartitionPositiveTarget 𝔛 P i ∧
      ∃ f : ℂ → ℂ, ContDiff ℝ ∞ f ∧
        (∀ᵐ z ∂volume, z ∈ ball a r → f z = complexFibreFormL2FiniteCoordinates 𝔛 P H y i z) := by
  let η := y
  let U := complexFibrePartitionPositiveTarget 𝔛 P i
  let c := complexFibrePartitionComplexWeightTest 𝔛 P i
  let u := complexFibreFormL2MetricCutoff 𝔛 P H i η
  let e := complexFibreFormL2AdjointCutoffError 𝔛 P H i η
  have hc (z : ℂ) (hz : z ∈ U) : c z ≠ 0 := by
    change (complexFibrePartitionChartWeight 𝔛 P i z : ℂ) ≠ 0
    rw [complexFibrePartitionChartWeight_apply 𝔛 P i hz.1]
    exact Complex.ofReal_ne_zero.mpr hz.2.ne'
  have hweak : ChartHasWeakDbar (chartL2Conj u) (chartL2Conj e) :=
    (adjoint_kernel_hasWeakDpartial P A H hy i).conj
  have hcancel : ∀ᵐ z ∂volume, z ∈ U →
      c z * chartL2Conj e z = localDbar c z * chartL2Conj u z := by
    filter_upwards [adjointCutoffCancellation_conj_ae P H i η] with z hz
    exact fun _ => hz
  obtain ⟨r, hr, hrU, F, hF, _, hFeq⟩ :=
    (hweak.on U).exists_analytic_quotient_ae_eq_nhds U.isOpen c.contDiff.contDiffOn hc
      hcancel ha
  let f : ℂ → ℂ := fun z => c z * star (F z) / (H.weight i.val z : ℂ)
  have hH : ContDiffOn ℝ ∞ (fun z => (H.weight i.val z : ℂ)) (ball a r) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn
      ((H.smooth i.val).mono (fun z hz => (hrU hz).1))
  have hHne (z : ℂ) (hz : z ∈ ball a r) : (H.weight i.val z : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (H.positive i.val z (hrU hz).1).ne'
  have hf : ContDiffOn ℝ ∞ f (ball a r) := by
    simpa only [f, div_eq_mul_inv] using
      (c.contDiff.mul (Complex.conjCLE.toContinuousLinearMap.contDiff.comp hF)).contDiffOn.mul
        (hH.inv hHne)
  have hmetric : u =ᵐ[volume] fun z =>
      (complexFibrePartitionChartCompact 𝔛 P i).indicator
        (fun z => (H.weight i.val z : ℂ)) z *
      complexFibreFormL2CoordinateProjection 𝔛 P H i η z := by
    change complexFibreFormL2MetricCutoff 𝔛 P H i η =ᵐ[volume] _
    rw [complexFibreFormL2MetricCutoff_eq_multiplier]
    exact coeFn_chartL2CompactMultiplier _ _ _ _ _
  have hfeq : ∀ᵐ z ∂volume, z ∈ ball a r → f z =
      complexFibreFormL2FiniteCoordinates 𝔛 P H η i z := by
    filter_upwards [hFeq, coeFn_chartL2Conj u, hmetric] with z hz hconj hm
    intro hzB
    have hcz := hc z (hrU hzB)
    have hK : z ∈ complexFibrePartitionChartCompact 𝔛 P i := by
      apply complexFibrePartitionChartWeight_tsupport 𝔛 P i
      apply subset_tsupport
      intro hzero
      apply hcz
      change (complexFibrePartitionChartWeight 𝔛 P i z : ℂ) = 0
      rw [hzero, Complex.ofReal_zero]
    have hcstar : star (c z) = c z := by
      change star ((complexFibrePartitionChartWeight 𝔛 P i z : ℝ) : ℂ) = _
      simp only [Complex.star_def, Complex.conj_ofReal]
      rfl
    change c z * star (F z) / (H.weight i.val z : ℂ) = _
    rw [hz hzB, hconj, star_div₀, star_star, hcstar, hm, indicator_of_mem hK]
    change c z * (((H.weight i.val z : ℂ) *
      complexFibreFormL2CoordinateProjection 𝔛 P H i η z) / c z) /
        (H.weight i.val z : ℂ) =
      complexFibreFormL2CoordinateProjection 𝔛 P H i η z
    field_simp [hcz, hHne z hzB]
  obtain ⟨s, hs, hsr, f', hf', _, hff'⟩ :=
    exists_smoothCompactSupport_eqOn_ball isOpen_ball (mem_ball_self hr) hf
  refine ⟨s, hs, hsr.trans hrU, f', hf', ?_⟩
  filter_upwards [hfeq] with z hz
  intro hzB
  exact (hff' hzB).trans (hz (hsr hzB))

/-- **Weakly harmonic `(0,1)`-forms are smooth.** -/
theorem adjoint_kernel_smooth {y : ComplexFibreFormL2 𝔛 P H}
    (hy : (y, 0) ∈ (complexFibreIntegratedDbarOperator 𝔛 P A H).adjoint.graph) :
    ∃ fm : complexFibreOpenSmoothLineOneSubmodule 𝔛 ⊤, complexFibreSmoothFormToL2 𝔛 P H fm = y := by
  obtain ⟨s, hs⟩ := complexFibreFormL2_exists_smooth_of_locally_smooth_coordinates 𝔛 P H y
    (fun i z hz => by
      obtain ⟨r, hr, hrU, f, hf, heq⟩ := adjoint_kernel_coordinate_locally P A H hy i hz
      exact ⟨ball z r, isOpen_ball, mem_ball_self hr, hrU, f, hf.contDiffOn,
        (ae_restrict_iff' isOpen_ball.measurableSet).mpr heq⟩)
  exact ⟨s, hs⟩

end ArithCoh.Archimedean.AtlasPort.HodgeStar
