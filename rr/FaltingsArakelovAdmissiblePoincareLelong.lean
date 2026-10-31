import FaltingsArakelovAdmissibleGreen
import RequestProject.Archimedean.ChartLogNormTranslatedTestPairing
import RequestProject.Archimedean.ComplexFibreBorelChartIntegral
import RequestProject.Archimedean.ComplexFibreCompact

/-! # G04 completed: the chart Poincaré–Lelong formula (arch lane, M14 follow-up)

`arakelovChartLogPoincareLelong_holds` proves the named Prop `ArakelovChartLogPoincareLelong`
of rr/FaltingsArakelovAdmissibleGreen.lean: for the canonical coordinate `z_p` at `p` and every
smooth `φ` supported in its chart, `∫ log|z_p - z_p(p)| · Δ_F φ dμ_A = -φ(p)`.

Proof: the integrand is the Borel chart extension of its chart representative
(`complexFibreBorelChartExtension_integral`), the area weight cancels against the chart
coefficient `-(2π A)⁻¹ Δ_Euclid` of `Δ_F` (`complexFibreSmoothScalarFaltingsLaplacian_in_chart`),
and the flat charge `∫ log|z-a| Δ ψ = 2π ψ(a)` is HEAD `chartLogNormAtTestPairing_laplacian`,
applied to the compactly supported chart test `ψ = φ ∘ z_p⁻¹` (extended by zero).

Consequence: `arakelovGreenFramedMetric_admissible_uncond` — the Green metric on `O(D)` is
d6-admissible of degree `deg D`, unconditionally (any smooth area density `A`).
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Filter MeasureTheory Set
open ArithCoh.Curves ArithCoh.Archimedean
open scoped Topology Classical ContDiff Distributions
namespace ArithCoh.Faltings.RiemannRochConstruction

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance arakelovPLPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
local instance arakelovPLPointMeasurableSpace :
    MeasurableSpace (ComplexRationalPoint C σ) := borel (ComplexRationalPoint C σ)
local instance arakelovPLPointBorelSpace :
    BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩

variable
  (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))

local notation "Pt" => ComplexRationalPoint C σ
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "LF" => complexFibreSmoothScalarFaltingsLaplacian C σ hSmooth A

/-- **Chart Poincaré–Lelong**, proved. -/
theorem arakelovChartLogPoincareLelong_holds : ArakelovChartLogPoincareLelong C σ hSmooth P A := by
  intro p φ hφ
  let j := complexFibreCanonicalUnitFrameChart C σ p
  let Φ := complexFibreLineFrameChart C σ hSmooth O j
  change tsupport φ.val ⊆ Φ.source at hφ
  change Integrable (fun q => ((Real.log ‖Φ q - Φ p‖ : ℝ) : ℂ) * (LF φ).val q) _ ∧
    (∫ q, ((Real.log ‖Φ q - Φ p‖ : ℝ) : ℂ) * (LF φ).val q ∂_) = -φ.val p
  set a := Φ p with ha
  haveI : CompactSpace Pt := complexRationalPoint_compactSpace C σ
  have hpS : p ∈ Φ.source := complexFibreLineFrameChart_mem_source C σ hSmooth O j
  have haT : a ∈ Φ.target := Φ.map_source hpS
  have hKc : IsCompact (tsupport φ.val) := (isClosed_tsupport _).isCompact
  set S := Φ '' tsupport φ.val with hSdef
  have hS : IsCompact S := hKc.image_of_continuousOn (Φ.continuousOn.mono hφ)
  have hSt : S ⊆ Φ.target := by
    rintro _ ⟨q, hq, rfl⟩
    exact Φ.map_source (hφ hq)
  have hout : ∀ z ∈ Φ.target, z ∉ S → Φ.symm z ∉ tsupport φ.val :=
    fun z hz hzS h => hzS ⟨_, h, Φ.right_inv hz⟩
  -- the chart test `ψ = φ ∘ Φ⁻¹`, extended by zero
  let ψf : ℂ → ℂ := Φ.target.indicator (fun z => φ.val (Φ.symm z))
  have hψ_eq : ∀ z ∈ Φ.target,
      ψf =ᶠ[𝓝 z] complexFibreScalarInChart C σ hSmooth φ.val j.center := by
    intro z hz
    filter_upwards [Φ.open_target.mem_nhds hz] with w hw
    simp only [ψf, Set.indicator_of_mem hw]
    rfl
  have hψ_zero : ∀ z ∉ S, ψf =ᶠ[𝓝 z] fun _ => (0 : ℂ) := by
    intro z hz
    filter_upwards [hS.isClosed.isOpen_compl.mem_nhds hz] with w hw
    by_cases hwt : w ∈ Φ.target
    · simp only [ψf, Set.indicator_of_mem hwt]
      exact image_eq_zero_of_notMem_tsupport (hout w hwt hw)
    · simp only [ψf, Set.indicator_of_notMem hwt]
  have hψsmooth : ContDiff ℝ ∞ ψf := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ S
    · have hzt := hSt hz
      exact (complexFibreScalarInChart_contDiffAt C σ hSmooth φ.val j.center z φ.property
        hzt.1).congr_of_eventuallyEq (hψ_eq z hzt)
    · exact contDiffAt_const.congr_of_eventuallyEq (hψ_zero z hz)
  have hsupp : tsupport ψf ⊆ S := by
    apply closure_minimal _ hS.isClosed
    intro z hz
    by_contra h
    exact hz (hψ_zero z h).self_of_nhds
  let Ω : Opens ℂ := ⟨Φ.target, Φ.open_target⟩
  let ψ : 𝓓(Ω, ℂ) :=
    { toFun := ψf
      contDiff' := hψsmooth
      hasCompactSupport' := hS.of_isClosed_subset (isClosed_tsupport _) hsupp
      tsupport_subset' := hsupp.trans hSt }
  -- the chart representative of the integrand
  let qpw : ℂ → Pt := Φ.target.piecewise Φ.symm (fun _ => p)
  have hqpw : Measurable qpw :=
    Φ.symm.continuousOn.measurable_piecewise continuousOn_const Φ.open_target.measurableSet
  let g : ℂ → ℂ := Φ.target.indicator
    (fun z => ((Real.log ‖z - a‖ : ℝ) : ℂ) * (LF φ).val (qpw z))
  have hLFc : Continuous (LF φ).val := complexFibreSmoothScalar_continuous C σ hSmooth _
  have hF : (fun q => ((Real.log ‖Φ q - a‖ : ℝ) : ℂ) * (LF φ).val q) =
      complexFibreBorelChartExtension C σ hSmooth O j g := by
    funext q
    by_cases hq : q ∈ Φ.source
    · rw [complexFibreBorelChartExtension_apply C σ hSmooth O j g hq]
      have hqt := Φ.map_source hq
      change _ = g (Φ q)
      simp only [g]
      rw [Set.indicator_of_mem hqt]
      simp only [qpw]
      rw [Set.piecewise_eq_of_mem _ _ _ hqt, Φ.left_inv hq]
    · rw [complexFibreBorelChartExtension_eq_zero C σ hSmooth O j g hq,
        arakelovFaltingsLaplacian_eq_zero_of_notMem_tsupport (A := A) φ q (fun h => hq (hφ h)),
        mul_zero]
  have hgzero : ∀ z, z ∉ S → g z = 0 := by
    intro z hz
    by_cases hzt : z ∈ Φ.target
    · simp only [g, qpw, Set.indicator_of_mem hzt, Set.piecewise_eq_of_mem _ _ _ hzt]
      rw [arakelovFaltingsLaplacian_eq_zero_of_notMem_tsupport (A := A) φ _ (hout z hzt hz),
        mul_zero]
    · simp only [g, Set.indicator_of_notMem hzt]
  have hlogm : Measurable (fun z : ℂ => ((Real.log ‖z - a‖ : ℝ) : ℂ)) :=
    Complex.measurable_ofReal.comp (Real.measurable_log.comp (measurable_id.sub_const a).norm)
  have hgm : Measurable g :=
    (hlogm.mul (hLFc.measurable.comp hqpw)).indicator Φ.open_target.measurableSet
  have hgi : Integrable g := by
    have hlog : IntegrableOn (fun z : ℂ => ((Real.log ‖z - a‖ : ℝ) : ℂ)) S :=
      (chartLogNormAt_locallyIntegrable a).integrableOn_isCompact hS
    have hc : ContinuousOn (fun z => (LF φ).val (Φ.symm z)) S :=
      hLFc.comp_continuousOn (Φ.continuousOn_symm.mono hSt)
    have h1 := hlog.mul_continuousOn hc hS
    have h2 : IntegrableOn g S := h1.congr_fun (fun z hz => by
      have hzt := hSt hz
      simp only [g, qpw, Set.indicator_of_mem hzt, Set.piecewise_eq_of_mem _ _ _ hzt]) hS.measurableSet
    exact h2.integrable_of_forall_notMem_eq_zero hgzero
  refine ⟨?_, ?_⟩
  · rw [hF]
    exact complexFibreBorelChartExtension_integrable C σ hSmooth O P A j g hgm hgi S hS hSt hgzero
  rw [hF, complexFibreBorelChartExtension_integral C σ hSmooth O P A j g hgm hgi S hS hSt hgzero]
  have hpt : ∀ z, (A.weight j z : ℂ) * g z =
      -(2 * (Real.pi : ℂ))⁻¹ * (chartLogNormAt a z * chartLaplacian Ω ψ z) := by
    intro z
    rw [chartLog_chartLaplacian_eq_localEuclideanLaplacian]
    by_cases hzt : z ∈ Φ.target
    · simp only [g, qpw, Set.indicator_of_mem hzt, Set.piecewise_eq_of_mem _ _ _ hzt]
      have hc := complexFibreSmoothScalarFaltingsLaplacian_in_chart C σ hSmooth A φ j z hzt
      change (LF φ).val (Φ.symm z) = _ at hc
      rw [hc, ← chartClassical_laplacian_congr (hψ_eq z hzt)]
      have hA : (A.weight j z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (A.positive j z hzt).ne'
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      change _ = _ * (((Real.log ‖z - a‖ : ℝ) : ℂ) * _)
      field_simp
      rfl
    · have hzS : z ∉ S := fun h => hzt (hSt h)
      simp only [g, Set.indicator_of_notMem hzt, mul_zero]
      change (0 : ℂ) = _ * (_ * localEuclideanLaplacian ψf z)
      rw [chartClassical_laplacian_congr (hψ_zero z hzS), chartClassical_laplacian_const,
        mul_zero, mul_zero]
  simp_rw [hpt]
  rw [integral_const_mul]
  have hcharge := chartLogNormAtTestPairing_laplacian a ψ
  change (∫ z, chartLogNormAt a z * chartLaplacian Ω ψ z) = _ at hcharge
  rw [hcharge]
  have hψa : ψ a = φ.val p := by
    change Φ.target.indicator (fun z => φ.val (Φ.symm z)) a = φ.val p
    rw [Set.indicator_of_mem haT]
    change φ.val (Φ.symm (Φ p)) = _
    rw [Φ.left_inv hpS]
  rw [hψa]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

/-- **G04 through d6, unconditional**: the Green metric on `O(D)` is admissible of degree
`deg D`, for every smooth area density `A`. -/
theorem arakelovGreenFramedMetric_admissible_uncond
    (hConnected : PreconnectedSpace (ComplexRationalPoint C σ)) (D : Pt →₀ ℤ) :
    (arakelovGreenFramedMetric C σ hSmooth P A hConnected D).AdmissibleOfDegree P A
      (arakelovDivisorDegree D) :=
  arakelovGreenFramedMetric_admissibleOfDegree C σ hSmooth P A hConnected
    (arakelovChartLogPoincareLelong_holds C σ hSmooth P A) D

end ArithCoh.Faltings.RiemannRochConstruction
