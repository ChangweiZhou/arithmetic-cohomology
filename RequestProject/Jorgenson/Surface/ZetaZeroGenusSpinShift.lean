module

public import RequestProject.Jorgenson.Surface.ZetaZeroGenusScalarShift

/-!
# The spin ζ(0)-shift of a plumbing pair (D6 normalization bridge, spin half)

* `spin_lineLog_eq`: for the spin line metric `H = A^{-1/2}`, the line-log heat coefficient is
  `−½` the area-log coefficient, hence `ζ_S(0) = areaLog/(48π) − h⁰` (`spin_zetaZero_eq`).
* `plumbingSpin_areaLog_eq`: the area-log coefficient of the plumbing fibre read in the spin
  (differential) atlas equals the one read in the metric atlas; by `plumbing_areaLog_locality`
  it is local.
* `plumbing_spinZetaZero_sub_base`: ζ_S(0)(fibre) − ζ_S(0)(base) = −(local shift)/2 − (h⁰ jump).
* `GeometricOneNodePair.spinZetaZeroShift_of_zeroModes`: `SpinZetaZeroShift` holds as soon as the
  spin zero-mode counts satisfy `SpinZeroModeShift` (eventual equality of the h⁰-differences);
  `spinZetaZeroShift_of_noZeroModes` for the case h⁰ = 0 on all fibres and bases.
-/

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory Function
open scoped ContDiff

set_option linter.unusedSectionVars false

namespace ArithCoh.Archimedean.AtlasPort.ZetaZeroGenus

open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.Conformal ArithCoh.Jorgenson.Degeneration.SpinGeometry
open ArithCoh.Archimedean.AtlasPort.AtlasIndependence
open ArithCoh.Jorgenson

/-! ### The spin line metric `A^{-1/2}` -/

section SpinMetric

variable {M : Type} [TopologicalSpace M] [CompactSpace M] [T2Space M]
  {S : ArithCoh.Jorgenson.Surface.FiniteHolAtlas M} (Q : SpinAtlas S)
  (A : AtlasMetric S.chart)

theorem spin_lineLogDensity (i : S.ι) {z : ℂ} (hz : z ∈ (S.chart i).target) :
    lineLogDensity (spinLineAtlas Q) (spinAnalyticMetric Q A) i z =
      (-1 / 2 : ℝ) * areaLogDensity (spinLineAtlas Q) (spinAnalyticArea Q A) i z := by
  unfold lineLogDensity areaLogDensity
  have hev : (fun w => Real.log ((spinAnalyticMetric Q A).weight i w)) =ᶠ[𝓝 z]
      (-1 / 2 : ℝ) • (fun w => Real.log ((spinAnalyticArea Q A).weight i w)) := by
    filter_upwards [(S.chart i).open_target.mem_nhds hz] with w hw
    have hp : 0 < A.weight i w := A.positive i w hw
    change Real.log (spinFrameMetric A i w) = (-1 / 2 : ℝ) * Real.log (A.weight i w)
    rw [spinFrameMetric, one_div, Real.log_inv, Real.log_sqrt hp.le]
    ring
  rw [chartLap_congr hev, chartLap_eq_laplacian, chartLap_eq_laplacian]
  have hc : ContDiffAt ℝ 2 (fun w => Real.log ((spinAnalyticArea Q A).weight i w)) z :=
    (((A.smooth i).contDiffAt ((S.chart i).open_target.mem_nhds hz)).log
      (A.positive i z hz).ne').of_le (WithTop.coe_le_coe.mpr le_top)
  rw [InnerProductSpace.laplacian_smul _ hc]
  rfl

/-- `lineLog = −½ areaLog` for the spin line metric. -/
theorem spin_lineLog_eq :
    complexFibrePartitionHeatLineLogIntegral (spinLineAtlas Q) (spinAnalyticPartition Q)
        (spinAnalyticMetric Q A) =
      ((-1 / 2 : ℝ) : ℂ) * complexFibrePartitionHeatAreaLogIntegral (spinLineAtlas Q)
        (spinAnalyticPartition Q) (spinAnalyticArea Q A) := by
  unfold complexFibrePartitionHeatLineLogIntegral complexFibrePartitionHeatAreaLogIntegral
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_const_mul]
  congr 1
  funext z
  by_cases hz : z ∈ (S.chart i.val).target
  · have h := spin_lineLogDensity Q A i.val hz
    unfold lineLogDensity areaLogDensity at h
    rw [h]
    push_cast
    ring
  · have h0 : complexFibrePartitionComplexWeightTest (spinLineAtlas Q) (spinAnalyticPartition Q)
        i z = 0 := by
      change ((complexFibrePartitionChartWeight _ _ i z : ℝ) : ℂ) = 0
      rw [complexFibrePartitionChartWeight, if_neg (by exact hz)]
      simp
    rw [h0]
    ring

/-- `ζ_S(0) = areaLog/(48π) − h⁰` for the spin Laplacian. -/
theorem spin_zetaZero_eq :
    Lemma62Surface.zetaZero (spinLineAtlas Q) (spinAnalyticPartition Q) (spinAnalyticArea Q A)
        (spinAnalyticMetric Q A) =
      (complexFibrePartitionHeatAreaLogIntegral (spinLineAtlas Q) (spinAnalyticPartition Q)
          (spinAnalyticArea Q A)).re / (48 * Real.pi) -
        (Nat.card (HeatZetaBridge.ZeroIndex
          (complexFibreIntegratedResolventBasisLaplacianEigenvalue (spinLineAtlas Q)
            (spinAnalyticPartition Q) (spinAnalyticArea Q A) (spinAnalyticMetric Q A))) : ℝ) := by
  rw [zetaZero_eq_coefficients, spin_lineLog_eq, Complex.re_ofReal_mul]
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

end SpinMetric

/-! ### The spin base and the scalar base have the same area-log coefficient -/

section Base

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
  (S : ArithCoh.Jorgenson.Surface.FiniteHolAtlas X)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X))) (Q : SpinAtlas S)

theorem spinBase_areaLog_eq :
    complexFibrePartitionHeatAreaLogIntegral (spinLineAtlas Q) (spinAnalyticPartition Q)
        (spinAnalyticArea Q (CitedInputs.baseAtlasMetric S hcharts A)) =
      complexFibrePartitionHeatAreaLogIntegral (CitedInputs.baseLineAtlas S hcharts A)
        (CitedInputs.basePartition S hcharts A) (CitedInputs.baseArea S hcharts A) := rfl

end Base

/-! ### The spin (differential) atlas of the fibre: same area-log coefficient -/

section SpinFibre

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
  (B : BaseCharts X) (τ : Parameter) (S : ArithCoh.Jorgenson.Surface.FiniteHolAtlas X)
  (Q : SpinAtlas S) (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X)))

/-- The open set of chart coordinates of the metric exterior. -/
def metricExteriorCoords (k : S.ι) : Set ℂ :=
  (S.chart k).target ∩ (S.chart k).symm ⁻¹' (B.metricExterior : Set X)

theorem metricExteriorCoords_isOpen (k : S.ι) : IsOpen (metricExteriorCoords B S k) :=
  (S.chart k).isOpen_inter_preimage_symm B.metricExterior.isOpen

theorem mem_exteriorChart_target (k : S.ι) {w : ℂ} (hw : w ∈ (S.chart k).target)
    (he : (S.chart k).symm w ∈ (B.exterior : Set X)) :
    w ∈ ((S.chart k).subtypeRestr B.exterior_nonempty).target := by
  have := (S.chart k).map_subtype_source B.exterior_nonempty
    (x := ⟨(S.chart k).symm w, he⟩) ((S.chart k).map_target hw)
  simpa [(S.chart k).right_inv hw] using this

theorem differentialChart_symm_eq (k : S.ι) {w : ℂ} (hw : w ∈ metricExteriorCoords B S k) :
    (differentialChart B τ S (Sum.inl k)).symm w =
      metricExteriorInclusion B τ ⟨(S.chart k).symm w, hw.2⟩ := by
  have ht := mem_exteriorChart_target B S k hw.1 (metricExterior_subset B hw.2)
  change exteriorInclusion B τ (((S.chart k).subtypeRestr B.exterior_nonempty).symm w) = _
  have h := (S.chart k).subtypeRestr_symm_apply B.exterior_nonempty ht
  simp only [Function.comp_apply] at h
  change _ = exteriorInclusion B τ (metricExteriorToExterior B ⟨(S.chart k).symm w, hw.2⟩)
  congr 1
  exact Subtype.ext h

theorem metricChart_inl_apply (m : BaseMetricIndex X) (y : B.metricExterior) :
    metricChart B τ (Sum.inl m) (metricExteriorInclusion B τ y) = m.val y := by
  change ((m.val.subtypeRestr B.metricExterior_nonempty).lift_openEmbedding
    (metricExterior_openEmbedding B τ)) (metricExteriorInclusion B τ y) = _
  rw [OpenPartialHomeomorph.lift_openEmbedding_apply]
  rfl

/-- On the metric exterior the spin-atlas metric is the background metric. -/
theorem plumbingSpinAtlasMetric_exterior_weight (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X) (k : S.ι) {w : ℂ}
    (hw : w ∈ metricExteriorCoords B S k) :
    (plumbingSpinAtlasMetric B τ S hcharts hfirst hsecond A).weight (Sum.inl k) w =
      A.weight ⟨S.chart k, hcharts k⟩ w := by
  set m : BaseMetricIndex X := ⟨S.chart k, hcharts k⟩
  have hT : ∀ w' ∈ metricExteriorCoords B S k,
      transition (Sum.elim (metricChart B τ) (differentialChart B τ S))
        (Sum.inr (Sum.inl k)) (Sum.inl (Sum.inl m)) w' = w' := by
    intro w' hw'
    change metricChart B τ (Sum.inl m) ((differentialChart B τ S (Sum.inl k)).symm w') = w'
    rw [differentialChart_symm_eq B τ S k hw', metricChart_inl_apply]
    exact (S.chart k).right_inv hw'.1
  have hd : deriv (transition (Sum.elim (metricChart B τ) (differentialChart B τ S))
      (Sum.inr (Sum.inl k)) (Sum.inl (Sum.inl m))) w = 1 := by
    have heq : (transition (Sum.elim (metricChart B τ) (differentialChart B τ S))
        (Sum.inr (Sum.inl k)) (Sum.inl (Sum.inl m)) : ℂ → ℂ) =ᶠ[𝓝 w] id := by
      filter_upwards [(metricExteriorCoords_isOpen B S k).mem_nhds hw] with w' hw'
      exact hT w' hw'
    exact ((hasDerivAt_id w).congr_of_eventuallyEq heq).deriv
  have ht : w ∈ (differentialChart B τ S (Sum.inl k)).target :=
    mem_exteriorChart_target B S k hw.1 (metricExterior_subset B hw.2)
  have hj : (differentialChart B τ S (Sum.inl k)).symm w ∈ (metricChart B τ (Sum.inl m)).source := by
    rw [differentialChart_symm_eq B τ S k hw]
    change metricExteriorInclusion B τ _ ∈ metricExteriorInclusion B τ ''
      ((S.chart k).subtypeRestr B.metricExterior_nonempty).source
    refine ⟨_, ?_, rfl⟩
    rw [OpenPartialHomeomorph.subtypeRestr_source]
    exact (S.chart k).map_target hw.1
  rw [plumbingSpinAtlasMetric_original_weight B τ S hcharts hfirst hsecond A (Sum.inl k) w ht
    (Sum.inl m) hj, hd, Complex.normSq_one, one_mul, differentialChart_symm_eq B τ S k hw,
    metricChart_inl_apply]
  change A.weight m ((S.chart k) ((S.chart k).symm w)) = _
  rw [(S.chart k).right_inv hw.1]

variable (P : ComplexFibreFiniteFramePartition (CitedInputs.baseLineAtlas S hcharts A))

/-- The fibre family in the spin atlas: the same weights as `fibreFamily`. -/
def spinFibreFamily :
    ChartWeightFamily (plumbingSpinLineAtlas B τ S Q e₁ e₂ he₁ he₂ hcharts) where
  K := P.frames ⊕ Unit
  chart := Sum.elim (fun k => Sum.inl k.val) (fun _ => Sum.inr ())
  weight := Sum.elim (extWeight B τ S hcharts A P) (fun _ => neckWeight B τ)
  continuous := (fibreFamily B τ S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) A P).continuous
  sum_one := (fibreFamily B τ S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) A P).sum_one
  support := by
    rintro (k | _)
    · change tsupport (extWeight B τ S hcharts A P k) ⊆
        exteriorInclusion B τ '' ((S.chart k.val).subtypeRestr B.exterior_nonempty).source
      have h := (fibreFamily B τ S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) A P).support
        (Sum.inl k)
      change tsupport (extWeight B τ S hcharts A P k) ⊆
        metricExteriorInclusion B τ '' ((S.chart k.val).subtypeRestr
          B.metricExterior_nonempty).source at h
      refine h.trans ?_
      rintro _ ⟨y, hy, rfl⟩
      refine ⟨metricExteriorToExterior B y, ?_, rfl⟩
      rw [OpenPartialHomeomorph.subtypeRestr_source] at hy ⊢
      exact hy
    · exact (fibreFamily B τ S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) A P).support
        (Sum.inr ())

/-- Off the metric-exterior coordinates the exterior chart weights vanish. -/
theorem spinFibre_chartWeight_inl (k : P.frames) (z : ℂ) :
    (spinFibreFamily B τ S Q e₁ e₂ he₁ he₂ hcharts A P).chartWeight (Sum.inl k) z =
      Set.indicator (metricExteriorCoords B S k.val)
        (fun w => bump B ((S.chart k.val).symm w) * P.weight k ((S.chart k.val).symm w)) z := by
  set c := (S.chart k.val).subtypeRestr B.exterior_nonempty
  by_cases hz : z ∈ c.target
  · rw [ChartWeightFamily.chartWeight_apply (spinFibreFamily B τ S Q e₁ e₂ he₁ he₂ hcharts A P)
      (k := Sum.inl k) (by exact hz)]
    change extWeight B τ S hcharts A P k (exteriorInclusion B τ (c.symm z)) = _
    rw [extWeight_exterior]
    have h := (S.chart k.val).subtypeRestr_symm_apply B.exterior_nonempty hz
    simp only [Function.comp_apply] at h
    rw [h]
    by_cases hm : (S.chart k.val).symm z ∈ (B.metricExterior : Set X)
    · rw [Set.indicator_of_mem (show z ∈ metricExteriorCoords B S k.val from
        ⟨(S.chart k.val).subtypeRestr_target_subset _ hz, hm⟩)]
    · rw [Set.indicator_of_notMem (fun h' => hm h'.2), bump_eq_zero_of_not_metricExterior B hm,
        zero_mul]
  · rw [ChartWeightFamily.chartWeight_of_not_mem
      (spinFibreFamily B τ S Q e₁ e₂ he₁ he₂ hcharts A P) (k := Sum.inl k) (by exact hz),
      Set.indicator_of_notMem]
    intro h'
    exact hz (mem_exteriorChart_target B S k.val h'.1 (metricExterior_subset B h'.2))

theorem scalarFibre_chartWeight_inl (k : P.frames) (z : ℂ) :
    (fibreFamily B τ S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) A P).chartWeight
        (Sum.inl k) z =
      Set.indicator (metricExteriorCoords B S k.val)
        (fun w => bump B ((S.chart k.val).symm w) * P.weight k ((S.chart k.val).symm w)) z := by
  rw [fibre_chartWeight_inl B τ S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) A P e₁ e₂ he₁ he₂]
  by_cases hz : z ∈ (S.chart k.val).target
  · rw [ChartWeightFamily.chartWeight_apply (baseFamily B S hcharts A P e₁ e₂ he₁ he₂)
      (k := Sum.inl k) (by exact hz)]
    change bump B ((S.chart k.val).symm z) * P.weight k ((S.chart k.val).symm z) = _
    by_cases hm : (S.chart k.val).symm z ∈ (B.metricExterior : Set X)
    · rw [Set.indicator_of_mem (show z ∈ metricExteriorCoords B S k.val from ⟨hz, hm⟩)]
    · rw [Set.indicator_of_notMem (fun h' => hm h'.2), bump_eq_zero_of_not_metricExterior B hm,
        zero_mul]
  · rw [ChartWeightFamily.chartWeight_of_not_mem (baseFamily B S hcharts A P e₁ e₂ he₁ he₂)
      (k := Sum.inl k) (by exact hz), Set.indicator_of_notMem (fun h' => hz h'.1)]

theorem spinFibre_chartWeight_inr (z : ℂ) :
    (spinFibreFamily B τ S Q e₁ e₂ he₁ he₂ hcharts A P).chartWeight (Sum.inr ()) z =
      Set.indicator (τ.neck : Set ℂ) (fun w => eta w * eta (τ.value / w)) z :=
  fibre_chartWeight_inr B τ S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) A P z

theorem spinFibreFamily_integral
    (D : (plumbingSpinLineAtlas B τ S Q e₁ e₂ he₁ he₂ hcharts).ι → ℂ → ℝ) :
    (spinFibreFamily B τ S Q e₁ e₂ he₁ he₂ hcharts A P).familyIntegral D =
      (∑ k : P.frames, ∫ z, (spinFibreFamily B τ S Q e₁ e₂ he₁ he₂ hcharts A P).chartWeight
        (Sum.inl k) z * D (Sum.inl k.val) z) +
        ∫ z, (spinFibreFamily B τ S Q e₁ e₂ he₁ he₂ hcharts A P).chartWeight (Sum.inr ()) z *
          D (Sum.inr ()) z := by
  unfold ChartWeightFamily.familyIntegral
  exact (Fintype.sum_sum_type _).trans (by simp; rfl)

/-- **The fibre area-log coefficient does not depend on reading it in the spin atlas.** -/
theorem plumbingSpin_areaLog_eq :
    (complexFibrePartitionHeatAreaLogIntegral (plumbingSpinLineAtlas B τ S Q e₁ e₂ he₁ he₂ hcharts)
        (plumbingSpinAnalyticPartition B τ S Q e₁ e₂ he₁ he₂ hcharts)
        (plumbingSpinAnalyticArea B τ S Q e₁ e₂ he₁ he₂ hcharts A)).re =
      (complexFibrePartitionHeatAreaLogIntegral
        (plumbingLineAtlas B τ S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) A)
        (plumbingPartition B τ S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) A)
        (plumbingArea B τ S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) A)).re := by
  set P := CitedInputs.basePartition S hcharts A
  rw [areaLog_re_eq_familyIntegral _ _ _ (spinFibreFamily B τ S Q e₁ e₂ he₁ he₂ hcharts A P),
    areaLog_re_eq_familyIntegral _ _ _
      (fibreFamily B τ S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) A P),
    spinFibreFamily_integral, fibreFamily_integral]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    funext z
    rw [spinFibre_chartWeight_inl, scalarFibre_chartWeight_inl B τ S e₁ e₂ he₁ he₂ hcharts A P]
    by_cases hz : z ∈ metricExteriorCoords B S k.val
    · congr 1
      unfold areaLogDensity
      apply chartLap_log_congr_of_eqOn (metricExteriorCoords_isOpen B S k.val) _ hz
      intro w hw
      exact plumbingSpinAtlasMetric_exterior_weight B τ S hcharts A _ _ k.val hw
    · rw [Set.indicator_of_notMem hz, zero_mul, zero_mul]
  · congr 1
    funext z
    rw [spinFibre_chartWeight_inr, fibre_chartWeight_inr]
    by_cases hz : z ∈ (τ.neck : Set ℂ)
    · congr 1
      unfold areaLogDensity
      apply chartLap_log_congr_of_eqOn τ.neck.isOpen _ hz
      intro w hw
      exact plumbingSpinAtlasMetric_neck_weight B τ S hcharts _ _ A hw
    · rw [Set.indicator_of_notMem hz, zero_mul, zero_mul]

/-- The number of spin zero modes (h⁰ of the spin line) of the plumbing fibre. -/
def plumbingSpinZeroModes : ℝ :=
  (Nat.card (HeatZetaBridge.ZeroIndex (complexFibreIntegratedResolventBasisLaplacianEigenvalue
    (plumbingSpinLineAtlas B τ S Q e₁ e₂ he₁ he₂ hcharts)
    (plumbingSpinAnalyticPartition B τ S Q e₁ e₂ he₁ he₂ hcharts)
    (plumbingSpinAnalyticArea B τ S Q e₁ e₂ he₁ he₂ hcharts A)
    (plumbingSpinAnalyticMetric B τ S Q e₁ e₂ he₁ he₂ hcharts A))) : ℝ)

/-- The number of spin zero modes of the base. -/
def baseSpinZeroModes : ℝ :=
  (Nat.card (HeatZetaBridge.ZeroIndex (complexFibreIntegratedResolventBasisLaplacianEigenvalue
    (spinLineAtlas Q) (spinAnalyticPartition Q)
    (spinAnalyticArea Q (CitedInputs.baseAtlasMetric S hcharts A))
    (spinAnalyticMetric Q (CitedInputs.baseAtlasMetric S hcharts A)))) : ℝ)

/-- **ζ_S(0) of the plumbing fibre minus ζ_S(0) of the base**: a local term (half the scalar
one, with opposite sign) minus the jump of h⁰ of the spin line. -/
theorem plumbing_spinZetaZero_sub_base :
    Lemma62Surface.zetaZero (plumbingSpinLineAtlas B τ S Q e₁ e₂ he₁ he₂ hcharts)
        (plumbingSpinAnalyticPartition B τ S Q e₁ e₂ he₁ he₂ hcharts)
        (plumbingSpinAnalyticArea B τ S Q e₁ e₂ he₁ he₂ hcharts A)
        (plumbingSpinAnalyticMetric B τ S Q e₁ e₂ he₁ he₂ hcharts A) -
      Lemma62Surface.zetaZero (spinLineAtlas Q) (spinAnalyticPartition Q)
        (spinAnalyticArea Q (CitedInputs.baseAtlasMetric S hcharts A))
        (spinAnalyticMetric Q (CitedInputs.baseAtlasMetric S hcharts A)) =
      -scalarPlumbingShift τ (A.weight ⟨B.first, he₁ ▸ hcharts e₁⟩)
          (A.weight ⟨B.second, he₂ ▸ hcharts e₂⟩) / 2 -
        (plumbingSpinZeroModes B τ S Q e₁ e₂ he₁ he₂ hcharts A -
          baseSpinZeroModes S Q hcharts A) := by
  have hf := spin_zetaZero_eq (plumbingSpinAtlas B τ S Q e₁ e₂ he₁ he₂ hcharts)
    (plumbingSpinAtlasMetric B τ S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) A)
  have hb := spin_zetaZero_eq Q (CitedInputs.baseAtlasMetric S hcharts A)
  have hf' : Lemma62Surface.zetaZero (plumbingSpinLineAtlas B τ S Q e₁ e₂ he₁ he₂ hcharts)
        (plumbingSpinAnalyticPartition B τ S Q e₁ e₂ he₁ he₂ hcharts)
        (plumbingSpinAnalyticArea B τ S Q e₁ e₂ he₁ he₂ hcharts A)
        (plumbingSpinAnalyticMetric B τ S Q e₁ e₂ he₁ he₂ hcharts A) =
      (complexFibrePartitionHeatAreaLogIntegral (plumbingSpinLineAtlas B τ S Q e₁ e₂ he₁ he₂ hcharts)
        (plumbingSpinAnalyticPartition B τ S Q e₁ e₂ he₁ he₂ hcharts)
        (plumbingSpinAnalyticArea B τ S Q e₁ e₂ he₁ he₂ hcharts A)).re / (48 * Real.pi) -
      plumbingSpinZeroModes B τ S Q e₁ e₂ he₁ he₂ hcharts A := hf
  have hb' : Lemma62Surface.zetaZero (spinLineAtlas Q) (spinAnalyticPartition Q)
        (spinAnalyticArea Q (CitedInputs.baseAtlasMetric S hcharts A))
        (spinAnalyticMetric Q (CitedInputs.baseAtlasMetric S hcharts A)) =
      (complexFibrePartitionHeatAreaLogIntegral (spinLineAtlas Q) (spinAnalyticPartition Q)
        (spinAnalyticArea Q (CitedInputs.baseAtlasMetric S hcharts A))).re / (48 * Real.pi) -
        baseSpinZeroModes S Q hcharts A := hb
  rw [hf', hb']
  rw [plumbingSpin_areaLog_eq, spinBase_areaLog_eq,
    plumbing_areaLog_locality B τ S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) A e₁ e₂ he₁ he₂,
    scalarPlumbingShift]
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

end SpinFibre

end ArithCoh.Archimedean.AtlasPort.ZetaZeroGenus

/-! ### Discharging `SpinZetaZeroShift` (modulo the spin zero modes) -/

namespace ArithCoh.Jorgenson.Degeneration.GeometricPair.GeometricOneNodePair

open ArithCoh.Archimedean ArithCoh.Archimedean.AtlasPort ArithCoh.Archimedean.AtlasPort.ZetaZeroGenus
open ArithCoh.Jorgenson ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.SpinGeometry

variable {X₁ : Type} [TopologicalSpace X₁] [T2Space X₁] [ChartedSpace ℂ X₁]
  [IsManifold complexModel ∞ X₁] [CompactSpace X₁]
  {X₀ : Type} [TopologicalSpace X₀] [T2Space X₀] [ChartedSpace ℂ X₀]
  [IsManifold complexModel ∞ X₀] [CompactSpace X₀]
  {ι₁ ι₀ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₀] [DecidableEq ι₀]
  (p : GeometricOneNodePair X₁ X₀ ι₁ ι₀)

/-- **Spin zero-mode matching**: eventually, the jump of h⁰ of the spin line from fibre₁ to fibre₀
equals the jump from base₁ to base₀. (This is the only non-local input of the spin
normalization bridge.) -/
def SpinZeroModeShift : Prop :=
  ∀ᶠ n in atTop,
    plumbingSpinZeroModes p.B₁ (p.τ n) p.S₁ p.Q₁ p.e₁₁ p.e₂₁ p.he₁₁ p.he₂₁ p.hcharts₁ p.A₁ -
        plumbingSpinZeroModes p.B₀ (p.τ n) p.S₀ p.Q₀ p.e₁₀ p.e₂₀ p.he₁₀ p.he₂₀ p.hcharts₀ p.A₀ =
      baseSpinZeroModes p.S₁ p.Q₁ p.hcharts₁ p.A₁ - baseSpinZeroModes p.S₀ p.Q₀ p.hcharts₀ p.A₀

/-- **No spin zero modes** eventually on the fibres and on the bases (h⁰(S) = 0). -/
def NoSpinZeroModes : Prop :=
  (∀ᶠ n in atTop,
    plumbingSpinZeroModes p.B₁ (p.τ n) p.S₁ p.Q₁ p.e₁₁ p.e₂₁ p.he₁₁ p.he₂₁ p.hcharts₁ p.A₁ = 0 ∧
      plumbingSpinZeroModes p.B₀ (p.τ n) p.S₀ p.Q₀ p.e₁₀ p.e₂₀ p.he₁₀ p.he₂₀ p.hcharts₀ p.A₀ = 0) ∧
    baseSpinZeroModes p.S₁ p.Q₁ p.hcharts₁ p.A₁ = 0 ∧ baseSpinZeroModes p.S₀ p.Q₀ p.hcharts₀ p.A₀ = 0

theorem spinZeroModeShift_of_noSpinZeroModes (h : p.NoSpinZeroModes) : p.SpinZeroModeShift := by
  obtain ⟨hf, hb₁, hb₀⟩ := h
  filter_upwards [hf] with n hn
  rw [hn.1, hn.2, hb₁, hb₀]

/-- **`SpinZetaZeroShift` from spin zero-mode matching.** The heat-constant part is proved by
locality; only the h⁰ jump is assumed. -/
theorem spinZetaZeroShift_of_zeroModes (h : p.SpinZeroModeShift) : p.SpinZetaZeroShift := by
  unfold SpinZetaZeroShift
  apply tendsto_const_nhds.congr'
  filter_upwards [h] with n hn
  have h₁ := plumbing_spinZetaZero_sub_base p.B₁ (p.τ n) p.S₁ p.Q₁ p.e₁₁ p.e₂₁ p.he₁₁ p.he₂₁
    p.hcharts₁ p.A₁
  have h₀ := plumbing_spinZetaZero_sub_base p.B₀ (p.τ n) p.S₀ p.Q₀ p.e₁₀ p.e₂₀ p.he₁₀ p.he₂₀
    p.hcharts₀ p.A₀
  have hm : scalarPlumbingShift (p.τ n) (p.A₁.weight ⟨p.B₁.first, p.he₁₁ ▸ p.hcharts₁ p.e₁₁⟩)
        (p.A₁.weight ⟨p.B₁.second, p.he₂₁ ▸ p.hcharts₁ p.e₂₁⟩) =
      scalarPlumbingShift (p.τ n) (p.A₀.weight ⟨p.B₀.first, p.he₁₀ ▸ p.hcharts₀ p.e₁₀⟩)
        (p.A₀.weight ⟨p.B₀.second, p.he₂₀ ▸ p.hcharts₀ p.e₂₀⟩) :=
    scalarPlumbingShift_congr p.matched
  linarith

theorem spinZetaZeroShift_of_noSpinZeroModes (h : p.NoSpinZeroModes) : p.SpinZetaZeroShift :=
  p.spinZetaZeroShift_of_zeroModes (p.spinZeroModeShift_of_noSpinZeroModes h)

end ArithCoh.Jorgenson.Degeneration.GeometricPair.GeometricOneNodePair
