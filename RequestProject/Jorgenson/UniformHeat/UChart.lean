module

public import RequestProject.Jorgenson.UniformHeat.UDisk
public import RequestProject.Jorgenson.UniformHeat.Reduction

/-!
# Uniform weighted Seeley expansion of the literal corrected kernel

`u`-uniform versions of `exists_complexFibreDiskGlobalWeightedTrace_test`,
`exists_complexFibreChartWeightedTraceAsymptotic`, `exists_complexFibreWeightedHeatTraceAsymptotic`
and the Seeley form, for the conformal family `A_u = e^{uΦ}A`. The final statement is
`uniformKernelSeeley : UniformKernelSeeley P A H W`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Metric Filter
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean.UHG.L

open ArithCoh.Archimedean.UniformHeat

set_option synthInstance.maxHeartbeats 400000

variable {K : Type} [Field K] [NumberField K]
  {C : ProjectiveFlatRelativeCurve K} {σ : K →+* ℂ}
  {hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)} {L : C.X.Modules}

local instance uChartPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

local instance uChartIndexMeasurable : MeasurableSpace P.frames := ⊤
local notation "ρ" => complexFibrePartitionComplexWeightTest C σ hSmooth L P

theorem exists_uniform_diskGlobalWeightedTrace_test (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (i : P.frames) {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hchart : closedBall c (2*r) ⊆ complexFibreLineFrameTarget C σ hSmooth L i.val)
    (hreceiving : closedBall c (2*r) ⊆
      tsupport (complexFibrePartitionTargetCutoff C σ hSmooth L P i))
    (α : 𝓓((⟨ball c r,isOpen_ball⟩ : Opens ℂ),ℝ))
    (η : 𝓓((⟨ball c r,isOpen_ball⟩ : Opens ℂ),ℂ))
    (hη : ∀ z, η z = (α z : ℂ) * ρ i z)
    (hηsupport : tsupport (η : ℂ → ℂ) ⊆ tsupport (ρ i : ℂ → ℂ)) :
    ∃ τ > 0, ∃ B ≥ 0, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t > 0, t ≤ τ →
      Integrable (fun x : ℂ => (α x : ℂ) *
        complexFibreFrozenCorrectedCountedKernel C σ hSmooth L P (W.conformalArea A u) H t
          (i,x) (i,x)) ∧
      ‖(∫ x : ℂ, (α x : ℂ) *
          complexFibreFrozenCorrectedCountedKernel C σ hSmooth L P (W.conformalArea A u) H t
            (i,x) (i,x)) -
        chartHeatIntegratedTraceModel ((W.conformalArea A u).weight i.val) (H.weight i.val) η t‖ ≤
        B * Real.sqrt t := by
  obtain ⟨M,hM⟩ := α.contDiff.continuous.bounded_above_of_compact_support α.hasCompactSupport
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  set k : ℝ := M + 1 with hk
  have hkpos : 0 < k := by linarith
  let α' : 𝓓((⟨ball c r,isOpen_ball⟩ : Opens ℂ),ℝ) := {
    toFun := fun z => k⁻¹ * α z
    contDiff' := contDiff_const.mul α.contDiff
    hasCompactSupport' := α.hasCompactSupport.mul_left
    tsupport_subset' := (tsupport_mul_subset_right).trans α.tsupport_subset }
  let η' : 𝓓((⟨ball c r,isOpen_ball⟩ : Opens ℂ),ℂ) := {
    toFun := fun z => ((k⁻¹ : ℝ) : ℂ) * η z
    contDiff' := contDiff_const.mul η.contDiff
    hasCompactSupport' := η.hasCompactSupport.mul_left
    tsupport_subset' := (tsupport_mul_subset_right).trans η.tsupport_subset }
  have hα' : ∀ z, ‖α' z‖ ≤ 1 := by
    intro z
    change ‖k⁻¹ * α z‖ ≤ 1
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hkpos), inv_mul_le_iff₀ hkpos]
    linarith [hM z]
  have hη' : ∀ z, η' z = (α' z : ℂ) * ρ i z := by
    intro z
    change ((k⁻¹ : ℝ) : ℂ) * η z = ((k⁻¹ * α z : ℝ) : ℂ) * ρ i z
    rw [hη z]; push_cast; ring
  have hη'support : tsupport (η' : ℂ → ℂ) ⊆ tsupport (ρ i : ℂ → ℂ) :=
    (tsupport_mul_subset_right).trans hηsupport
  obtain ⟨τ,hτ,B,hB,htrace⟩ := exists_uniform_diskGlobalWeightedTrace P A H W
    i hr hchart hreceiving α' hα' η' hη' hη'support
  refine ⟨τ,hτ,k * B,mul_nonneg hkpos.le hB,?_⟩
  intro u hu t ht htτ
  obtain ⟨hint,hest⟩ := htrace u hu t ht htτ
  have hfun : (fun x : ℂ => (α x : ℂ) *
      complexFibreFrozenCorrectedCountedKernel C σ hSmooth L P (W.conformalArea A u) H t (i,x) (i,x)) =
      fun x => (k : ℂ) * ((α' x : ℂ) *
        complexFibreFrozenCorrectedCountedKernel C σ hSmooth L P (W.conformalArea A u) H t
          (i,x) (i,x)) := by
    funext x
    change (α x : ℂ) * _ = (k : ℂ) * (((k⁻¹ * α x : ℝ) : ℂ) * _)
    have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast hkpos.ne'
    push_cast
    field_simp
  have hmodel : chartHeatIntegratedTraceModel ((W.conformalArea A u).weight i.val)
      (H.weight i.val) η t =
      (k : ℂ) * chartHeatIntegratedTraceModel ((W.conformalArea A u).weight i.val)
        (H.weight i.val) η' t := by
    rw [← chartHeatIntegratedTraceModel_const_mul]
    congr 1
    funext x
    change η x = (k : ℂ) * (((k⁻¹ : ℝ) : ℂ) * η x)
    have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast hkpos.ne'
    push_cast
    field_simp
  refine ⟨?_,?_⟩
  · rw [hfun]; exact hint.const_mul _
  · rw [hfun, integral_const_mul, hmodel, ← mul_sub, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hkpos, mul_assoc]
    exact mul_le_mul_of_nonneg_left hest hkpos.le


theorem exists_uniform_chartWeightedTraceAsymptotic (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (i : P.frames) (φ : ℂ → ℝ)
    (hφ : ContDiffOn ℝ ∞ φ (complexFibreLineFrameTarget C σ hSmooth L i.val)) :
    ∃ τ > 0, ∃ B ≥ 0, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t > 0, t ≤ τ →
      Integrable (fun x : ℂ => (φ x : ℂ) *
        complexFibreFrozenCorrectedCountedKernel C σ hSmooth L P (W.conformalArea A u) H t
          (i,x) (i,x)) ∧
      ‖(∫ x : ℂ, (φ x : ℂ) *
          complexFibreFrozenCorrectedCountedKernel C σ hSmooth L P (W.conformalArea A u) H t
            (i,x) (i,x)) -
        chartHeatIntegratedTraceModel ((W.conformalArea A u).weight i.val) (H.weight i.val)
          (fun z => (φ z : ℂ) * ρ i z) t‖ ≤ B * Real.sqrt t := by
  classical
  obtain ⟨r,J,hr,α,hα,hαsum,η,hη,hηsupport,hηcutoff,hηsum⟩ :=
    exists_complexFibrePartitionHeatDiskMultipliers C σ hSmooth L P i
  have hinner (j : J) : ball (j.val.val) (r j.val) ⊆
      complexFibreLineFrameTarget C σ hSmooth L i.val :=
    (ball_subset_ball (by linarith [(hr j.val).1] : r j.val ≤ 2 * r j.val)).trans
      (ball_subset_closedBall.trans (hr j.val).2.1)
  let αφ : ∀ j : J, 𝓓((⟨ball (j.val.val) (r j.val),isOpen_ball⟩ : Opens ℂ),ℝ) := fun j => {
    toFun := fun z => α j z * φ z
    contDiff' := contDiff_mul_of_tsupport_subset_of_contDiffOn
      (complexFibreLineFrameTarget C σ hSmooth L i.val).isOpen (α j).contDiff
      ((α j).tsupport_subset.trans (hinner j)) hφ
    hasCompactSupport' := (α j).hasCompactSupport.mul_right
    tsupport_subset' := tsupport_mul_subset_left.trans (α j).tsupport_subset }
  let ηφ : ∀ j : J, 𝓓((⟨ball (j.val.val) (r j.val),isOpen_ball⟩ : Opens ℂ),ℂ) := fun j => {
    toFun := fun z => (φ z : ℂ) * η j z
    contDiff' := by
      have h := Complex.ofRealCLM.contDiff.comp (αφ j).contDiff
      have heq : (fun z => (φ z : ℂ) * η j z) =
          fun z => (Complex.ofRealCLM ∘ (αφ j)) z * ρ i z := by
        funext z
        change (φ z : ℂ) * η j z = ((α j z * φ z : ℝ) : ℂ) * ρ i z
        rw [hη j z]; push_cast; ring
      rw [heq]
      exact h.mul (ρ i).contDiff
    hasCompactSupport' := (η j).hasCompactSupport.mul_left
    tsupport_subset' := (tsupport_mul_subset_right).trans (η j).tsupport_subset }
  have hηφ (j : J) (z : ℂ) : ηφ j z = (αφ j z : ℂ) * ρ i z := by
    change (φ z : ℂ) * η j z = ((α j z * φ z : ℝ) : ℂ) * ρ i z
    rw [hη j z]; push_cast; ring
  have hηφsupport (j : J) : tsupport (ηφ j : ℂ → ℂ) ⊆ tsupport (ρ i : ℂ → ℂ) :=
    (tsupport_mul_subset_right).trans (hηsupport j)
  have hdisks (j : J) := exists_uniform_diskGlobalWeightedTrace_test P A H W i
      (hr j.val).1 (hr j.val).2.1 (hr j.val).2.2 (αφ j) (ηφ j) (hηφ j) (hηφsupport j)
  choose T hT B hB htrace using hdisks
  obtain ⟨T₀,hT₀,hT₀le⟩ := exists_pos_le_finite_trace_times T hT
  refine ⟨T₀,hT₀,∑ j, B j,Finset.sum_nonneg (fun j _ => hB j),?_⟩
  intro u hu t ht htT
  have htj (j : J) : t ≤ T j := htT.trans (hT₀le j)
  have hpoint (z : ℂ) : (φ z : ℂ) *
      complexFibreFrozenCorrectedCountedKernel C σ hSmooth L P (W.conformalArea A u) H t (i,z) (i,z) =
      ∑ j, (αφ j z : ℂ) *
        complexFibreFrozenCorrectedCountedKernel C σ hSmooth L P (W.conformalArea A u) H t
          (i,z) (i,z) := by
    have hm := complexFibreFrozenCorrectedCountedKernel_partition_multipliers
      C σ hSmooth L P (W.conformalArea A u) H i (fun j => α j) hαsum t z (i,z)
    conv_lhs => rw [hm]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change (φ z : ℂ) * ((α j z : ℂ) * _) = ((α j z * φ z : ℝ) : ℂ) * _
    push_cast; ring
  have hint (j : J) := (htrace j u hu t ht (htj j)).1
  have hfi : Integrable (fun x : ℂ => (φ x : ℂ) *
      complexFibreFrozenCorrectedCountedKernel C σ hSmooth L P (W.conformalArea A u) H t
        (i,x) (i,x)) := by
    have h := integrable_finset_sum (Finset.univ : Finset J) (fun j _ => hint j)
    refine h.congr (ae_of_all _ fun z => ?_)
    exact (hpoint z).symm
  have hsplit : (∫ x : ℂ, (φ x : ℂ) *
      complexFibreFrozenCorrectedCountedKernel C σ hSmooth L P (W.conformalArea A u) H t
        (i,x) (i,x)) =
      ∑ j, ∫ x : ℂ, (αφ j x : ℂ) *
        complexFibreFrozenCorrectedCountedKernel C σ hSmooth L P (W.conformalArea A u) H t
          (i,x) (i,x) := by
    rw [← integral_finset_sum _ (fun j _ => hint j)]
    exact integral_congr_ae (ae_of_all _ hpoint)
  have hsumη : ∀ z, (∑ j, ηφ j z) = (φ z : ℂ) * ρ i z := by
    intro z
    change (∑ j, (φ z : ℂ) * η j z) = _
    rw [← Finset.mul_sum, hηsum z]
  have hmodel := chartHeatIntegratedTraceModel_finite_refinement
    ((W.conformalArea A u).smooth i.val) (H.smooth i.val)
    ((W.conformalArea A u).positive i.val) (H.positive i.val)
    (fun j : J => (ηφ j : ℂ → ℂ)) (fun z => (φ z : ℂ) * ρ i z)
    (fun j => (ηφ j).contDiff.continuous) (fun j => (ηφ j).hasCompactSupport)
    (fun j => (ηφ j).tsupport_subset.trans (hinner j)) hsumη t
  have he := norm_finite_trace_error_le
    (fun j : J => ∫ x : ℂ, (αφ j x : ℂ) *
      complexFibreFrozenCorrectedCountedKernel C σ hSmooth L P (W.conformalArea A u) H t
        (i,x) (i,x))
    (fun j : J => chartHeatIntegratedTraceModel ((W.conformalArea A u).weight i.val)
      (H.weight i.val) (ηφ j) t)
    (fun j : J => chartHeatIntegratedTraceModel ((W.conformalArea A u).weight i.val)
      (H.weight i.val) (ηφ j) t)
    B (fun _ => 0) t (fun j => (htrace j u hu t ht (htj j)).2) (fun _ => by simp)
  simp only [add_zero] at he
  rw [← hsplit, hmodel] at he
  exact ⟨hfi, he⟩

theorem exists_uniform_weightedHeatTraceAsymptotic (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (φ : P.frames → ℂ → ℝ)
    (hφ : ∀ i, ContDiffOn ℝ ∞ (φ i) (complexFibreLineFrameTarget C σ hSmooth L i.val)) :
    ∃ τ > 0, ∃ B ≥ 0, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t > 0, t ≤ τ →
      (∀ i, Integrable (fun z : ℂ => (φ i z : ℂ) *
        complexFibreFrozenCorrectedCountedKernel C σ hSmooth L P (W.conformalArea A u) H t
          (i,z) (i,z))) ∧
      ‖(∑ i : P.frames, ∫ z : ℂ, (φ i z : ℂ) *
          complexFibreFrozenCorrectedCountedKernel C σ hSmooth L P (W.conformalArea A u) H t
            (i,z) (i,z)) -
        (complexFibreWeightedHeatAreaIntegral C σ hSmooth L P (W.conformalArea A u) φ /
            ((Real.pi*t : ℝ) : ℂ) -
          complexFibreWeightedHeatAreaLogIntegral C σ hSmooth L P (W.conformalArea A u) φ /
            ((24*Real.pi : ℝ) : ℂ) -
          complexFibreWeightedHeatLineLogIntegral C σ hSmooth L P H φ / ((8*Real.pi : ℝ) : ℂ))‖ ≤
        B * Real.sqrt t := by
  classical
  have hcharts (i : P.frames) :=
    exists_uniform_chartWeightedTraceAsymptotic P A H W i (φ i) (hφ i)
  choose T hT B hB htrace using hcharts
  obtain ⟨T₀,hT₀,hT₀le⟩ := exists_pos_le_finite_trace_times T hT
  refine ⟨T₀,hT₀,∑ i, B i,Finset.sum_nonneg (fun i _ => hB i),?_⟩
  intro u hu t ht htT
  have hti (i : P.frames) : t ≤ T i := htT.trans (hT₀le i)
  have he := norm_finite_trace_error_le
    (fun i : P.frames => ∫ z : ℂ, (φ i z : ℂ) *
      complexFibreFrozenCorrectedCountedKernel C σ hSmooth L P (W.conformalArea A u) H t
        (i,z) (i,z))
    (fun i : P.frames => chartHeatIntegratedTraceModel ((W.conformalArea A u).weight i.val)
      (H.weight i.val) (fun z => (φ i z : ℂ) * ρ i z) t)
    (fun i : P.frames => chartHeatIntegratedTraceModel ((W.conformalArea A u).weight i.val)
      (H.weight i.val) (fun z => (φ i z : ℂ) * ρ i z) t)
    B (fun _ => 0) t (fun i => (htrace i u hu t ht (hti i)).2) (fun _ => by simp)
  simp only [add_zero] at he
  refine ⟨fun i => (htrace i u hu t ht (hti i)).1, ?_⟩
  simpa only [chartHeatIntegratedTraceModel,Finset.sum_sub_distrib,← Finset.sum_div,
    complexFibreWeightedHeatAreaIntegral,complexFibreWeightedHeatAreaLogIntegral,
    complexFibreWeightedHeatLineLogIntegral] using he

/-- **The uniform kernel Seeley bound for the conformal family.** -/
theorem uniformKernelSeeley (W : ComplexFibreSmoothWeight C σ hSmooth L) :
    UniformKernelSeeley P A H W := by
  obtain ⟨τ,hτ,B,hB,h⟩ :=
    exists_uniform_weightedHeatTraceAsymptotic P A H W (W.charts P) (W.charts_contDiffOn P)
  refine ⟨τ,hτ,B,fun u hu t ht htτ => ?_⟩
  obtain ⟨hi,he⟩ := h u hu t ht htτ
  have hint := integrable_finiteChartPlaneMeasure_of_slices
    (fun x : P.frames × ℂ => (W.charts P x.1 x.2 : ℂ) *
      complexFibreFrozenCorrectedCountedKernel C σ hSmooth L P (W.conformalArea A u) H t x x) hi
  have hplane : (fun x : P.frames × ℂ => ((W.plane P x : ℝ) : ℂ) *
      complexFibreFrozenCorrectedCountedKernel C σ hSmooth L P (W.conformalArea A u) H t x x) =
      (fun x : P.frames × ℂ => (W.charts P x.1 x.2 : ℂ) *
      complexFibreFrozenCorrectedCountedKernel C σ hSmooth L P (W.conformalArea A u) H t x x) := rfl
  rw [hplane, integral_finiteChartPlaneMeasure _ _ hint]
  unfold seeleyModel
  rw [← complexFibreWeightedHeatAreaLog_constant_eq_curvature]
  convert he using 3

end ArithCoh.Archimedean.UHG.L
