module

public import RequestProject.Jorgenson.Surface.AtlasPort.CutoffLocalDiagonalComparison
public import RequestProject.Jorgenson.Surface.AtlasPort.PartitionHeatSourceCutoff
public import RequestProject.Jorgenson.Surface.AtlasPort.ChartHeatFiniteTraceAssembly

/-! The actual original heat trace expansion, assembled from the literal
global/local kernel comparison and the proved local weighted trace. All
cutoffs, source neighborhoods, integrability and common times are produced
from the original finite partition. This source is gated on the actual
kernel-comparison and finite-assembly modules imported above. -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set MeasureTheory Metric

open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean.AtlasPort

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


variable (P : ComplexFibreFiniteFramePartition 𝔛)
  (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)

local instance integratedTraceAsymptoticIndexMeasurable : MeasurableSpace P.frames := ⊤
local notation "Hcorr" => complexFibreFrozenCorrectedCountedKernel 𝔛 P A H
local notation "Kloc" => complexFibreCutoffLocalCorrectedKernel 𝔛 P A H
local notation "ρ" => complexFibrePartitionComplexWeightTest 𝔛 P
local notation "τg" => complexFibreFrozenResidualResolventTime 𝔛 P A H
local notation "I" => ComplexFibreIntegratedResolventBasisIndex 𝔛 P A H
local notation "eigenvalue" => complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛 P A H

theorem exists_complexFibreDiskGlobalWeightedTrace
    (i : P.frames) {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hchart : closedBall c (2*r) ⊆ complexFibreLineFrameTarget 𝔛 i.val)
    (hreceiving : closedBall c (2*r) ⊆
      tsupport (complexFibrePartitionTargetCutoff 𝔛 P i))
    (α : 𝓓((⟨ball c r,isOpen_ball⟩ : Opens ℂ),ℝ))
    (hα : ∀ z, α z ∈ Icc (0 : ℝ) 1)
    (η : 𝓓((⟨ball c r,isOpen_ball⟩ : Opens ℂ),ℂ))
    (hη : ∀ z, η z = (α z : ℂ) * ρ i z)
    (hηsupport : tsupport (η : ℂ → ℂ) ⊆ tsupport (ρ i : ℂ → ℂ)) :
    ∃ τ > 0, τ ≤ τg ∧ ∃ B ≥ 0, ∀ t > 0, t ≤ τ →
      Integrable (fun x : ℂ => (α x : ℂ) * Hcorr t (i,x) (i,x)) ∧
      ‖(∫ x : ℂ, (α x : ℂ) * Hcorr t (i,x) (i,x)) -
        chartHeatIntegratedTraceModel (A.weight i.val) (H.weight i.val) η t‖ ≤ B * Real.sqrt t := by
  have hinner : ball c r ⊆ complexFibreLineFrameTarget 𝔛 i.val :=
    (ball_subset_ball (by linarith : r ≤ 2*r)).trans (ball_subset_closedBall.trans hchart)
  obtain ⟨ψ,hψ,hψsupport,hflat,Tl,hTl,hTl1,hTlg,hTll,htraces⟩ :=
    exists_complexFibreDiskLocalWeightedTrace 𝔛 P A H i hr hchart hreceiving
  obtain ⟨d₀,hd₀,hflat₀,Cl,hCl,hlocal⟩ := htraces η
  obtain ⟨β,hβ,hβnear,hβdisk,hβglobal,d,hd,hβflat⟩ :=
    exists_complexFibrePartitionHeatSourceCutoff 𝔛 P i hinner η hηsupport ψ hflat
  let αchart := chartHeatRealTestOnLargerOpen hinner α
  let ηchart : 𝓓(complexFibreLineFrameTarget 𝔛 i.val,ℂ) := {
    toFun := η
    contDiff' := η.contDiff
    hasCompactSupport' := η.hasCompactSupport
    tsupport_subset' := η.tsupport_subset.trans hinner }
  have hαnorm : ∀ x, ‖αchart x‖ ≤ 1 := by
    intro x
    change ‖α x‖ ≤ 1
    rw [Real.norm_eq_abs,abs_of_nonneg (hα x).1]
    exact (hα x).2
  have hβη : ∀ x ∈ tsupport (ηchart : ℂ → ℂ), β x = 1 :=
    fun x hx => hβnear.self_of_nhdsSet x hx
  obtain ⟨Tc,hTc,hTcl,hTcg,Bc,hBc,hcompare⟩ :=
    exists_complexFibreCutoffLocalDiagonalComparison 𝔛 P A H i
      ψ hψ β hβ αchart hαnorm ηchart hη hψsupport hβglobal hβη hd hβflat
  have hB : 0 ≤ Bc * volume.real (tsupport (α : ℂ → ℝ)) + Cl :=
    add_nonneg (mul_nonneg hBc measureReal_nonneg) hCl
  refine ⟨min Tl Tc,lt_min hTl hTc,(min_le_left _ _).trans hTlg,
    Bc * volume.real (tsupport (α : ℂ → ℝ)) + Cl,hB,?_⟩
  intro t ht htT
  have htTl : t ≤ Tl := htT.trans (min_le_left _ _)
  have htTc : t ≤ Tc := htT.trans (min_le_right _ _)
  have htg : t ≤ τg := htTl.trans hTlg
  obtain ⟨hgi,hgm⟩ := hlocal t ht htTl
  have hc := hcompare t ht htTc
  have hfi : Integrable (fun x : ℂ => (α x : ℂ) * Hcorr t (i,x) (i,x)) := by
    have hf := complexFibreFrozenCorrectedCountedKernel_chart_diagonal_integrable
      𝔛 P A H i ht htg
    refine hf.bdd_mul (c := 1) ?_ ?_
    · exact (Complex.continuous_ofReal.comp α.contDiff.continuous).aestronglyMeasurable
    · exact ae_of_all _ fun x => by
        simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hα x).1] using (hα x).2
  have hdifference :
      ‖(∫ x : ℂ, (α x : ℂ) * Hcorr t (i,x) (i,x)) -
        (∫ x : ℂ, η x * Kloc i ψ t x x)‖ ≤
        (Bc * volume.real (tsupport (α : ℂ → ℝ))) * Real.sqrt t :=
    norm_integral_sub_le_sqrt_of_finite_support volume hfi hgi α.hasCompactSupport.measure_lt_top
      (fun x hx => sub_eq_zero.mp (hc.2 x hx)) (fun x _ => hc.1 x)
  refine ⟨hfi,?_⟩
  calc
    _ ≤ ‖(∫ x : ℂ, (α x : ℂ) * Hcorr t (i,x) (i,x)) -
          (∫ x : ℂ, η x * Kloc i ψ t x x)‖ +
        ‖(∫ x : ℂ, η x * Kloc i ψ t x x) -
          chartHeatIntegratedTraceModel (A.weight i.val) (H.weight i.val) η t‖ := by
      simpa only [dist_eq_norm] using dist_triangle
        (∫ x : ℂ, (α x : ℂ) * Hcorr t (i,x) (i,x))
        (∫ x : ℂ, η x * Kloc i ψ t x x)
        (chartHeatIntegratedTraceModel (A.weight i.val) (H.weight i.val) η t)
    _ ≤ (Bc * volume.real (tsupport (α : ℂ → ℝ))) * Real.sqrt t + Cl * Real.sqrt t :=
      add_le_add hdifference hgm
    _ = (Bc * volume.real (tsupport (α : ℂ → ℝ)) + Cl) * Real.sqrt t := by ring

theorem exists_complexFibreChartDiagonalTraceAsymptotic (i : P.frames) :
    ∃ τ > 0, τ ≤ τg ∧ ∃ B ≥ 0, ∀ t > 0, t ≤ τ →
      ‖(∫ x : ℂ, Hcorr t (i,x) (i,x)) -
        chartHeatIntegratedTraceModel (A.weight i.val) (H.weight i.val) (ρ i) t‖ ≤ B * Real.sqrt t := by
  classical
  obtain ⟨r,J,hr,α,hα,hαsum,η,hη,hηsupport,hηcutoff,hηsum⟩ :=
    exists_complexFibrePartitionHeatDiskMultipliers 𝔛 P i
  let U (j : J) : Opens ℂ := ⟨ball (j.val.val) (r j.val),isOpen_ball⟩
  have hdisks (j : J) : ∃ T > 0, T ≤ τg ∧ ∃ B ≥ 0, ∀ t > 0, t ≤ T →
      Integrable (fun x : ℂ => (α j x : ℂ) * Hcorr t (i,x) (i,x)) ∧
      ‖(∫ x : ℂ, (α j x : ℂ) * Hcorr t (i,x) (i,x)) -
        chartHeatIntegratedTraceModel (A.weight i.val) (H.weight i.val) (η j) t‖ ≤ B * Real.sqrt t :=
    exists_complexFibreDiskGlobalWeightedTrace 𝔛 P A H i
      (hr j.val).1 (hr j.val).2.1 (hr j.val).2.2
      (α j) (hα j) (η j) (hη j) (hηsupport j)
  choose T hT hTg B hB htrace using hdisks
  obtain ⟨T₀,hT₀,hT₀le⟩ := exists_pos_le_finite_trace_times T hT
  refine ⟨min T₀ τg,lt_min hT₀ (complexFibreFrozenResidualResolventTime_pos 𝔛 P A H),
    min_le_right _ _,∑ j, B j,Finset.sum_nonneg (fun j _ => hB j),?_⟩
  intro t ht htT
  have htg : t ≤ τg := htT.trans (min_le_right _ _)
  have htj (j : J) : t ≤ T j := (htT.trans (min_le_left _ _)).trans (hT₀le j)
  have hpartition := complexFibreFrozenCorrectedCountedKernel_chart_diagonal_partition_integral
    𝔛 P A H i U α hα hαsum ht htg
  have hmodel := chartHeatIntegratedTraceModel_finite_refinement
    (A.smooth i.val) (H.smooth i.val) (A.positive i.val) (H.positive i.val)
    (fun j : J => (η j : ℂ → ℂ)) (ρ i)
    (fun j => (η j).contDiff.continuous) (fun j => (η j).hasCompactSupport)
    (fun j => (hηsupport j).trans (ρ i).tsupport_subset) hηsum t
  have he := norm_finite_trace_error_le
    (fun j : J => ∫ x : ℂ, (α j x : ℂ) * Hcorr t (i,x) (i,x))
    (fun j : J => chartHeatIntegratedTraceModel (A.weight i.val) (H.weight i.val) (η j) t)
    (fun j : J => chartHeatIntegratedTraceModel (A.weight i.val) (H.weight i.val) (η j) t)
    B (fun _ => 0) t (fun j => (htrace j t ht (htj j)).2) (fun _ => by simp)
  simp only [add_zero] at he
  rw [← hpartition.2,hmodel] at he
  exact he

theorem exists_complexFibreIntegratedHeatTraceAsymptotic :
    ∃ τ > 0, τ ≤ τg ∧ ∃ B ≥ 0, ∀ t > 0, t ≤ τ →
      ‖(((∑' i : I, Real.exp (-t * eigenvalue i)) : ℝ) : ℂ) -
        (complexFibrePartitionHeatAreaIntegral 𝔛 P A / ((Real.pi*t : ℝ) : ℂ) -
          complexFibrePartitionHeatAreaLogIntegral 𝔛 P A / ((24*Real.pi : ℝ) : ℂ) -
          complexFibrePartitionHeatLineLogIntegral 𝔛 P H / ((8*Real.pi : ℝ) : ℂ))‖ ≤
        B * Real.sqrt t := by
  classical
  have hcharts (i : P.frames) := exists_complexFibreChartDiagonalTraceAsymptotic 𝔛 P A H i
  choose T hT hTg B hB htrace using hcharts
  obtain ⟨T₀,hT₀,hT₀le⟩ := exists_pos_le_finite_trace_times T hT
  refine ⟨min T₀ τg,lt_min hT₀ (complexFibreFrozenResidualResolventTime_pos 𝔛 P A H),
    min_le_right _ _,∑ i, B i,Finset.sum_nonneg (fun i _ => hB i),?_⟩
  intro t ht htT
  have htg : t ≤ τg := htT.trans (min_le_right _ _)
  have hti (i : P.frames) : t ≤ T i := (htT.trans (min_le_left _ _)).trans (hT₀le i)
  have he := norm_finite_trace_error_le
    (fun i : P.frames => ∫ x : ℂ, Hcorr t (i,x) (i,x))
    (fun i : P.frames => chartHeatIntegratedTraceModel (A.weight i.val) (H.weight i.val) (ρ i) t)
    (fun i : P.frames => chartHeatIntegratedTraceModel (A.weight i.val) (H.weight i.val) (ρ i) t)
    B (fun _ => 0) t (fun i => htrace i t ht (hti i)) (fun _ => by simp)
  simp only [add_zero] at he
  have hdiagonal := complexFibreIntegratedHeatReal_spectral_sum_chart_diagonal 𝔛 P A H ht htg
  rw [← hdiagonal] at he
  simpa only [chartHeatIntegratedTraceModel,Finset.sum_sub_distrib,← Finset.sum_div,
    complexFibrePartitionHeatAreaIntegral,complexFibrePartitionHeatAreaLogIntegral,
    complexFibrePartitionHeatLineLogIntegral] using he

end ArithCoh.Archimedean.AtlasPort