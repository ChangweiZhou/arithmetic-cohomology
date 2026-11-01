module

public import RequestProject.Jorgenson.Surface.AtlasPort.ReceivedLocalCorrectedColumns
public import RequestProject.Jorgenson.Surface.AtlasPort.ReceivedLocalDefectContinuity
public import RequestProject.Jorgenson.Surface.AtlasPort.ContinuousReceivingSelf

/-! Positive-time regularity and the exact same-chart coefficient of the
received local corrected kernel. The literal receiving support and one
coordinate partition weight are retained for the diagonal comparison. -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set MeasureTheory Filter

open scoped ContDiff Distributions Topology

namespace ArithCoh.Archimedean.AtlasPort

private theorem localCorrected_strip_fixed
    (K₀ : ℝ → ℂ → ℂ → ℂ) {T t : ℝ} (hK : HeatKernelStripContinuous K₀ T)
    (ht : 0 < t) (htT : t ≤ T) : Continuous (fun p : ℂ × ℂ => K₀ t p.1 p.2) :=
  (hK t ht).comp_continuous (f := fun p : ℂ × ℂ => (t,p.1,p.2))
    (continuous_const.prodMk (continuous_fst.prodMk continuous_snd)) (fun _ => ⟨le_rfl,htT⟩)

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


variable (P : ComplexFibreFiniteFramePartition 𝔛)
  (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
  (j : P.frames)
  (ψ : 𝓓(complexFibreLineFrameTarget 𝔛 j.val, ℝ))
  (hψ : ∀ z, ‖ψ z‖ ≤ 1)

local notation "Klocal" => measureHeatCorrectedKernel volume (chartHeatLocalizedFirstKernel (A.weight j.val) ψ)
  (chartHeatLocalizedFullResidual (A.weight j.val) (H.weight j.val)
    (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ)
local notation "τl" => chartHeatLocalResidualResolventTime (A.weight j.val) (H.weight j.val)
  (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ hψ
local notation "ζ" => complexFibrePartitionLargerTargetCutoff 𝔛 P j
local notation "Kr" => complexFibreReceivedLocalCorrectedKernel 𝔛 P A H j ψ

theorem complexFibreReceivedLocalCorrectedKernel_entry_stripContinuous (i : P.frames) :
    HeatKernelStripContinuous (fun t x y => Kr t (i,x) y) τl := by
  intro δ hδ
  exact continuousOn_complexFibreContinuousReceivingCoefficient_timeFamily 𝔛 P i j ζ
    Klocal (Icc δ τl)
    (chartHeatLocalCorrectedKernel_stripContinuous (A.weight j.val) (H.weight j.val)
      (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ hψ δ hδ)

theorem continuous_complexFibreReceivedLocalCorrectedKernel_entry (i : P.frames)
    {t : ℝ} (ht : 0 < t) (htl : t ≤ τl) :
    Continuous (fun p : ℂ × ℂ => Kr t (i,p.1) p.2) :=
  localCorrected_strip_fixed (fun r x y => Kr r (i,x) y)
    (complexFibreReceivedLocalCorrectedKernel_entry_stripContinuous 𝔛 P A H j ψ hψ i) ht htl

theorem complexFibreReceivedLocalCorrectedKernel_target_zero (i : P.frames)
    (t : ℝ) (y : ℂ) {x : ℂ}
    (hx : x ∉ complexFibreReceivingOverlapCompact 𝔛 P i j ζ) :
    Kr t (i,x) y = 0 :=
  complexFibreContinuousReceivingCoefficient_zero_off 𝔛 P i j ζ
    (fun z => Klocal t z y) hx

theorem complexFibreReceivedLocalCorrectedKernel_source_zero
    (t : ℝ) (x : P.frames × ℂ) {y : ℂ} (hy : y ∉ tsupport ψ) :
    Kr t x y = 0 := by
  have hz : (fun z => Klocal t z y) = 0 := by
    funext z
    exact chartHeatLocalCorrectedKernel_source_zero (A.weight j.val) (H.weight j.val)
      (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ t z hy
  change complexFibreContinuousReceivingCoefficient 𝔛 P x.1 j ζ
    (fun z => Klocal t z y) x.2 = 0
  rw [hz]
  simp only [complexFibreContinuousReceivingCoefficient,Pi.zero_apply,mul_zero]

theorem exists_complexFibreReceivedLocalCorrectedKernel_entry_bound
    (i : P.frames) {t : ℝ} (ht : 0 < t) (htl : t ≤ τl) :
    ∃ B ≥ 0, ∀ x y, ‖Kr t (i,x) y‖ ≤ B :=
  exists_bound_compact_kernel (fun x y => Kr t (i,x) y)
    (complexFibreReceivingOverlapCompact 𝔛 P i j ζ) (tsupport ψ)
    (complexFibreReceivingOverlapCompact_isCompact 𝔛 P i j ζ) ψ.hasCompactSupport
    (continuous_complexFibreReceivedLocalCorrectedKernel_entry 𝔛 P A H j ψ hψ i ht htl)
    (fun x y hx => complexFibreReceivedLocalCorrectedKernel_target_zero 𝔛 P A H j ψ i t y hx)
    (fun x y hy => complexFibreReceivedLocalCorrectedKernel_source_zero 𝔛 P A H j ψ t (i,x) hy)

theorem complexFibreReceivedLocalCorrectedKernel_self
    (hψsupport : tsupport ψ ⊆ tsupport (complexFibrePartitionTargetCutoff 𝔛 P j))
    (t : ℝ) (x y : ℂ) :
    Kr t (j,x) y = (complexFibrePartitionChartWeight 𝔛 P j x : ℂ) * Klocal t x y := by
  apply complexFibreContinuousReceivingCoefficient_largerCutoff_self 𝔛 P j (fun z => Klocal t z y)
  apply Subset.trans _ hψsupport
  apply closure_minimal _ (isClosed_tsupport ψ)
  intro z hz
  by_contra hn
  exact (Function.mem_support.mp hz)
    (chartHeatLocalCorrectedKernel_target_zero (A.weight j.val) (H.weight j.val)
      (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ t hn y)

end ArithCoh.Archimedean.AtlasPort