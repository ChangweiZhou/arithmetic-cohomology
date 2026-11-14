module

public import RequestProject.Jorgenson.Surface.AtlasPort.ContinuousReceivingCoefficient
public import RequestProject.Jorgenson.Surface.AtlasPort.GlobalChartL2Lift
public import RequestProject.Archimedean.ChartContinuousCompactTestApprox

/-! The genuine receiving operator has its literal coordinate formula on
continuous compact columns. Smooth compact approximation and dominated
plane-L2 convergence extend the already proved smooth receiving formula;
no coordinate identity is supplied as a hypothesis. -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set MeasureTheory Filter

open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean.AtlasPort

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


variable (P : ComplexFibreFiniteFramePartition 𝔛)
  (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)

local notation "Co" => complexFibreLineL2FiniteCoordinates 𝔛 P A H

theorem complexFibreLineL2FiniteCoordinates_receivingContinuous_ae
    (i j : P.frames) (ζ : 𝓓(complexFibreLineFrameTarget 𝔛 j.val, ℝ))
    (f : ℂ → ℂ) (hf : Continuous f) (hfc : HasCompactSupport f)
    (u : ChartL2) (hu : (u : ℂ → ℂ) =ᵐ[volume] f) :
    (Co (complexFibreGlobalChartL2Lift 𝔛 P A H j ζ u) i : ℂ → ℂ) =ᵐ[volume]
      complexFibreContinuousReceivingCoefficient 𝔛 P i j ζ f := by
  obtain ⟨B,hB,S₀,hS₀,a,haS,haB,haLim,haL2⟩ :=
    exists_chartContinuousCompactTestApprox f hf hfc u hu
  let R := complexFibreGlobalChartL2Lift 𝔛 P A H j ζ
  let k := complexFibreContinuousReceivingCoefficient 𝔛 P i j ζ
  let S := complexFibreReceivingOverlapCompact 𝔛 P i j ζ
  have hS : IsCompact S := complexFibreReceivingOverlapCompact_isCompact 𝔛 P i j ζ
  have hk : Continuous (k f) := continuous_complexFibreContinuousReceivingCoefficient 𝔛 P i j ζ f hf
  have hkc : HasCompactSupport (k f) :=
    complexFibreContinuousReceivingCoefficient_hasCompactSupport 𝔛 P i j ζ f
  have hmem : MemLp (k f) 2 (volume : Measure ℂ) := hk.memLp_of_hasCompactSupport hkc
  let v : ChartL2 := hmem.toLp (k f)
  let V : ℕ → ChartL2 := fun n => Co (R (chartTestL2 (a n))) i
  have hVa (n : ℕ) : (V n : ℂ → ℂ) =ᵐ[volume] k (a n) := by
    dsimp only [V,R]
    rw [complexFibreLineL2FiniteCoordinates_globalChartLift_coe]
    change (chartTestL2 (complexFibrePartitionCoefficientTest 𝔛 P i
      (complexFibreGlobalChartTestLift 𝔛 j.val ζ (a n))) : ℂ → ℂ) =ᵐ[volume] _
    apply (coeFn_chartTestL2 _).trans
    exact Eventually.of_forall fun x =>
      complexFibrePartitionCoefficientTest_receiving_apply 𝔛 P i j ζ (a n) x
  obtain ⟨b,hb,hkb⟩ := exists_complexFibreContinuousReceivingCoefficient_norm_bound 𝔛 P i j ζ
  have hfB (x : ℂ) : ‖f x‖ ≤ B :=
    le_of_tendsto (haLim x).norm (Eventually.of_forall fun n => haB n x)
  let W : ℂ → ℝ := S.indicator (fun _ => b*B)
  have hW : Integrable (fun x => W x ^ 2) := by
    have hi : Integrable (S.indicator (fun _ : ℂ => (b*B)^2)) :=
      (integrable_indicator_iff hS.measurableSet).mpr (integrableOn_const hS.measure_lt_top.ne)
    convert hi using 1
    funext x
    by_cases hx : x ∈ S
    · simp only [W, indicator_of_mem hx]
    · simp only [W, indicator_of_notMem hx, zero_pow (by decide : 2 ≠ 0)]
  have hWk (F : ℂ → ℂ) (hF : ∀ x, ‖F x‖ ≤ B) (x : ℂ) : ‖k F x‖ ≤ W x := by
    by_cases hx : x ∈ S
    · simp only [W, indicator_of_mem hx]
      exact (hkb F x).trans (mul_le_mul_of_nonneg_left (hF _) hb)
    · have hz : k F x = 0 := complexFibreContinuousReceivingCoefficient_zero_off 𝔛 P i j ζ F hx
      simp only [W, indicator_of_notMem hx, hz, norm_zero, le_refl]
  have hpoint (x : ℂ) : Tendsto (fun n => k (a n) x) atTop (𝓝 (k f x)) := by
    exact tendsto_const_nhds.mul (haLim _)
  have hVlim : Tendsto V atTop (𝓝 v) :=
    tendsto_planeL2_of_dominated_representatives V v (fun n => k (a n)) (k f)
      hVa hmem.coeFn_toLp W hW
      (Eventually.of_forall fun n => Eventually.of_forall (hWk (a n) (haB n)))
      (Eventually.of_forall (hWk f hfB)) (Eventually.of_forall hpoint)
  have hcont : Continuous (fun w : ChartL2 => Co (R w) i) :=
    (continuous_apply i).comp ((Co).continuous.comp R.continuous)
  have hVlim' : Tendsto V atTop (𝓝 (Co (R u) i)) := (hcont.tendsto u).comp haL2
  have heq : Co (R u) i = v := tendsto_nhds_unique hVlim' hVlim
  rw [heq]
  exact hmem.coeFn_toLp

theorem complexFibreLineL2FiniteCoordinates_largerCutoffContinuous_ae
    (i j : P.frames) (f : ℂ → ℂ) (hf : Continuous f)
    (hfs : tsupport f ⊆ tsupport (complexFibrePartitionTargetCutoff 𝔛 P j))
    (u : ChartL2) (hu : (u : ℂ → ℂ) =ᵐ[volume] f) :
    (Co (complexFibreGlobalChartL2Lift 𝔛 P A H j
      (complexFibrePartitionLargerTargetCutoff 𝔛 P j) u) i : ℂ → ℂ) =ᵐ[volume]
      fun x => complexFibreChartKernelTransport 𝔛 P i j (fun _ z _ => f z) 0 x 0 := by
  have hfc : HasCompactSupport f :=
    (complexFibrePartitionTargetCutoff 𝔛 P j).hasCompactSupport.of_isClosed_subset
      (isClosed_tsupport f) hfs
  apply (complexFibreLineL2FiniteCoordinates_receivingContinuous_ae 𝔛 P A H i j
    (complexFibrePartitionLargerTargetCutoff 𝔛 P j) f hf hfc u hu).trans
  apply Eventually.of_forall
  intro x
  change complexFibreContinuousReceivingCoefficient 𝔛 P i j
    (complexFibrePartitionLargerTargetCutoff 𝔛 P j) f x =
      complexFibreChartKernelTransport 𝔛 P i j (fun _ z _ => f z) 0 x 0
  let Tij := (complexFibreLineFrameChart 𝔛 i.val).symm.trans
    (complexFibreLineFrameChart 𝔛 j.val)
  by_cases hx : x ∈ Tij.source
  · rw [complexFibreChartKernelTransport_apply 𝔛 P i j (fun _ z _ => f z) 0 x 0 hx]
    change (P.weight i ((complexFibreLineFrameChart 𝔛 i.val).symm x) : ℂ) *
      complexFibreLineFrameCoefficient 𝔛 i.val j.val x *
      (complexFibrePartitionLargerTargetCutoff 𝔛 P j (Tij x) : ℂ) * f (Tij x) = _
    by_cases hy : Tij x ∈ tsupport f
    · rw [complexFibrePartitionLargerTargetCutoff_eq_one 𝔛 P j (hfs hy),
        Complex.ofReal_one, mul_one]
    · rw [image_eq_zero_of_notMem_tsupport hy, mul_zero, mul_zero]
  · simp only [complexFibreChartKernelTransport,
      complexFibreContinuousReceivingCoefficient, complexFibreReceivingMultiplier,
      complexFibreLineFrameCoefficient_eq_zero_off_overlap 𝔛 i.val j.val x hx,
      mul_zero, zero_mul, ite_self]

end ArithCoh.Archimedean.AtlasPort