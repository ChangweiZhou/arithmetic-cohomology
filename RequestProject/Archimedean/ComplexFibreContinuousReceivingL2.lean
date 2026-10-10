module

public import RequestProject.Archimedean.ComplexFibreContinuousReceivingCoefficient
public import RequestProject.Archimedean.ComplexFibreGlobalChartL2Lift
public import RequestProject.Archimedean.ChartContinuousCompactTestApprox

/-! The genuine receiving operator has its literal coordinate formula on
continuous compact columns. Smooth compact approximation and dominated
plane-L2 convergence extend the already proved smooth receiving formula;
no coordinate identity is supplied as a hypothesis. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance continuousReceivingL2PointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

local notation "Co" => complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H

theorem complexFibreLineL2FiniteCoordinates_receivingContinuous_ae
    (i j : P.frames) (ζ : 𝓓(complexFibreLineFrameTarget C σ hSmooth L j.val, ℝ))
    (f : ℂ → ℂ) (hf : Continuous f) (hfc : HasCompactSupport f)
    (u : ChartL2) (hu : (u : ℂ → ℂ) =ᵐ[volume] f) :
    (Co (complexFibreGlobalChartL2Lift C σ hSmooth L P A H j ζ u) i : ℂ → ℂ) =ᵐ[volume]
      complexFibreContinuousReceivingCoefficient C σ hSmooth L P i j ζ f := by
  obtain ⟨B,hB,S₀,hS₀,a,haS,haB,haLim,haL2⟩ :=
    exists_chartContinuousCompactTestApprox f hf hfc u hu
  let R := complexFibreGlobalChartL2Lift C σ hSmooth L P A H j ζ
  let k := complexFibreContinuousReceivingCoefficient C σ hSmooth L P i j ζ
  let S := complexFibreReceivingOverlapCompact C σ hSmooth L P i j ζ
  have hS : IsCompact S := complexFibreReceivingOverlapCompact_isCompact C σ hSmooth L P i j ζ
  have hk : Continuous (k f) := continuous_complexFibreContinuousReceivingCoefficient C σ hSmooth L P i j ζ f hf
  have hkc : HasCompactSupport (k f) :=
    complexFibreContinuousReceivingCoefficient_hasCompactSupport C σ hSmooth L P i j ζ f
  have hmem : MemLp (k f) 2 (volume : Measure ℂ) := hk.memLp_of_hasCompactSupport hkc
  let v : ChartL2 := hmem.toLp (k f)
  let V : ℕ → ChartL2 := fun n => Co (R (chartTestL2 (a n))) i
  have hVa (n : ℕ) : (V n : ℂ → ℂ) =ᵐ[volume] k (a n) := by
    dsimp only [V,R]
    rw [complexFibreLineL2FiniteCoordinates_globalChartLift_coe]
    change (chartTestL2 (complexFibrePartitionCoefficientTest C σ hSmooth L P i
      (complexFibreGlobalChartTestLift C σ hSmooth L j.val ζ (a n))) : ℂ → ℂ) =ᵐ[volume] _
    apply (coeFn_chartTestL2 _).trans
    exact Eventually.of_forall fun x =>
      complexFibrePartitionCoefficientTest_receiving_apply C σ hSmooth L P i j ζ (a n) x
  obtain ⟨b,hb,hkb⟩ := exists_complexFibreContinuousReceivingCoefficient_norm_bound C σ hSmooth L P i j ζ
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
    · have hz : k F x = 0 := complexFibreContinuousReceivingCoefficient_zero_off C σ hSmooth L P i j ζ F hx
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
    (hfs : tsupport f ⊆ tsupport (complexFibrePartitionTargetCutoff C σ hSmooth L P j))
    (u : ChartL2) (hu : (u : ℂ → ℂ) =ᵐ[volume] f) :
    (Co (complexFibreGlobalChartL2Lift C σ hSmooth L P A H j
      (complexFibrePartitionLargerTargetCutoff C σ hSmooth L P j) u) i : ℂ → ℂ) =ᵐ[volume]
      fun x => complexFibreChartKernelTransport C σ hSmooth L P i j (fun _ z _ => f z) 0 x 0 := by
  have hfc : HasCompactSupport f :=
    (complexFibrePartitionTargetCutoff C σ hSmooth L P j).hasCompactSupport.of_isClosed_subset
      (isClosed_tsupport f) hfs
  apply (complexFibreLineL2FiniteCoordinates_receivingContinuous_ae C σ hSmooth L P A H i j
    (complexFibrePartitionLargerTargetCutoff C σ hSmooth L P j) f hf hfc u hu).trans
  apply Eventually.of_forall
  intro x
  change complexFibreContinuousReceivingCoefficient C σ hSmooth L P i j
    (complexFibrePartitionLargerTargetCutoff C σ hSmooth L P j) f x =
      complexFibreChartKernelTransport C σ hSmooth L P i j (fun _ z _ => f z) 0 x 0
  let Tij := (complexFibreLineFrameChart C σ hSmooth L i.val).symm.trans
    (complexFibreLineFrameChart C σ hSmooth L j.val)
  by_cases hx : x ∈ Tij.source
  · rw [complexFibreChartKernelTransport_apply C σ hSmooth L P i j (fun _ z _ => f z) 0 x 0 hx]
    change (P.weight i ((complexFibreLineFrameChart C σ hSmooth L i.val).symm x) : ℂ) *
      complexFibreLineFrameCoefficient C σ hSmooth L i.val j.val x *
      (complexFibrePartitionLargerTargetCutoff C σ hSmooth L P j (Tij x) : ℂ) * f (Tij x) = _
    by_cases hy : Tij x ∈ tsupport f
    · rw [complexFibrePartitionLargerTargetCutoff_eq_one C σ hSmooth L P j (hfs hy),
        Complex.ofReal_one, mul_one]
    · rw [image_eq_zero_of_notMem_tsupport hy, mul_zero, mul_zero]
  · simp only [complexFibreChartKernelTransport,
      complexFibreContinuousReceivingCoefficient, complexFibreReceivingMultiplier,
      complexFibreLineFrameCoefficient_eq_zero_off_overlap C σ hSmooth L i.val j.val x hx,
      mul_zero, zero_mul, ite_self]

end ArithCoh.Archimedean
