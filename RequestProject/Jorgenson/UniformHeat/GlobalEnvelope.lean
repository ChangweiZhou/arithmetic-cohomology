module

public import RequestProject.Jorgenson.UniformHeat.PlaneEnvelopes
public import RequestProject.Jorgenson.UniformHeat.TransportEnvelope
public import RequestProject.Jorgenson.UniformHeat.Gen.Base
public import RequestProject.Jorgenson.ForwardJorgensonWeightedSpectralTrace

/-!
# Uniform envelope data along the conformal family

For a smooth weight `Φ` (`W : ComplexFibreSmoothWeight`) and `A_u = e^{uΦ} A`, the frozen
parametrix `Q_u` and its residual `E_u` on the counted chart planes admit envelopes with
constants `B, b` independent of `u ∈ [0,1]` (`exists_uniform_frozenEnvelopes`). Hence there is
a single `FrozenEnvelopeData` constant pair valid for every `A_u`
(`conformalEnvelopeData`), so the generic Volterra window `min 1 (4πb)⁻²` is uniform.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean.UHG

open ArithCoh.Archimedean.UniformHeat

set_option synthInstance.maxHeartbeats 400000

variable {K : Type} [Field K] [NumberField K]
  {C : ProjectiveFlatRelativeCurve K} {σ : K →+* ℂ}
  {hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)} {L : C.X.Modules}

local instance globalEnvelopePointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

local instance globalEnvelopeIndexMeasurable : MeasurableSpace P.frames := ⊤

/-- The conformal family on the chart target of a frame. -/
def chartConformalFamily (W : ComplexFibreSmoothWeight C σ hSmooth L) (j : P.frames) :
    PlaneFamily (complexFibreLineFrameTarget C σ hSmooth L j.val) :=
  PlaneFamily.conformal (W.chart j.val) (A.weight j.val) (W.chart_contDiffOn j.val)
    (A.smooth j.val) (A.positive j.val)

theorem chartConformalFamily_A (W : ComplexFibreSmoothWeight C σ hSmooth L) (j : P.frames)
    (u : ℝ) : (chartConformalFamily P A W j).A u = (W.conformalArea A u).weight j.val := rfl

theorem exists_uniform_frozenEntry_envelope (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (i j : P.frames) :
    ∃ B > 0, ∀ u ∈ Icc (0 : ℝ) 1, MeasureHeatKernelEnvelope (volume : Measure ℂ)
      (complexFibreFrozenChartKernel C σ hSmooth L P (W.conformalArea A u) i j)
      (fun _ => B) 1 := by
  let F := chartConformalFamily P A W j
  let ψ := complexFibrePartitionTargetCutoff C σ hSmooth L P j
  have hψ (x : ℂ) : ‖ψ x‖ ≤ 1 := complexFibrePartitionTargetCutoff_norm_le C σ hSmooth L P j x
  have hsq (x : ℂ) : ‖chartRealCutoffSquare ψ x‖ ≤ 1 := by
    rw [chartRealCutoffSquare_apply, norm_mul]
    exact (mul_le_mul (hψ x) (hψ x) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  obtain ⟨B, hB, c, hc, hb⟩ :=
    exists_uniform_sourceFrozen_gaussian_bound F (chartRealCutoffSquare ψ) ψ hsq hψ
  obtain ⟨D, hD, he⟩ := exists_complexFibreChartKernelTransport_envelope_uniform
    C σ hSmooth L P i j hc
  refine ⟨D * B, mul_pos hD hB, fun u hu => ?_⟩
  have h := he (complexFibreFrozenLocalPlaneKernel C σ hSmooth L P (W.conformalArea A u) j)
    (fun _ => B) 1 (fun _ _ _ => hB.le)
    (fun t x hx y => complexFibreFrozenLocalPlaneKernel_target_zero C σ hSmooth L P
      (W.conformalArea A u) j t hx y)
    (fun t ht _ x y => by
      simpa only [complexFibreFrozenLocalPlaneKernel, if_pos ht] using hb u hu t ht x y)
    (measurable_complexFibreFrozenChartKernel C σ hSmooth L P (W.conformalArea A u) i j)
  exact h

theorem exists_uniform_frozenResidualEntry_envelope
    (W : ComplexFibreSmoothWeight C σ hSmooth L) (i j : P.frames) :
    ∃ b > 0, ∀ u ∈ Icc (0 : ℝ) 1, MeasureHeatKernelEnvelope (volume : Measure ℂ)
      (complexFibreFrozenResidualChartKernel C σ hSmooth L P (W.conformalArea A u) H i j)
      (fun t => b / Real.sqrt t) 1 := by
  let F := chartConformalFamily P A W j
  let ψ := complexFibrePartitionTargetCutoff C σ hSmooth L P j
  obtain ⟨B, hB, c, hc, hb⟩ := exists_uniform_compactResidualKernel_gaussian_bound F
    (H.weight j.val) (H.smooth j.val) (H.positive j.val)
    (postcompComplex (chartRealCutoffSquare ψ)) (postcompComplex ψ)
    (fun y => by
      rw [postcompComplex_norm]
      exact complexFibrePartitionTargetCutoff_norm_le C σ hSmooth L P j y)
  obtain ⟨D, hD, he⟩ := exists_complexFibreChartKernelTransport_envelope_uniform
    C σ hSmooth L P i j hc
  refine ⟨2 * D * B, by positivity, fun u hu => ?_⟩
  have h := he
    (complexFibreFrozenResidualLocalPlaneKernel C σ hSmooth L P (W.conformalArea A u) H j)
    (fun t => B * (1 + 1 / Real.sqrt t)) 1
    (fun t _ _ => mul_nonneg hB.le (by positivity))
    (fun t x hx y => complexFibreFrozenResidualLocalPlaneKernel_target_zero C σ hSmooth L P
      (W.conformalArea A u) H j t hx y)
    (fun t ht _ x y => hb u hu t ht x y)
    (measurable_complexFibreFrozenResidualChartKernel C σ hSmooth L P (W.conformalArea A u) H i j)
  apply measureHeatKernelEnvelope_mono_profile volume h
  intro t ht ht1
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hs1 : Real.sqrt t ≤ 1 := Real.sqrt_le_one.2 ht1
  have hi : 1 ≤ 1 / Real.sqrt t := (le_div_iff₀ hs).2 (by simpa using hs1)
  calc
    D * (B * (1 + 1 / Real.sqrt t)) ≤ D * (B * (1 / Real.sqrt t + 1 / Real.sqrt t)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (add_le_add hi le_rfl) hB.le) hD.le
    _ = _ := by ring

private theorem exists_finite_pair_upper' {I : Type*} [Fintype I]
    (b : I → I → ℝ) (hb : ∀ i j, 0 ≤ b i j) :
    ∃ B > 0, ∀ i j, b i j ≤ B := by
  classical
  let B := 1 + ∑ i : I, ∑ j : I, b i j
  have hs : 0 ≤ ∑ i : I, ∑ j : I, b i j :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hb i j))
  have hB : 0 < B := by dsimp [B]; linarith
  refine ⟨B, hB, fun i j => ?_⟩
  calc
    b i j ≤ ∑ k : I, b i k := Finset.single_le_sum (fun k _ => hb i k) (Finset.mem_univ j)
    _ ≤ ∑ k : I, ∑ l : I, b k l := Finset.single_le_sum
      (fun k _ => Finset.sum_nonneg (fun l _ => hb k l)) (Finset.mem_univ i)
    _ ≤ B := le_add_of_nonneg_left zero_le_one

/-- **Uniform envelopes along the conformal family.** -/
theorem exists_uniform_frozenEnvelopes (W : ComplexFibreSmoothWeight C σ hSmooth L) :
    ∃ B > 0, ∃ b > 0, ∀ u ∈ Icc (0 : ℝ) 1,
      MeasureHeatKernelEnvelope (finiteChartPlaneMeasure P.frames)
        (complexFibreFrozenCountedChartKernel C σ hSmooth L P (W.conformalArea A u))
        (fun _ => B) 1 ∧
      MeasureHeatKernelEnvelope (finiteChartPlaneMeasure P.frames)
        (complexFibreFrozenResidualCountedChartKernel C σ hSmooth L P (W.conformalArea A u) H)
        (heatResidualProfile b 0) 1 := by
  classical
  choose bQ hbQ hQ using exists_uniform_frozenEntry_envelope P A W
  choose bE hbE hE using exists_uniform_frozenResidualEntry_envelope P A H W
  obtain ⟨B, hB, hBb⟩ := exists_finite_pair_upper' bQ (fun i j => (hbQ i j).le)
  obtain ⟨b, hb, hbb⟩ := exists_finite_pair_upper' bE (fun i j => (hbE i j).le)
  refine ⟨((Fintype.card P.frames : ℝ) + 1) * B, by positivity,
    ((Fintype.card P.frames : ℝ) + 1) * b, by positivity, fun u hu => ⟨?_, ?_⟩⟩
  · have hcommon (i j : P.frames) : MeasureHeatKernelEnvelope (volume : Measure ℂ)
        (complexFibreFrozenChartKernel C σ hSmooth L P (W.conformalArea A u) i j)
        (fun _ => B) 1 :=
      measureHeatKernelEnvelope_mono_profile volume (hQ i j u hu) (fun _ _ _ => hBb i j)
    exact finiteChartArray_envelope P.frames
      (fun t i j x y => complexFibreFrozenChartKernel C σ hSmooth L P (W.conformalArea A u)
        i j t x y) (fun _ => B) 1 (fun _ _ _ => hB.le) hcommon
  · have hcommon (i j : P.frames) : MeasureHeatKernelEnvelope (volume : Measure ℂ)
        (complexFibreFrozenResidualChartKernel C σ hSmooth L P (W.conformalArea A u) H i j)
        (fun t => b / Real.sqrt t) 1 :=
      measureHeatKernelEnvelope_mono_profile volume (hE i j u hu)
        (fun t _ _ => div_le_div_of_nonneg_right (hbb i j) (Real.sqrt_nonneg t))
    have h := finiteChartArray_envelope P.frames
      (fun t i j x y => complexFibreFrozenResidualChartKernel C σ hSmooth L P
        (W.conformalArea A u) H i j t x y)
      (fun t => b / Real.sqrt t) 1 (fun t _ _ => div_nonneg hb.le (Real.sqrt_nonneg t)) hcommon
    convert h using 1
    funext t
    simp only [heatResidualProfile, pow_zero, mul_one]
    ring

/-- A uniform choice of envelope data for the conformal family. -/
theorem exists_conformalEnvelopeData (W : ComplexFibreSmoothWeight C σ hSmooth L) :
    ∃ B > 0, ∃ b > 0, ∀ u ∈ Icc (0 : ℝ) 1,
      ∃ ED : FrozenEnvelopeData C σ hSmooth L P (W.conformalArea A u) H,
        ED.B = B ∧ ED.b = b := by
  obtain ⟨B, hB, b, hb, h⟩ := exists_uniform_frozenEnvelopes P A H W
  exact ⟨B, hB, b, hb, fun u hu => ⟨⟨B, hB, (h u hu).1, b, hb, (h u hu).2⟩, rfl, rfl⟩⟩

end ArithCoh.Archimedean.UHG
