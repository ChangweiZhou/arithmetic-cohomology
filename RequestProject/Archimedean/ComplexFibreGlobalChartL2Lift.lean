module

public import RequestProject.Archimedean.ComplexFibreReceivingChartL2Bound
public import RequestProject.Archimedean.ComplexFibreIntegratedFiniteNorms

/-! The receiving map into the original integrated line L2 completion.
Its bounded extension is constructed from genuine compact chart tests and
the already derived overlap/Jacobian bound. On supported columns the larger
cutoff cancels before taking the actual finite analysis coordinates. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance globalChartL2LiftPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

/-- The actual smooth receiving section, embedded in its integrated completion. -/
def complexFibreGlobalChartTestL2Lift (j : P.frames)
    (ζ : 𝓓(complexFibreLineFrameTarget C σ hSmooth L j.val, ℝ)) :
    𝓓((⊤ : Opens ℂ), ℂ) →ₗ[ℂ] ComplexFibreLineL2 C σ hSmooth L P A H :=
  (complexFibreLineL2Embedding C σ hSmooth L P A H).toLinearMap.comp
    ((complexFibreLineEnergySectionEquiv C σ hSmooth L P A H).symm.toLinearMap.comp
      (complexFibreGlobalChartTestLift C σ hSmooth L j.val ζ))

theorem exists_complexFibreGlobalChartTestL2Lift_norm_bound (j : P.frames)
    (ζ : 𝓓(complexFibreLineFrameTarget C σ hSmooth L j.val, ℝ)) :
    ∃ B ≥ 0, ∀ f : 𝓓((⊤ : Opens ℂ), ℂ),
      ‖complexFibreGlobalChartTestL2Lift C σ hSmooth L P A H j ζ f‖ ≤ B * ‖chartTestL2 f‖ := by
  obtain ⟨B₀, hB₀, hb₀⟩ :=
    exists_complexFibreFiniteL2_integrated_lower_bound C σ hSmooth L P A H
  obtain ⟨B₁, hB₁, hb₁⟩ :=
    exists_complexFibreReceivingCoordinates_norm_bound C σ hSmooth L P j ζ
  refine ⟨B₀ * B₁, mul_nonneg hB₀ hB₁, ?_⟩
  intro f
  change ‖complexFibreLineL2Embedding C σ hSmooth L P A H
    ((complexFibreLineEnergySectionEquiv C σ hSmooth L P A H).symm
      (complexFibreGlobalChartTestLift C σ hSmooth L j.val ζ f))‖ ≤ _
  rw [LinearIsometry.norm_map]
  calc
    _ ≤ B₀ * ‖complexFibreFiniteL2Coordinates C σ hSmooth L P
        (complexFibreGlobalChartTestLift C σ hSmooth L j.val ζ f)‖ := by
      simpa only [LinearEquiv.apply_symm_apply] using
        hb₀ ((complexFibreLineEnergySectionEquiv C σ hSmooth L P A H).symm
          (complexFibreGlobalChartTestLift C σ hSmooth L j.val ζ f))
    _ ≤ B₀ * (B₁ * ‖chartTestL2 f‖) := mul_le_mul_of_nonneg_left (hb₁ f) hB₀
    _ = _ := (mul_assoc _ _ _).symm

/-- The receiving operator for an arbitrary genuine chart cutoff. -/
def complexFibreGlobalChartL2Lift (j : P.frames)
    (ζ : 𝓓(complexFibreLineFrameTarget C σ hSmooth L j.val, ℝ)) :
    ChartL2 →L[ℂ] ComplexFibreLineL2 C σ hSmooth L P A H :=
  (complexFibreGlobalChartTestL2Lift C σ hSmooth L P A H j ζ).extendOfNorm
    (chartTestL2Linear ⊤)

theorem complexFibreGlobalChartL2Lift_coe (j : P.frames)
    (ζ : 𝓓(complexFibreLineFrameTarget C σ hSmooth L j.val, ℝ))
    (f : 𝓓((⊤ : Opens ℂ), ℂ)) :
    complexFibreGlobalChartL2Lift C σ hSmooth L P A H j ζ (chartTestL2 f) =
      complexFibreGlobalChartTestL2Lift C σ hSmooth L P A H j ζ f := by
  obtain ⟨B, _, hb⟩ := exists_complexFibreGlobalChartTestL2Lift_norm_bound C σ hSmooth L P A H j ζ
  exact LinearMap.extendOfNorm_eq denseRange_chartTestL2 ⟨B, hb⟩ f

theorem exists_complexFibreGlobalChartL2Lift_norm_bound (j : P.frames)
    (ζ : 𝓓(complexFibreLineFrameTarget C σ hSmooth L j.val, ℝ)) :
    ∃ B ≥ 0, ‖complexFibreGlobalChartL2Lift C σ hSmooth L P A H j ζ‖ ≤ B := by
  obtain ⟨B, hB, hb⟩ := exists_complexFibreGlobalChartTestL2Lift_norm_bound C σ hSmooth L P A H j ζ
  exact ⟨B, hB, LinearMap.opNorm_extendOfNorm_le denseRange_chartTestL2 hB hb⟩

theorem complexFibreLineL2FiniteCoordinates_globalChartLift_coe (j : P.frames)
    (ζ : 𝓓(complexFibreLineFrameTarget C σ hSmooth L j.val, ℝ))
    (f : 𝓓((⊤ : Opens ℂ), ℂ)) :
    complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H
      (complexFibreGlobalChartL2Lift C σ hSmooth L P A H j ζ (chartTestL2 f)) =
      complexFibreFiniteL2Coordinates C σ hSmooth L P
        (complexFibreGlobalChartTestLift C σ hSmooth L j.val ζ f) := by
  rw [complexFibreGlobalChartL2Lift_coe]
  change complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H
    (complexFibreLineL2Embedding C σ hSmooth L P A H
      ((complexFibreLineEnergySectionEquiv C σ hSmooth L P A H).symm
        (complexFibreGlobalChartTestLift C σ hSmooth L j.val ζ f))) = _
  rw [complexFibreLineL2FiniteCoordinates_coe, LinearEquiv.apply_symm_apply]

/-- The larger receiving cutoff really acts as one on every supported chart
column. This is an equality in the original Hilbert completion. -/
theorem complexFibreGlobalChartL2Lift_largerCutoff (j : P.frames)
    (u : 𝓓(complexFibreLineFrameTarget C σ hSmooth L j.val, ℂ))
    (hu : tsupport u ⊆ tsupport (complexFibrePartitionTargetCutoff C σ hSmooth L P j)) :
    complexFibreGlobalChartL2Lift C σ hSmooth L P A H j
      (complexFibrePartitionLargerTargetCutoff C σ hSmooth L P j) (chartTestL2 u) =
      complexFibreLineL2Embedding C σ hSmooth L P A H
        ((complexFibreLineEnergySectionEquiv C σ hSmooth L P A H).symm
          (complexFibreGlobalChartTestSection C σ hSmooth L j.val u)) := by
  rw [← chartCoefficientTestOnPlane_l2 u, complexFibreGlobalChartL2Lift_coe]
  change complexFibreLineL2Embedding C σ hSmooth L P A H
    ((complexFibreLineEnergySectionEquiv C σ hSmooth L P A H).symm
      (complexFibreGlobalChartTestLift C σ hSmooth L j.val
        (complexFibrePartitionLargerTargetCutoff C σ hSmooth L P j)
          (chartCoefficientTestOnPlane u))) = _
  rw [complexFibreGlobalChartTestLift_largerCutoff C σ hSmooth L P j u hu]

/-- Literal coordinate transport of a supported receiving column. The
partition weight and original line multiplier survive, and ζ cancels. -/
theorem complexFibreLineL2FiniteCoordinates_receivingColumn_ae (i j : P.frames)
    (u : 𝓓(complexFibreLineFrameTarget C σ hSmooth L j.val, ℂ))
    (hu : tsupport u ⊆ tsupport (complexFibrePartitionTargetCutoff C σ hSmooth L P j)) :
    (complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H
      (complexFibreGlobalChartL2Lift C σ hSmooth L P A H j
        (complexFibrePartitionLargerTargetCutoff C σ hSmooth L P j) (chartTestL2 u)) i : ℂ → ℂ)
      =ᵐ[volume] fun x =>
        complexFibreChartKernelTransport C σ hSmooth L P i j (fun _ z _ => u z) 0 x 0 := by
  rw [← chartCoefficientTestOnPlane_l2 u,
    complexFibreLineL2FiniteCoordinates_globalChartLift_coe]
  change (chartTestL2 (complexFibrePartitionCoefficientTest C σ hSmooth L P i
    (complexFibreGlobalChartTestLift C σ hSmooth L j.val
      (complexFibrePartitionLargerTargetCutoff C σ hSmooth L P j)
        (chartCoefficientTestOnPlane u))) : ℂ → ℂ) =ᵐ[volume] _
  exact (coeFn_chartTestL2 _).trans (Eventually.of_forall (fun x =>
    complexFibrePartitionCoefficientTest_receivingColumn C σ hSmooth L P i j u hu x))

end ArithCoh.Archimedean
