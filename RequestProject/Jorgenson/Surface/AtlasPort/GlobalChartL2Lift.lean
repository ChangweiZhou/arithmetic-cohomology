module

public import RequestProject.Jorgenson.Surface.AtlasPort.ReceivingChartL2Bound
public import RequestProject.Jorgenson.Surface.AtlasPort.IntegratedFiniteNorms

/-! The receiving map into the original integrated line L2 completion.
Its bounded extension is constructed from genuine compact chart tests and
the already derived overlap/Jacobian bound. On supported columns the larger
cutoff cancels before taking the actual finite analysis coordinates. -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set MeasureTheory Filter

open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean.AtlasPort

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


variable (P : ComplexFibreFiniteFramePartition 𝔛)
  (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)

/-- The actual smooth receiving section, embedded in its integrated completion. -/
def complexFibreGlobalChartTestL2Lift (j : P.frames)
    (ζ : 𝓓(complexFibreLineFrameTarget 𝔛 j.val, ℝ)) :
    𝓓((⊤ : Opens ℂ), ℂ) →ₗ[ℂ] ComplexFibreLineL2 𝔛 P A H :=
  (complexFibreLineL2Embedding 𝔛 P A H).toLinearMap.comp
    ((complexFibreLineEnergySectionEquiv 𝔛 P A H).symm.toLinearMap.comp
      (complexFibreGlobalChartTestLift 𝔛 j.val ζ))

theorem exists_complexFibreGlobalChartTestL2Lift_norm_bound (j : P.frames)
    (ζ : 𝓓(complexFibreLineFrameTarget 𝔛 j.val, ℝ)) :
    ∃ B ≥ 0, ∀ f : 𝓓((⊤ : Opens ℂ), ℂ),
      ‖complexFibreGlobalChartTestL2Lift 𝔛 P A H j ζ f‖ ≤ B * ‖chartTestL2 f‖ := by
  obtain ⟨B₀, hB₀, hb₀⟩ :=
    exists_complexFibreFiniteL2_integrated_lower_bound 𝔛 P A H
  obtain ⟨B₁, hB₁, hb₁⟩ :=
    exists_complexFibreReceivingCoordinates_norm_bound 𝔛 P j ζ
  refine ⟨B₀ * B₁, mul_nonneg hB₀ hB₁, ?_⟩
  intro f
  change ‖complexFibreLineL2Embedding 𝔛 P A H
    ((complexFibreLineEnergySectionEquiv 𝔛 P A H).symm
      (complexFibreGlobalChartTestLift 𝔛 j.val ζ f))‖ ≤ _
  rw [LinearIsometry.norm_map]
  calc
    _ ≤ B₀ * ‖complexFibreFiniteL2Coordinates 𝔛 P
        (complexFibreGlobalChartTestLift 𝔛 j.val ζ f)‖ := by
      simpa only [LinearEquiv.apply_symm_apply] using
        hb₀ ((complexFibreLineEnergySectionEquiv 𝔛 P A H).symm
          (complexFibreGlobalChartTestLift 𝔛 j.val ζ f))
    _ ≤ B₀ * (B₁ * ‖chartTestL2 f‖) := mul_le_mul_of_nonneg_left (hb₁ f) hB₀
    _ = _ := (mul_assoc _ _ _).symm

/-- The receiving operator for an arbitrary genuine chart cutoff. -/
def complexFibreGlobalChartL2Lift (j : P.frames)
    (ζ : 𝓓(complexFibreLineFrameTarget 𝔛 j.val, ℝ)) :
    ChartL2 →L[ℂ] ComplexFibreLineL2 𝔛 P A H :=
  (complexFibreGlobalChartTestL2Lift 𝔛 P A H j ζ).extendOfNorm
    (chartTestL2Linear ⊤)

theorem complexFibreGlobalChartL2Lift_coe (j : P.frames)
    (ζ : 𝓓(complexFibreLineFrameTarget 𝔛 j.val, ℝ))
    (f : 𝓓((⊤ : Opens ℂ), ℂ)) :
    complexFibreGlobalChartL2Lift 𝔛 P A H j ζ (chartTestL2 f) =
      complexFibreGlobalChartTestL2Lift 𝔛 P A H j ζ f := by
  obtain ⟨B, _, hb⟩ := exists_complexFibreGlobalChartTestL2Lift_norm_bound 𝔛 P A H j ζ
  exact LinearMap.extendOfNorm_eq denseRange_chartTestL2 ⟨B, hb⟩ f

theorem exists_complexFibreGlobalChartL2Lift_norm_bound (j : P.frames)
    (ζ : 𝓓(complexFibreLineFrameTarget 𝔛 j.val, ℝ)) :
    ∃ B ≥ 0, ‖complexFibreGlobalChartL2Lift 𝔛 P A H j ζ‖ ≤ B := by
  obtain ⟨B, hB, hb⟩ := exists_complexFibreGlobalChartTestL2Lift_norm_bound 𝔛 P A H j ζ
  exact ⟨B, hB, LinearMap.opNorm_extendOfNorm_le denseRange_chartTestL2 hB hb⟩

theorem complexFibreLineL2FiniteCoordinates_globalChartLift_coe (j : P.frames)
    (ζ : 𝓓(complexFibreLineFrameTarget 𝔛 j.val, ℝ))
    (f : 𝓓((⊤ : Opens ℂ), ℂ)) :
    complexFibreLineL2FiniteCoordinates 𝔛 P A H
      (complexFibreGlobalChartL2Lift 𝔛 P A H j ζ (chartTestL2 f)) =
      complexFibreFiniteL2Coordinates 𝔛 P
        (complexFibreGlobalChartTestLift 𝔛 j.val ζ f) := by
  rw [complexFibreGlobalChartL2Lift_coe]
  change complexFibreLineL2FiniteCoordinates 𝔛 P A H
    (complexFibreLineL2Embedding 𝔛 P A H
      ((complexFibreLineEnergySectionEquiv 𝔛 P A H).symm
        (complexFibreGlobalChartTestLift 𝔛 j.val ζ f))) = _
  rw [complexFibreLineL2FiniteCoordinates_coe, LinearEquiv.apply_symm_apply]

/-- The larger receiving cutoff really acts as one on every supported chart
column. This is an equality in the original Hilbert completion. -/
theorem complexFibreGlobalChartL2Lift_largerCutoff (j : P.frames)
    (u : 𝓓(complexFibreLineFrameTarget 𝔛 j.val, ℂ))
    (hu : tsupport u ⊆ tsupport (complexFibrePartitionTargetCutoff 𝔛 P j)) :
    complexFibreGlobalChartL2Lift 𝔛 P A H j
      (complexFibrePartitionLargerTargetCutoff 𝔛 P j) (chartTestL2 u) =
      complexFibreLineL2Embedding 𝔛 P A H
        ((complexFibreLineEnergySectionEquiv 𝔛 P A H).symm
          (complexFibreGlobalChartTestSection 𝔛 j.val u)) := by
  rw [← chartCoefficientTestOnPlane_l2 u, complexFibreGlobalChartL2Lift_coe]
  change complexFibreLineL2Embedding 𝔛 P A H
    ((complexFibreLineEnergySectionEquiv 𝔛 P A H).symm
      (complexFibreGlobalChartTestLift 𝔛 j.val
        (complexFibrePartitionLargerTargetCutoff 𝔛 P j)
          (chartCoefficientTestOnPlane u))) = _
  rw [complexFibreGlobalChartTestLift_largerCutoff 𝔛 P j u hu]

/-- Literal coordinate transport of a supported receiving column. The
partition weight and original line multiplier survive, and ζ cancels. -/
theorem complexFibreLineL2FiniteCoordinates_receivingColumn_ae (i j : P.frames)
    (u : 𝓓(complexFibreLineFrameTarget 𝔛 j.val, ℂ))
    (hu : tsupport u ⊆ tsupport (complexFibrePartitionTargetCutoff 𝔛 P j)) :
    (complexFibreLineL2FiniteCoordinates 𝔛 P A H
      (complexFibreGlobalChartL2Lift 𝔛 P A H j
        (complexFibrePartitionLargerTargetCutoff 𝔛 P j) (chartTestL2 u)) i : ℂ → ℂ)
      =ᵐ[volume] fun x =>
        complexFibreChartKernelTransport 𝔛 P i j (fun _ z _ => u z) 0 x 0 := by
  rw [← chartCoefficientTestOnPlane_l2 u,
    complexFibreLineL2FiniteCoordinates_globalChartLift_coe]
  change (chartTestL2 (complexFibrePartitionCoefficientTest 𝔛 P i
    (complexFibreGlobalChartTestLift 𝔛 j.val
      (complexFibrePartitionLargerTargetCutoff 𝔛 P j)
        (chartCoefficientTestOnPlane u))) : ℂ → ℂ) =ᵐ[volume] _
  exact (coeFn_chartTestL2 _).trans (Eventually.of_forall (fun x =>
    complexFibrePartitionCoefficientTest_receivingColumn 𝔛 P i j u hu x))

end ArithCoh.Archimedean.AtlasPort