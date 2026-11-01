module

public import RequestProject.Jorgenson.Surface.AtlasPort.PartitionTargetCutoff
public import RequestProject.Archimedean.ChartL2CutoffMultiplier
public import RequestProject.Jorgenson.Surface.AtlasPort.IntegratedFiniteNorms

/-! The actual full-array initial multiplier is ψ³. The original analysis
coordinates lie where ψ=1, so multiplication fixes precisely those inputs
without identifying the entire array with the original Hilbert space. -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set MeasureTheory Filter

open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean.AtlasPort

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


variable (P : ComplexFibreFiniteFramePartition 𝔛)

theorem complexFibrePartitionTargetCutoffSquare_norm_le (j : P.frames) (x : ℂ) :
    ‖chartRealCutoffSquare (complexFibrePartitionTargetCutoff 𝔛 P j) x‖ ≤ 1 := by
  rw [chartRealCutoffSquare_apply, norm_mul]
  exact (mul_le_mul
    (complexFibrePartitionTargetCutoff_norm_le 𝔛 P j x)
    (complexFibrePartitionTargetCutoff_norm_le 𝔛 P j x)
    (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

def complexFibreFrozenLocalMultiplier (j : P.frames) : ChartL2 →L[ℂ] ChartL2 :=
  chartCutoffL2Multiplier
    (chartRealCutoffSquare (complexFibrePartitionTargetCutoff 𝔛 P j))
    (complexFibrePartitionTargetCutoff 𝔛 P j)
    (complexFibrePartitionTargetCutoffSquare_norm_le 𝔛 P j)
    (complexFibrePartitionTargetCutoff_norm_le 𝔛 P j)

def complexFibreFrozenChartMultiplier : (P.frames → ChartL2) →L[ℂ] (P.frames → ChartL2) :=
  ContinuousLinearMap.pi (fun j => (complexFibreFrozenLocalMultiplier 𝔛 P j).comp
    (ContinuousLinearMap.proj j : (P.frames → ChartL2) →L[ℂ] ChartL2))

@[simp] theorem complexFibreFrozenChartMultiplier_apply (u : P.frames → ChartL2) (j : P.frames) :
    complexFibreFrozenChartMultiplier 𝔛 P u j =
      complexFibreFrozenLocalMultiplier 𝔛 P j (u j) := rfl

theorem complexFibreFrozenLocalMultiplier_ae (j : P.frames) (u : ChartL2) :
    (complexFibreFrozenLocalMultiplier 𝔛 P j u : ℂ → ℂ) =ᵐ[volume]
      fun x => (complexFibrePartitionTargetCutoff 𝔛 P j x : ℂ) ^ 3 * u x := by
  filter_upwards [chartCutoffL2Multiplier_ae_eq
    (chartRealCutoffSquare (complexFibrePartitionTargetCutoff 𝔛 P j))
    (complexFibrePartitionTargetCutoff 𝔛 P j)
    (complexFibrePartitionTargetCutoffSquare_norm_le 𝔛 P j)
    (complexFibrePartitionTargetCutoff_norm_le 𝔛 P j) u] with x hx
  dsimp only [complexFibreFrozenLocalMultiplier]
  rw [hx, chartRealCutoffSquare_apply, Complex.ofReal_mul]
  ring

theorem complexFibreFrozenLocalMultiplier_partitionCoefficient (j : P.frames)
    (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) :
    complexFibreFrozenLocalMultiplier 𝔛 P j
      (chartTestL2 (complexFibrePartitionCoefficientTest 𝔛 P j f)) =
      chartTestL2 (complexFibrePartitionCoefficientTest 𝔛 P j f) := by
  apply chartCutoffL2Multiplier_eq_self_of_support
    _ _ _ _ _ (complexFibrePartitionChartCompact 𝔛 P j)
  · filter_upwards [coeFn_chartTestL2 (complexFibrePartitionCoefficientTest 𝔛 P j f)]
      with x hx
    intro hs
    rw [hx]
    exact image_eq_zero_of_notMem_tsupport
      (fun h => hs (complexFibrePartitionCoefficientTest_tsupport 𝔛 P j f h))
  · intro x hx
    simp only [chartRealCutoffSquare_apply,
      complexFibrePartitionTargetCutoff_eq_one 𝔛 P j hx, one_mul]
  · exact fun x hx => complexFibrePartitionTargetCutoff_eq_one 𝔛 P j hx

variable (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)

theorem complexFibreFrozenChartMultiplier_coordinates_coe
    (f : ComplexFibreLineEnergySection 𝔛 P A H) :
    complexFibreFrozenChartMultiplier 𝔛 P
      (complexFibreLineL2FiniteCoordinates 𝔛 P A H
        (complexFibreLineL2Embedding 𝔛 P A H f)) =
      complexFibreLineL2FiniteCoordinates 𝔛 P A H
        (complexFibreLineL2Embedding 𝔛 P A H f) := by
  rw [complexFibreLineL2FiniteCoordinates_coe]
  funext j
  exact complexFibreFrozenLocalMultiplier_partitionCoefficient 𝔛 P j
    (complexFibreLineEnergySectionEquiv 𝔛 P A H f)

theorem complexFibreFrozenChartMultiplier_coordinates
    (f : ComplexFibreLineL2 𝔛 P A H) :
    complexFibreFrozenChartMultiplier 𝔛 P
      (complexFibreLineL2FiniteCoordinates 𝔛 P A H f) =
      complexFibreLineL2FiniteCoordinates 𝔛 P A H f := by
  apply (complexFibreLineL2Embedding_denseRange 𝔛 P A H).induction_on
    (p := fun f => complexFibreFrozenChartMultiplier 𝔛 P
      (complexFibreLineL2FiniteCoordinates 𝔛 P A H f) =
      complexFibreLineL2FiniteCoordinates 𝔛 P A H f) f
  · exact isClosed_eq
      ((complexFibreFrozenChartMultiplier 𝔛 P).continuous.comp
        (complexFibreLineL2FiniteCoordinates 𝔛 P A H).continuous)
      (complexFibreLineL2FiniteCoordinates 𝔛 P A H).continuous
  · exact complexFibreFrozenChartMultiplier_coordinates_coe 𝔛 P A H

end ArithCoh.Archimedean.AtlasPort