module

public import RequestProject.Archimedean.ComplexFibrePartitionTargetCutoff
public import RequestProject.Archimedean.ChartL2CutoffMultiplier
public import RequestProject.Archimedean.ComplexFibreIntegratedFiniteNorms

/-! The actual full-array initial multiplier is ψ³. The original analysis
coordinates lie where ψ=1, so multiplication fixes precisely those inputs
without identifying the entire array with the original Hilbert space. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance frozenChartMultiplierPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)

theorem complexFibrePartitionTargetCutoffSquare_norm_le (j : P.frames) (x : ℂ) :
    ‖chartRealCutoffSquare (complexFibrePartitionTargetCutoff C σ hSmooth L P j) x‖ ≤ 1 := by
  rw [chartRealCutoffSquare_apply, norm_mul]
  exact (mul_le_mul
    (complexFibrePartitionTargetCutoff_norm_le C σ hSmooth L P j x)
    (complexFibrePartitionTargetCutoff_norm_le C σ hSmooth L P j x)
    (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

def complexFibreFrozenLocalMultiplier (j : P.frames) : ChartL2 →L[ℂ] ChartL2 :=
  chartCutoffL2Multiplier
    (chartRealCutoffSquare (complexFibrePartitionTargetCutoff C σ hSmooth L P j))
    (complexFibrePartitionTargetCutoff C σ hSmooth L P j)
    (complexFibrePartitionTargetCutoffSquare_norm_le C σ hSmooth L P j)
    (complexFibrePartitionTargetCutoff_norm_le C σ hSmooth L P j)

def complexFibreFrozenChartMultiplier : (P.frames → ChartL2) →L[ℂ] (P.frames → ChartL2) :=
  ContinuousLinearMap.pi (fun j => (complexFibreFrozenLocalMultiplier C σ hSmooth L P j).comp
    (ContinuousLinearMap.proj j : (P.frames → ChartL2) →L[ℂ] ChartL2))

@[simp] theorem complexFibreFrozenChartMultiplier_apply (u : P.frames → ChartL2) (j : P.frames) :
    complexFibreFrozenChartMultiplier C σ hSmooth L P u j =
      complexFibreFrozenLocalMultiplier C σ hSmooth L P j (u j) := rfl

theorem complexFibreFrozenLocalMultiplier_ae (j : P.frames) (u : ChartL2) :
    (complexFibreFrozenLocalMultiplier C σ hSmooth L P j u : ℂ → ℂ) =ᵐ[volume]
      fun x => (complexFibrePartitionTargetCutoff C σ hSmooth L P j x : ℂ) ^ 3 * u x := by
  filter_upwards [chartCutoffL2Multiplier_ae_eq
    (chartRealCutoffSquare (complexFibrePartitionTargetCutoff C σ hSmooth L P j))
    (complexFibrePartitionTargetCutoff C σ hSmooth L P j)
    (complexFibrePartitionTargetCutoffSquare_norm_le C σ hSmooth L P j)
    (complexFibrePartitionTargetCutoff_norm_le C σ hSmooth L P j) u] with x hx
  dsimp only [complexFibreFrozenLocalMultiplier]
  rw [hx, chartRealCutoffSquare_apply, Complex.ofReal_mul]
  ring

theorem complexFibreFrozenLocalMultiplier_partitionCoefficient (j : P.frames)
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤) :
    complexFibreFrozenLocalMultiplier C σ hSmooth L P j
      (chartTestL2 (complexFibrePartitionCoefficientTest C σ hSmooth L P j f)) =
      chartTestL2 (complexFibrePartitionCoefficientTest C σ hSmooth L P j f) := by
  apply chartCutoffL2Multiplier_eq_self_of_support
    _ _ _ _ _ (complexFibrePartitionChartCompact C σ hSmooth L P j)
  · filter_upwards [coeFn_chartTestL2 (complexFibrePartitionCoefficientTest C σ hSmooth L P j f)]
      with x hx
    intro hs
    rw [hx]
    exact image_eq_zero_of_notMem_tsupport
      (fun h => hs (complexFibrePartitionCoefficientTest_tsupport C σ hSmooth L P j f h))
  · intro x hx
    simp only [chartRealCutoffSquare_apply,
      complexFibrePartitionTargetCutoff_eq_one C σ hSmooth L P j hx, one_mul]
  · exact fun x hx => complexFibrePartitionTargetCutoff_eq_one C σ hSmooth L P j hx

variable (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

theorem complexFibreFrozenChartMultiplier_coordinates_coe
    (f : ComplexFibreLineEnergySection C σ hSmooth L P A H) :
    complexFibreFrozenChartMultiplier C σ hSmooth L P
      (complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H
        (complexFibreLineL2Embedding C σ hSmooth L P A H f)) =
      complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H
        (complexFibreLineL2Embedding C σ hSmooth L P A H f) := by
  rw [complexFibreLineL2FiniteCoordinates_coe]
  funext j
  exact complexFibreFrozenLocalMultiplier_partitionCoefficient C σ hSmooth L P j
    (complexFibreLineEnergySectionEquiv C σ hSmooth L P A H f)

theorem complexFibreFrozenChartMultiplier_coordinates
    (f : ComplexFibreLineL2 C σ hSmooth L P A H) :
    complexFibreFrozenChartMultiplier C σ hSmooth L P
      (complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H f) =
      complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H f := by
  apply (complexFibreLineL2Embedding_denseRange C σ hSmooth L P A H).induction_on
    (p := fun f => complexFibreFrozenChartMultiplier C σ hSmooth L P
      (complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H f) =
      complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H f) f
  · exact isClosed_eq
      ((complexFibreFrozenChartMultiplier C σ hSmooth L P).continuous.comp
        (complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H).continuous)
      (complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H).continuous
  · exact complexFibreFrozenChartMultiplier_coordinates_coe C σ hSmooth L P A H

end ArithCoh.Archimedean
