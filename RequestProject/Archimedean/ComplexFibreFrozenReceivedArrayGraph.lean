module

public import RequestProject.Archimedean.ComplexFibreFrozenOriginalFormPairing
public import RequestProject.Archimedean.ComplexFibreFrozenResidualChartFamily

/-! The received heat array has a genuine original Dolbeault graph witness
on every finite array input. It is the finite sum of the already constructed
local graph integrals. The receiving identity uses only R C = id. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Distributions Topology

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance receivedArrayGraphPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

local notation "X" => ComplexFibreLineL2 C σ hSmooth L P A H
local notation "Y" => ComplexFibreFormL2 C σ hSmooth L P H
local notation "G" => complexFibreIntegratedGlobalGraph C σ hSmooth L P A H
local notation "J" => complexFibreIntegratedGlobalGraphInput C σ hSmooth L P A H
local notation "D" => complexFibreIntegratedGlobalGraphDerivative C σ hSmooth L P A H
local notation "T" => complexFibreIntegratedDbarOperator C σ hSmooth L P A H
local notation "R" => complexFibreFiniteChartSynthesis C σ hSmooth L P A H
local notation "C₀" => complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H
local notation "Q" => complexFibreFrozenChartKernelOperator C σ hSmooth L P A H
local notation "E" => complexFibreFrozenResidualChartFamily C σ hSmooth L P A H
local notation "g" => complexFibreLocalFrozenOriginalGraphIntegral C σ hSmooth L P A H

local instance receivedArrayGraphComplex : NormedSpace ℂ G := Submodule.normedSpace _
local instance receivedArrayGraphReal : NormedSpace ℝ G := NormedSpace.restrictScalars ℝ ℂ G
local instance receivedArrayGraphDerivativeReal : NormedSpace ℝ Y := NormedSpace.restrictScalars ℝ ℂ Y

theorem complexFibreFrozenChartKernelOperator_received (t : ℝ) (u : P.frames → ChartL2) :
    R (Q t u) = R (complexFibreFrozenChartDiagonal C σ hSmooth L P A t u) := by
  change R (C₀ (R (complexFibreFrozenChartDiagonal C σ hSmooth L P A t u))) = _
  rw [complexFibreFiniteChartSynthesis_coordinates]

theorem complexFibreFrozenResidualChartFamily_received (t : ℝ) (u : P.frames → ChartL2) :
    R (E t u) = R (fun j => complexFibreLocalFrozenResidualFamily C σ hSmooth L P A H j t (u j)) := by
  rw [complexFibreFrozenResidualChartFamily_apply, complexFibreFiniteChartSynthesis_coordinates]

def complexFibreFrozenReceivedArrayGraph (t : ℝ) (u : P.frames → ChartL2) : G :=
  ∑ j : P.frames, g j t (u j)

local notation "GQ" => complexFibreFrozenReceivedArrayGraph C σ hSmooth L P A H

theorem complexFibreFrozenReceivedArrayGraph_input {t : ℝ} (ht : 0 < t)
    (u : P.frames → ChartL2) : J (GQ t u) = R (Q t u) := by
  classical
  rw [complexFibreFrozenChartKernelOperator_received, complexFibreFiniteChartSynthesis_apply]
  simp only [complexFibreFrozenReceivedArrayGraph, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  simpa only [complexFibreFrozenChartDiagonal_apply, complexFibreFrozenResidualReceivingMap] using
    complexFibreLocalFrozenOriginalGraphIntegral_input C σ hSmooth L P A H j ht (u j)

theorem complexFibreFrozenReceivedArrayGraph_coordinates (t : ℝ) (f : X) :
    GQ t (C₀ f) = complexFibreFrozenHeatParametrixOriginalGraph C σ hSmooth L P A H t f := rfl

theorem complexFibreFrozenReceivedArray_mem_originalGraph {t : ℝ} (ht : 0 < t)
    (u : P.frames → ChartL2) : (R (Q t u), D (GQ t u)) ∈ (T).graph := by
  rw [← complexFibreFrozenReceivedArrayGraph_input C σ hSmooth L P A H ht u,
    complexFibreIntegratedDbarOperator_graph]
  exact (GQ t u).property

theorem complexFibreFrozenReceivedArray_mem_dbarDomain {t : ℝ} (ht : 0 < t)
    (u : P.frames → ChartL2) : R (Q t u) ∈ (T).domain :=
  LinearPMap.mem_domain_of_mem_graph
    (complexFibreFrozenReceivedArray_mem_originalGraph C σ hSmooth L P A H ht u)

theorem complexFibreFrozenReceivedArray_dbar {t : ℝ} (ht : 0 < t)
    (u : P.frames → ChartL2) :
    T ⟨R (Q t u), complexFibreFrozenReceivedArray_mem_dbarDomain C σ hSmooth L P A H ht u⟩ =
      D (GQ t u) := by
  exact (T).mem_graph_snd_inj ((T).mem_graph _)
    (complexFibreFrozenReceivedArray_mem_originalGraph C σ hSmooth L P A H ht u) rfl

theorem exists_complexFibreFrozenReceivedArrayGraph_derivative_bound :
    ∃ B > 0, ∀ t > 0, ∀ u : P.frames → ChartL2,
      ‖D (GQ t u)‖ ≤ B * (1 + 1 / Real.sqrt t) * ‖u‖ := by
  classical
  choose b hb hbound using fun j : P.frames =>
    exists_complexFibreLocalFrozenOriginalGraphIntegral_derivative_bound C σ hSmooth L P A H j
  let S := ∑ j : P.frames, b j
  have hS : 0 ≤ S := Finset.sum_nonneg (fun j _ => (hb j).le)
  refine ⟨S + 1, by positivity, ?_⟩
  intro t ht u
  have hp : 0 ≤ 1 + 1 / Real.sqrt t := by positivity
  calc
    _ = ‖∑ j : P.frames, D (g j t (u j))‖ := by
      simp only [complexFibreFrozenReceivedArrayGraph, map_sum]
    _ ≤ ∑ j : P.frames, ‖D (g j t (u j))‖ := norm_sum_le _ _
    _ ≤ ∑ j : P.frames, b j * (1 + 1 / Real.sqrt t) * ‖u‖ := by
      apply Finset.sum_le_sum
      intro j _
      exact (hbound j t ht (u j)).trans (mul_le_mul_of_nonneg_left
        (norm_le_pi_norm u j) (mul_nonneg (hb j).le hp))
    _ = S * (1 + 1 / Real.sqrt t) * ‖u‖ := by
      rw [← Finset.sum_mul, ← Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hp) (norm_nonneg _)

theorem complexFibreFrozenReceivedArrayGraph_derivative_integrableOn
    (u : P.frames → ChartL2) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun t => D (GQ t u)) (Ioo 0 r) := by
  classical
  simpa only [complexFibreFrozenReceivedArrayGraph, map_sum] using
    integrable_finset_sum Finset.univ (fun j _ =>
      complexFibreLocalFrozenOriginalGraphIntegral_derivative_integrableOn
        C σ hSmooth L P A H j (u j) hr)

end ArithCoh.Archimedean
