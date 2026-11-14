module

public import RequestProject.Jorgenson.Surface.AtlasPort.FrozenOriginalFormPairing
public import RequestProject.Jorgenson.Surface.AtlasPort.FrozenResidualChartFamily

/-! The received heat array has a genuine original Dolbeault graph witness
on every finite array input. It is the finite sum of the already constructed
local graph integrals. The receiving identity uses only R C = id. -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set MeasureTheory

open scoped ContDiff Distributions Topology

namespace ArithCoh.Archimedean.AtlasPort

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


variable (P : ComplexFibreFiniteFramePartition 𝔛)
  (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)

local notation "X" => ComplexFibreLineL2 𝔛 P A H
local notation "Y" => ComplexFibreFormL2 𝔛 P H
local notation "G" => complexFibreIntegratedGlobalGraph 𝔛 P A H
local notation "J" => complexFibreIntegratedGlobalGraphInput 𝔛 P A H
local notation "D" => complexFibreIntegratedGlobalGraphDerivative 𝔛 P A H
local notation "T" => complexFibreIntegratedDbarOperator 𝔛 P A H
local notation "R" => complexFibreFiniteChartSynthesis 𝔛 P A H
local notation "C₀" => complexFibreLineL2FiniteCoordinates 𝔛 P A H
local notation "Q" => complexFibreFrozenChartKernelOperator 𝔛 P A H
local notation "E" => complexFibreFrozenResidualChartFamily 𝔛 P A H
local notation "g" => complexFibreLocalFrozenOriginalGraphIntegral 𝔛 P A H

local instance receivedArrayGraphComplex : NormedSpace ℂ G := Submodule.normedSpace _
local instance receivedArrayGraphReal : NormedSpace ℝ G := NormedSpace.restrictScalars ℝ ℂ G
local instance receivedArrayGraphDerivativeReal : NormedSpace ℝ Y := NormedSpace.restrictScalars ℝ ℂ Y

theorem complexFibreFrozenChartKernelOperator_received (t : ℝ) (u : P.frames → ChartL2) :
    R (Q t u) = R (complexFibreFrozenChartDiagonal 𝔛 P A t u) := by
  change R (C₀ (R (complexFibreFrozenChartDiagonal 𝔛 P A t u))) = _
  rw [complexFibreFiniteChartSynthesis_coordinates]

theorem complexFibreFrozenResidualChartFamily_received (t : ℝ) (u : P.frames → ChartL2) :
    R (E t u) = R (fun j => complexFibreLocalFrozenResidualFamily 𝔛 P A H j t (u j)) := by
  rw [complexFibreFrozenResidualChartFamily_apply, complexFibreFiniteChartSynthesis_coordinates]

def complexFibreFrozenReceivedArrayGraph (t : ℝ) (u : P.frames → ChartL2) : G :=
  ∑ j : P.frames, g j t (u j)

local notation "GQ" => complexFibreFrozenReceivedArrayGraph 𝔛 P A H

theorem complexFibreFrozenReceivedArrayGraph_input {t : ℝ} (ht : 0 < t)
    (u : P.frames → ChartL2) : J (GQ t u) = R (Q t u) := by
  classical
  rw [complexFibreFrozenChartKernelOperator_received, complexFibreFiniteChartSynthesis_apply]
  simp only [complexFibreFrozenReceivedArrayGraph, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  simpa only [complexFibreFrozenChartDiagonal_apply, complexFibreFrozenResidualReceivingMap] using
    complexFibreLocalFrozenOriginalGraphIntegral_input 𝔛 P A H j ht (u j)

theorem complexFibreFrozenReceivedArrayGraph_coordinates (t : ℝ) (f : X) :
    GQ t (C₀ f) = complexFibreFrozenHeatParametrixOriginalGraph 𝔛 P A H t f := rfl

theorem complexFibreFrozenReceivedArray_mem_originalGraph {t : ℝ} (ht : 0 < t)
    (u : P.frames → ChartL2) : (R (Q t u), D (GQ t u)) ∈ (T).graph := by
  rw [← complexFibreFrozenReceivedArrayGraph_input 𝔛 P A H ht u,
    complexFibreIntegratedDbarOperator_graph]
  exact (GQ t u).property

theorem complexFibreFrozenReceivedArray_mem_dbarDomain {t : ℝ} (ht : 0 < t)
    (u : P.frames → ChartL2) : R (Q t u) ∈ (T).domain :=
  LinearPMap.mem_domain_of_mem_graph
    (complexFibreFrozenReceivedArray_mem_originalGraph 𝔛 P A H ht u)

theorem complexFibreFrozenReceivedArray_dbar {t : ℝ} (ht : 0 < t)
    (u : P.frames → ChartL2) :
    T ⟨R (Q t u), complexFibreFrozenReceivedArray_mem_dbarDomain 𝔛 P A H ht u⟩ =
      D (GQ t u) := by
  exact (T).mem_graph_snd_inj ((T).mem_graph _)
    (complexFibreFrozenReceivedArray_mem_originalGraph 𝔛 P A H ht u) rfl

theorem exists_complexFibreFrozenReceivedArrayGraph_derivative_bound :
    ∃ B > 0, ∀ t > 0, ∀ u : P.frames → ChartL2,
      ‖D (GQ t u)‖ ≤ B * (1 + 1 / Real.sqrt t) * ‖u‖ := by
  classical
  choose b hb hbound using fun j : P.frames =>
    exists_complexFibreLocalFrozenOriginalGraphIntegral_derivative_bound 𝔛 P A H j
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
        𝔛 P A H j (u j) hr)

end ArithCoh.Archimedean.AtlasPort