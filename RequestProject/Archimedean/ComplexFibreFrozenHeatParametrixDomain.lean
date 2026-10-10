module

public import RequestProject.Archimedean.ComplexFibreFrozenOriginalGraphColumns

/-! The actual Q0 parametrix lies in the original closed Dolbeault domain.
Its graph witness is the finite sum of genuine receiving-chart column
integrals. The derivative has the proved B(1+t^-1/2) bound on the original
integrated Hilbert carrier. No heat identification or stronger derivative
integrability is assumed. Fresh Lean validation is required. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Distributions Topology

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance frozenHeatParametrixDomainPointTopology :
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

local instance frozenHeatParametrixDomainComplex : NormedSpace ℂ G := Submodule.normedSpace _

def complexFibreFrozenHeatParametrixOriginalGraph (t : ℝ) (u : X) : G :=
  ∑ j : P.frames, complexFibreLocalFrozenOriginalGraphIntegral C σ hSmooth L P A H j t
    (complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H u j)

theorem complexFibreFrozenHeatParametrixOriginalGraph_input {t : ℝ} (ht : 0 < t) (u : X) :
    J (complexFibreFrozenHeatParametrixOriginalGraph C σ hSmooth L P A H t u) =
      complexFibreFrozenHeatParametrix C σ hSmooth L P A H t u := by
  classical
  calc
    _ = ∑ j : P.frames, J (complexFibreLocalFrozenOriginalGraphIntegral C σ hSmooth L P A H j t
        (complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H u j)) := by
      simp only [complexFibreFrozenHeatParametrixOriginalGraph, map_sum]
    _ = ∑ j : P.frames, complexFibreFrozenResidualReceivingMap C σ hSmooth L P A H j
        (complexFibreLocalFrozenHeatOperator C σ hSmooth L P A j t
          (complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H u j)) := by
      apply Finset.sum_congr rfl
      intro j _
      exact complexFibreLocalFrozenOriginalGraphIntegral_input C σ hSmooth L P A H j ht _
    _ = _ := by
      simp only [complexFibreFrozenHeatParametrix, ContinuousLinearMap.comp_apply,
        complexFibreFiniteChartSynthesis_apply, complexFibreFrozenChartDiagonal_apply,
        complexFibreFrozenResidualReceivingMap]

theorem complexFibreFrozenHeatParametrix_mem_originalGraph {t : ℝ} (ht : 0 < t) (u : X) :
    (complexFibreFrozenHeatParametrix C σ hSmooth L P A H t u,
      D (complexFibreFrozenHeatParametrixOriginalGraph C σ hSmooth L P A H t u)) ∈ (T).graph := by
  rw [← complexFibreFrozenHeatParametrixOriginalGraph_input C σ hSmooth L P A H ht u,
    complexFibreIntegratedDbarOperator_graph]
  exact (complexFibreFrozenHeatParametrixOriginalGraph C σ hSmooth L P A H t u).property

theorem complexFibreFrozenHeatParametrix_mem_dbarDomain {t : ℝ} (ht : 0 < t) (u : X) :
    complexFibreFrozenHeatParametrix C σ hSmooth L P A H t u ∈ (T).domain :=
  LinearPMap.mem_domain_of_mem_graph
    (complexFibreFrozenHeatParametrix_mem_originalGraph C σ hSmooth L P A H ht u)

theorem complexFibreFrozenHeatParametrix_dbar {t : ℝ} (ht : 0 < t) (u : X) :
    T ⟨complexFibreFrozenHeatParametrix C σ hSmooth L P A H t u,
      complexFibreFrozenHeatParametrix_mem_dbarDomain C σ hSmooth L P A H ht u⟩ =
      D (complexFibreFrozenHeatParametrixOriginalGraph C σ hSmooth L P A H t u) := by
  exact (T).mem_graph_snd_inj ((T).mem_graph _)
    (complexFibreFrozenHeatParametrix_mem_originalGraph C σ hSmooth L P A H ht u) rfl

theorem exists_complexFibreFrozenHeatParametrixOriginalGraph_derivative_bound :
    ∃ B > 0, ∀ t > 0, ∀ u : X,
      ‖D (complexFibreFrozenHeatParametrixOriginalGraph C σ hSmooth L P A H t u)‖ ≤
        B * (1 + 1 / Real.sqrt t) * ‖u‖ := by
  classical
  choose b hb hbound using fun j : P.frames =>
    exists_complexFibreLocalFrozenOriginalGraphIntegral_derivative_bound C σ hSmooth L P A H j
  let S := ∑ j : P.frames, b j
  let C₀ := complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H
  have hS : 0 ≤ S := Finset.sum_nonneg (fun j _ => (hb j).le)
  refine ⟨S * ‖C₀‖ + 1, by positivity, ?_⟩
  intro t ht u
  have hp : 0 ≤ 1 + 1 / Real.sqrt t := by positivity
  calc
    _ = ‖∑ j : P.frames, D (complexFibreLocalFrozenOriginalGraphIntegral C σ hSmooth L P A H j t (C₀ u j))‖ := by
      simp only [complexFibreFrozenHeatParametrixOriginalGraph, map_sum, C₀]
    _ ≤ ∑ j : P.frames, ‖D (complexFibreLocalFrozenOriginalGraphIntegral C σ hSmooth L P A H j t (C₀ u j))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ j : P.frames, b j * (1 + 1 / Real.sqrt t) * (‖C₀‖ * ‖u‖) := by
      apply Finset.sum_le_sum
      intro j _
      exact (hbound j t ht (C₀ u j)).trans (mul_le_mul_of_nonneg_left
        ((norm_le_pi_norm (C₀ u) j).trans (C₀.le_opNorm u)) (mul_nonneg (hb j).le hp))
    _ = (S * ‖C₀‖) * (1 + 1 / Real.sqrt t) * ‖u‖ := by
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      dsimp [S]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hp) (norm_nonneg _)

theorem exists_complexFibreFrozenHeatParametrix_dbar_bound :
    ∃ B > 0, ∀ t (ht : 0 < t), ∀ u : X,
      ‖T ⟨complexFibreFrozenHeatParametrix C σ hSmooth L P A H t u,
        complexFibreFrozenHeatParametrix_mem_dbarDomain C σ hSmooth L P A H ht u⟩‖ ≤
        B * (1 + 1 / Real.sqrt t) * ‖u‖ := by
  obtain ⟨B, hB, hb⟩ := exists_complexFibreFrozenHeatParametrixOriginalGraph_derivative_bound
    C σ hSmooth L P A H
  refine ⟨B, hB, ?_⟩
  intro t ht u
  rw [complexFibreFrozenHeatParametrix_dbar C σ hSmooth L P A H ht u]
  exact hb t ht u

end ArithCoh.Archimedean
