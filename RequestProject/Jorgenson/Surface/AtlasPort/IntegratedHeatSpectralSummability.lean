module

public import RequestProject.Jorgenson.Surface.AtlasPort.FrozenCorrectedSpectralIdentification
public import RequestProject.Jorgenson.Surface.AtlasPort.CorrectedOperatorSquareSum
public import RequestProject.Jorgenson.Surface.AtlasPort.SpectralHeatHalfTimeSquareSum

/-! Positive-time spectral heat summability from the actual corrected
operator, its bounded transport square bound, and genuine spectral heat
identification. The new identification and square-sum import chain must
be validated before this consumer is checked. No heat identification or
trace estimate is supplied as a hypothesis. -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set

open scoped Topology InnerProductSpace

namespace ArithCoh.Archimedean.AtlasPort

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


variable (P : ComplexFibreFiniteFramePartition 𝔛)
  (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)

local notation "I" => ComplexFibreIntegratedResolventBasisIndex 𝔛 P A H
local notation "B" => complexFibreIntegratedResolventHilbertBasis 𝔛 P A H
local notation "eigenvalue" => complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛 P A H
local notation "Heat" => complexFibreIntegratedHeatReal 𝔛 P A H
local notation "Op" => complexFibreFrozenCorrectedOperator 𝔛 P A H
local notation "τ" => complexFibreFrozenResidualResolventTime 𝔛 P A H
local notation "squareBound" => complexFibreFrozenCorrectedOperatorSquareBound 𝔛 P A H

theorem complexFibreIntegratedHeatReal_spectral_summable_of_halfTime_le
    {t : ℝ} (ht : 0 < t) (hhalf : t/2 ≤ τ) :
    Summable (fun i : I => Real.exp (-t * eigenvalue i)) ∧
      (∑' i : I, Real.exp (-t * eigenvalue i)) ≤ squareBound (t/2) := by
  have hhalfPos : 0 < t/2 := div_pos ht (by norm_num)
  have heq (i : I) : Op (t/2) (B i) = Heat (t/2) (B i) :=
    complexFibreFrozenCorrectedOperator_eq_integratedHeat 𝔛 P A H
      hhalfPos hhalf (B i)
  have h := complexFibreFrozenCorrectedOperator_basis_square_sum 𝔛 P A H
    (t/2) hhalfPos hhalf B
  simpa only [heq,complexFibreIntegratedHeatReal_halfTime_basis_norm_sq
    𝔛 P A H ht.le] using h

/-- A concrete positive-time bound, including both original bounded
transport factors through the corrected operator square bound. -/
def complexFibreIntegratedHeatSpectralSumBound (t : ℝ) : ℝ :=
  squareBound (min t (2 * τ) / 2)

theorem complexFibreIntegratedHeatReal_spectral_summable_and_bound
    {t : ℝ} (ht : 0 < t) :
    Summable (fun i : I => Real.exp (-t * eigenvalue i)) ∧
      (∑' i : I, Real.exp (-t * eigenvalue i)) ≤
        complexFibreIntegratedHeatSpectralSumBound 𝔛 P A H t := by
  let s : ℝ := min t (2 * τ)
  have hτ : 0 < τ := complexFibreFrozenResidualResolventTime_pos 𝔛 P A H
  have hs : 0 < s := lt_min ht (mul_pos (by norm_num) hτ)
  have hst : s ≤ t := min_le_left _ _
  have hsτ : s/2 ≤ τ := by
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    have h := min_le_right t (2 * τ)
    dsimp only [s]
    nlinarith
  obtain ⟨hss,hbound⟩ :=
    complexFibreIntegratedHeatReal_spectral_summable_of_halfTime_le
      𝔛 P A H hs hsτ
  have hmono (i : I) : Real.exp (-t * eigenvalue i) ≤ Real.exp (-s * eigenvalue i) := by
    apply Real.exp_le_exp.mpr
    have hEigNonneg := complexFibreIntegratedResolventBasisLaplacianEigenvalue_nonneg
      𝔛 P A H i
    nlinarith [mul_nonneg (sub_nonneg.mpr hst) hEigNonneg]
  have hts : Summable (fun i : I => Real.exp (-t * eigenvalue i)) :=
    Summable.of_nonneg_of_le (fun i => (Real.exp_pos _).le) hmono hss
  refine ⟨hts,?_⟩
  exact (hts.tsum_le_tsum hmono hss).trans hbound

theorem complexFibreIntegratedHeatReal_halfTime_square_summable
    {t : ℝ} (ht : 0 < t) :
    Summable (fun i : I => ‖Heat (t/2) (B i)‖^2) ∧
      HasSum (fun i : I => Real.exp (-t * eigenvalue i))
        (∑' i : I, ‖Heat (t/2) (B i)‖^2) := by
  have hs := (complexFibreIntegratedHeatReal_spectral_summable_and_bound
    𝔛 P A H ht).1
  constructor
  · simpa only [complexFibreIntegratedHeatReal_halfTime_basis_norm_sq
      𝔛 P A H ht.le] using hs
  · simpa only [complexFibreIntegratedHeatReal_halfTime_basis_norm_sq
      𝔛 P A H ht.le] using hs.hasSum

end ArithCoh.Archimedean.AtlasPort