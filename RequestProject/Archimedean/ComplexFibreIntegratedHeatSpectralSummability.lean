module

public import RequestProject.Archimedean.ComplexFibreFrozenCorrectedSpectralIdentification
public import RequestProject.Archimedean.ComplexFibreCorrectedOperatorSquareSum
public import RequestProject.Archimedean.ComplexFibreSpectralHeatHalfTimeSquareSum

/-! Positive-time spectral heat summability from the actual corrected
operator, its bounded transport square bound, and genuine spectral heat
identification. The new identification and square-sum import chain must
be validated before this consumer is checked. No heat identification or
trace estimate is supplied as a hypothesis. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped Topology InnerProductSpace

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance spectralSummabilityPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

local notation "I" => ComplexFibreIntegratedResolventBasisIndex C σ hSmooth L P A H
local notation "B" => complexFibreIntegratedResolventHilbertBasis C σ hSmooth L P A H
local notation "eigenvalue" => complexFibreIntegratedResolventBasisLaplacianEigenvalue C σ hSmooth L P A H
local notation "Heat" => complexFibreIntegratedHeatReal C σ hSmooth L P A H
local notation "Op" => complexFibreFrozenCorrectedOperator C σ hSmooth L P A H
local notation "τ" => complexFibreFrozenResidualResolventTime C σ hSmooth L P A H
local notation "squareBound" => complexFibreFrozenCorrectedOperatorSquareBound C σ hSmooth L P A H

theorem complexFibreIntegratedHeatReal_spectral_summable_of_halfTime_le
    {t : ℝ} (ht : 0 < t) (hhalf : t/2 ≤ τ) :
    Summable (fun i : I => Real.exp (-t * eigenvalue i)) ∧
      (∑' i : I, Real.exp (-t * eigenvalue i)) ≤ squareBound (t/2) := by
  have hhalfPos : 0 < t/2 := div_pos ht (by norm_num)
  have heq (i : I) : Op (t/2) (B i) = Heat (t/2) (B i) :=
    complexFibreFrozenCorrectedOperator_eq_integratedHeat C σ hSmooth L P A H
      hhalfPos hhalf (B i)
  have h := complexFibreFrozenCorrectedOperator_basis_square_sum C σ hSmooth L P A H
    (t/2) hhalfPos hhalf B
  simpa only [heq,complexFibreIntegratedHeatReal_halfTime_basis_norm_sq
    C σ hSmooth L P A H ht.le] using h

/-- A concrete positive-time bound, including both original bounded
transport factors through the corrected operator square bound. -/
def complexFibreIntegratedHeatSpectralSumBound (t : ℝ) : ℝ :=
  squareBound (min t (2 * τ) / 2)

theorem complexFibreIntegratedHeatReal_spectral_summable_and_bound
    {t : ℝ} (ht : 0 < t) :
    Summable (fun i : I => Real.exp (-t * eigenvalue i)) ∧
      (∑' i : I, Real.exp (-t * eigenvalue i)) ≤
        complexFibreIntegratedHeatSpectralSumBound C σ hSmooth L P A H t := by
  let s : ℝ := min t (2 * τ)
  have hτ : 0 < τ := complexFibreFrozenResidualResolventTime_pos C σ hSmooth L P A H
  have hs : 0 < s := lt_min ht (mul_pos (by norm_num) hτ)
  have hst : s ≤ t := min_le_left _ _
  have hsτ : s/2 ≤ τ := by
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    have h := min_le_right t (2 * τ)
    dsimp only [s]
    nlinarith
  obtain ⟨hss,hbound⟩ :=
    complexFibreIntegratedHeatReal_spectral_summable_of_halfTime_le
      C σ hSmooth L P A H hs hsτ
  have hmono (i : I) : Real.exp (-t * eigenvalue i) ≤ Real.exp (-s * eigenvalue i) := by
    apply Real.exp_le_exp.mpr
    have hEigNonneg := complexFibreIntegratedResolventBasisLaplacianEigenvalue_nonneg
      C σ hSmooth L P A H i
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
    C σ hSmooth L P A H ht).1
  constructor
  · simpa only [complexFibreIntegratedHeatReal_halfTime_basis_norm_sq
      C σ hSmooth L P A H ht.le] using hs
  · simpa only [complexFibreIntegratedHeatReal_halfTime_basis_norm_sq
      C σ hSmooth L P A H ht.le] using hs.hasSum

end ArithCoh.Archimedean
