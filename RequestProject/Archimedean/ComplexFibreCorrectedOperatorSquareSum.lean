module

public import RequestProject.Archimedean.ComplexFibreFrozenCorrectedCarrier
public import RequestProject.Archimedean.ComplexFibreCorrectedBoundedTransportSquareSum
public import RequestProject.Archimedean.HilbertBasisProductDiagonalSummability

/-! Actual square summability of the original corrected operator follows
from its genuine counted-plane factorization. Its adjoint products have
absolutely convergent basis diagonals. No global heat equality, semigroup
identity for the corrected family, or spatial trace formula is assumed. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance correctedOperatorSquarePointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

local instance correctedOperatorSquareIndexMeasurable : MeasurableSpace P.frames := ⊤
local notation "E" => ComplexFibreLineL2 C σ hSmooth L P A H
local notation "τ" => complexFibreFrozenResidualResolventTime C σ hSmooth L P A H
local notation "Op" => complexFibreFrozenCorrectedOperator C σ hSmooth L P A H

def complexFibreFrozenCorrectedOperatorSquareBound (t : ℝ) : ℝ :=
  (‖(complexFibreFiniteChartSynthesis C σ hSmooth L P A H).comp
      (finiteChartPlaneL2ToArray P.frames)‖^2 *
    ‖(finiteChartPlaneL2FromArray P.frames).comp
      (complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H)‖^2) *
    complexFibreFrozenCorrectedCountedSquareBound C σ hSmooth L P A H t

theorem complexFibreFrozenCorrectedOperator_basis_square_sum
    (t : ℝ) (ht : 0 < t) (htτ : t ≤ τ)
    {ι : Type*} (e : HilbertBasis ι ℂ E) :
    Summable (fun i => ‖Op t (e i)‖^2) ∧
      (∑' i, ‖Op t (e i)‖^2) ≤
        complexFibreFrozenCorrectedOperatorSquareBound C σ hSmooth L P A H t := by
  simpa only [complexFibreFrozenCorrectedOperator_eq_counted_comp C σ hSmooth L P A H t ht htτ,
    ContinuousLinearMap.comp_apply, complexFibreFrozenCorrectedOperatorSquareBound] using
    complexFibreFrozenCorrected_bounded_transport_square_sum C σ hSmooth L P A H t ht htτ e

theorem complexFibreFrozenCorrectedOperator_adjoint_product_diagonal
    (s t : ℝ) (hs : 0 < s) (hsτ : s ≤ τ) (ht : 0 < t) (htτ : t ≤ τ)
    {ι : Type*} (e : HilbertBasis ι ℂ E) :
    Summable (fun i => ‖inner ℂ (e i) (((Op s).adjoint.comp (Op t)) (e i))‖) ∧
      HasSum (fun i => inner ℂ (e i) (((Op s).adjoint.comp (Op t)) (e i)))
        (∑' i, inner ℂ (Op s (e i)) (Op t (e i))) ∧
      (∑' i, ‖inner ℂ (e i) (((Op s).adjoint.comp (Op t)) (e i))‖) ≤
        (complexFibreFrozenCorrectedOperatorSquareBound C σ hSmooth L P A H s +
          complexFibreFrozenCorrectedOperatorSquareBound C σ hSmooth L P A H t)/2 := by
  obtain ⟨hS,hSb⟩ := complexFibreFrozenCorrectedOperator_basis_square_sum C σ hSmooth L P A H s hs hsτ e
  obtain ⟨hT,hTb⟩ := complexFibreFrozenCorrectedOperator_basis_square_sum C σ hSmooth L P A H t ht htτ e
  obtain ⟨habs,hsum,hbound⟩ := complexHilbertBasis_adjoint_product_diagonal_summable e (Op s) (Op t) hS hT
  refine ⟨habs,hsum,hbound.trans ?_⟩
  exact div_le_div_of_nonneg_right (add_le_add hSb hTb) (by norm_num)

theorem complexFibreFrozenCorrectedOperator_adjoint_self_diagonal
    (t : ℝ) (ht : 0 < t) (htτ : t ≤ τ)
    {ι : Type*} (e : HilbertBasis ι ℂ E) :
    HasSum (fun i => inner ℂ (e i) (((Op t).adjoint.comp (Op t)) (e i)))
      (((∑' i, ‖Op t (e i)‖^2) : ℝ) : ℂ) :=
  complexHilbertBasis_adjoint_self_diagonal_hasSum e (Op t)
    (complexFibreFrozenCorrectedOperator_basis_square_sum C σ hSmooth L P A H t ht htτ e).1

end ArithCoh.Archimedean
