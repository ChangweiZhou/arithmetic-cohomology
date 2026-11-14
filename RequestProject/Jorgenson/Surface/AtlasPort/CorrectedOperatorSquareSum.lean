module

public import RequestProject.Jorgenson.Surface.AtlasPort.FrozenCorrectedCarrier
public import RequestProject.Jorgenson.Surface.AtlasPort.CorrectedBoundedTransportSquareSum
public import RequestProject.Archimedean.HilbertBasisProductDiagonalSummability

/-! Actual square summability of the original corrected operator follows
from its genuine counted-plane factorization. Its adjoint products have
absolutely convergent basis diagonals. No global heat equality, semigroup
identity for the corrected family, or spatial trace formula is assumed. -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set MeasureTheory

open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean.AtlasPort

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


variable (P : ComplexFibreFiniteFramePartition 𝔛)
  (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)

local instance correctedOperatorSquareIndexMeasurable : MeasurableSpace P.frames := ⊤
local notation "E" => ComplexFibreLineL2 𝔛 P A H
local notation "τ" => complexFibreFrozenResidualResolventTime 𝔛 P A H
local notation "Op" => complexFibreFrozenCorrectedOperator 𝔛 P A H

def complexFibreFrozenCorrectedOperatorSquareBound (t : ℝ) : ℝ :=
  (‖(complexFibreFiniteChartSynthesis 𝔛 P A H).comp
      (finiteChartPlaneL2ToArray P.frames)‖^2 *
    ‖(finiteChartPlaneL2FromArray P.frames).comp
      (complexFibreLineL2FiniteCoordinates 𝔛 P A H)‖^2) *
    complexFibreFrozenCorrectedCountedSquareBound 𝔛 P A H t

theorem complexFibreFrozenCorrectedOperator_basis_square_sum
    (t : ℝ) (ht : 0 < t) (htτ : t ≤ τ)
    {ι : Type*} (e : HilbertBasis ι ℂ E) :
    Summable (fun i => ‖Op t (e i)‖^2) ∧
      (∑' i, ‖Op t (e i)‖^2) ≤
        complexFibreFrozenCorrectedOperatorSquareBound 𝔛 P A H t := by
  simpa only [complexFibreFrozenCorrectedOperator_eq_counted_comp 𝔛 P A H t ht htτ,
    ContinuousLinearMap.comp_apply, complexFibreFrozenCorrectedOperatorSquareBound] using
    complexFibreFrozenCorrected_bounded_transport_square_sum 𝔛 P A H t ht htτ e

theorem complexFibreFrozenCorrectedOperator_adjoint_product_diagonal
    (s t : ℝ) (hs : 0 < s) (hsτ : s ≤ τ) (ht : 0 < t) (htτ : t ≤ τ)
    {ι : Type*} (e : HilbertBasis ι ℂ E) :
    Summable (fun i => ‖inner ℂ (e i) (((Op s).adjoint.comp (Op t)) (e i))‖) ∧
      HasSum (fun i => inner ℂ (e i) (((Op s).adjoint.comp (Op t)) (e i)))
        (∑' i, inner ℂ (Op s (e i)) (Op t (e i))) ∧
      (∑' i, ‖inner ℂ (e i) (((Op s).adjoint.comp (Op t)) (e i))‖) ≤
        (complexFibreFrozenCorrectedOperatorSquareBound 𝔛 P A H s +
          complexFibreFrozenCorrectedOperatorSquareBound 𝔛 P A H t)/2 := by
  obtain ⟨hS,hSb⟩ := complexFibreFrozenCorrectedOperator_basis_square_sum 𝔛 P A H s hs hsτ e
  obtain ⟨hT,hTb⟩ := complexFibreFrozenCorrectedOperator_basis_square_sum 𝔛 P A H t ht htτ e
  obtain ⟨habs,hsum,hbound⟩ := complexHilbertBasis_adjoint_product_diagonal_summable e (Op s) (Op t) hS hT
  refine ⟨habs,hsum,hbound.trans ?_⟩
  exact div_le_div_of_nonneg_right (add_le_add hSb hTb) (by norm_num)

theorem complexFibreFrozenCorrectedOperator_adjoint_self_diagonal
    (t : ℝ) (ht : 0 < t) (htτ : t ≤ τ)
    {ι : Type*} (e : HilbertBasis ι ℂ E) :
    HasSum (fun i => inner ℂ (e i) (((Op t).adjoint.comp (Op t)) (e i)))
      (((∑' i, ‖Op t (e i)‖^2) : ℝ) : ℂ) :=
  complexHilbertBasis_adjoint_self_diagonal_hasSum e (Op t)
    (complexFibreFrozenCorrectedOperator_basis_square_sum 𝔛 P A H t ht htτ e).1

end ArithCoh.Archimedean.AtlasPort