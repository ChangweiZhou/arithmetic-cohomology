module

public import RequestProject.Archimedean.HilbertBasisSquareSumComposition
public import RequestProject.Archimedean.HilbertBasisProductDiagonalSummability

/-! Cyclicity of the genuine basis diagonals of two square-summable maps
between Hilbert spaces. The absolute double coefficient sum is derived
from Parseval, so no trace identity or orthogonal transport is assumed. -/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean

variable {ι κ E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem complexHilbertBasis_matrix_norm_sq_summable
    (e : HilbertBasis ι ℂ E) (f : HilbertBasis κ ℂ F) (A : E →L[ℂ] F)
    (hA : Summable (fun i => ‖A (e i)‖^2)) :
    Summable (fun p : ι × κ => ‖inner ℂ (f p.2) (A (e p.1))‖^2) := by
  have hr (i : ι) : HasSum (fun j => ‖inner ℂ (f j) (A (e i))‖^2) (‖A (e i)‖^2) := by
    convert complexHilbertBasis_hasSum_inner_norm_sq f (A (e i)) using 1
    funext j
    rw [norm_inner_symm]
  apply (summable_prod_of_nonneg
    (fun p : ι × κ => sq_nonneg ‖inner ℂ (f p.2) (A (e p.1))‖)).2
  refine ⟨fun i => (hr i).summable,?_⟩
  have heq (i : ι) : (∑' j, ‖inner ℂ (f j) (A (e i))‖^2) = ‖A (e i)‖^2 :=
    (hr i).tsum_eq
  simpa only [heq] using hA

theorem complexHilbertBasis_product_matrix_norm_summable
    (e : HilbertBasis ι ℂ E) (f : HilbertBasis κ ℂ F)
    (A : E →L[ℂ] F) (B : F →L[ℂ] E)
    (hA : Summable (fun i => ‖A (e i)‖^2))
    (hB : Summable (fun j => ‖B (f j)‖^2)) :
    Summable (fun p : ι × κ =>
      ‖inner ℂ (e p.1) (B (f p.2)) * inner ℂ (f p.2) (A (e p.1))‖) := by
  have ha := complexHilbertBasis_matrix_norm_sq_summable e f A hA
  have hb := (complexHilbertBasis_matrix_norm_sq_summable f e B hB).prod_symm
  change Summable (fun p : ι × κ => ‖inner ℂ (e p.1) (B (f p.2))‖^2) at hb
  apply Summable.of_nonneg_of_le (fun p => norm_nonneg _)
    (fun p => ?_) ((hb.add ha).div_const 2)
  simp only [norm_mul,Pi.add_apply]
  nlinarith [sq_nonneg
    (‖inner ℂ (e p.1) (B (f p.2))‖ - ‖inner ℂ (f p.2) (A (e p.1))‖)]

/-- Absolute convergence and the cyclic equality of the two actual
product diagonals. Neither Hilbert basis needs a countable index type. -/
theorem complexHilbertBasis_cyclic_product_diagonal
    (e : HilbertBasis ι ℂ E) (f : HilbertBasis κ ℂ F)
    (A : E →L[ℂ] F) (B : F →L[ℂ] E)
    (hA : Summable (fun i => ‖A (e i)‖^2))
    (hB : Summable (fun j => ‖B (f j)‖^2)) :
    Summable (fun i => ‖inner ℂ (e i) ((B.comp A) (e i))‖) ∧
      Summable (fun j => ‖inner ℂ (f j) ((A.comp B) (f j))‖) ∧
      (∑' i, inner ℂ (e i) ((B.comp A) (e i))) =
        ∑' j, inner ℂ (f j) ((A.comp B) (f j)) := by
  have hBadj := (complexHilbertBasis_adjoint_square_sum f e B hB).1
  have hAadj := (complexHilbertBasis_adjoint_square_sum e f A hA).1
  have hBA := (complexHilbertBasis_adjoint_product_diagonal_summable
    e B.adjoint A hBadj hA).1
  have hAB := (complexHilbertBasis_adjoint_product_diagonal_summable
    f A.adjoint B hAadj hB).1
  simp only [ContinuousLinearMap.adjoint_adjoint] at hBA hAB
  refine ⟨hBA,hAB,?_⟩
  let c : ι → κ → ℂ := fun i j => inner ℂ (e i) (B (f j)) * inner ℂ (f j) (A (e i))
  have hp : Summable (Function.uncurry c) :=
    (complexHilbertBasis_product_matrix_norm_summable e f A B hA hB).of_norm
  have hr (i : ι) : HasSum (c i) (inner ℂ (e i) ((B.comp A) (e i))) := by
    simpa only [c,ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.comp_apply]
      using f.hasSum_inner_mul_inner (B.adjoint (e i)) (A (e i))
  have hc (j : κ) : HasSum (fun i => c i j) (inner ℂ (f j) ((A.comp B) (f j))) := by
    simpa only [c,ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.comp_apply,mul_comm]
      using e.hasSum_inner_mul_inner (A.adjoint (f j)) (B (f j))
  calc
    _ = ∑' i, ∑' j, c i j := tsum_congr fun i => (hr i).tsum_eq.symm
    _ = ∑' j, ∑' i, c i j := hp.tsum_comm.symm
    _ = _ := tsum_congr fun j => (hc j).tsum_eq

end ArithCoh.Archimedean
