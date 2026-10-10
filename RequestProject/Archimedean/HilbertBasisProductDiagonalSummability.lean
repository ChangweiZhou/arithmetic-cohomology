module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Absolute convergence of a product operator's basis diagonal is
derived from actual basis-square sums. The result is a scalar series
identity, without a trace interface or any heat/kernel identification. -/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean

theorem summable_norm_inner_of_square_summable
    {ι F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (f g : ι → F)
    (hf : Summable (fun i => ‖f i‖^2)) (hg : Summable (fun i => ‖g i‖^2)) :
    Summable (fun i => ‖inner ℂ (f i) (g i)‖) ∧
      (∑' i, ‖inner ℂ (f i) (g i)‖) ≤
        ((∑' i, ‖f i‖^2) + (∑' i, ‖g i‖^2))/2 := by
  have hb (i : ι) : ‖inner ℂ (f i) (g i)‖ ≤ (‖f i‖^2 + ‖g i‖^2)/2 := by
    apply (norm_inner_le_norm (f i) (g i)).trans
    nlinarith [sq_nonneg (‖f i‖ - ‖g i‖)]
  have hmajor : HasSum (fun i => (‖f i‖^2 + ‖g i‖^2)/2)
      (((∑' i, ‖f i‖^2) + (∑' i, ‖g i‖^2))/2) :=
    (hf.hasSum.add hg.hasSum).div_const 2
  have hs := Summable.of_nonneg_of_le (fun i => norm_nonneg (inner ℂ (f i) (g i)))
    hb hmajor.summable
  refine ⟨hs,?_⟩
  have h := hs.tsum_le_tsum hb hmajor.summable
  rwa [hmajor.tsum_eq] at h

theorem complexHilbertBasis_adjoint_product_diagonal_summable
    {ι E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (e : HilbertBasis ι ℂ E) (S T : E →L[ℂ] F)
    (hS : Summable (fun i => ‖S (e i)‖^2)) (hT : Summable (fun i => ‖T (e i)‖^2)) :
    Summable (fun i => ‖inner ℂ (e i) ((S.adjoint.comp T) (e i))‖) ∧
      HasSum (fun i => inner ℂ (e i) ((S.adjoint.comp T) (e i)))
        (∑' i, inner ℂ (S (e i)) (T (e i))) ∧
      (∑' i, ‖inner ℂ (e i) ((S.adjoint.comp T) (e i))‖) ≤
        ((∑' i, ‖S (e i)‖^2) + (∑' i, ‖T (e i)‖^2))/2 := by
  have heq (i : ι) : inner ℂ (e i) ((S.adjoint.comp T) (e i)) =
      inner ℂ (S (e i)) (T (e i)) := S.adjoint_inner_right (e i) (T (e i))
  obtain ⟨hs,hbound⟩ := summable_norm_inner_of_square_summable
    (fun i => S (e i)) (fun i => T (e i)) hS hT
  refine ⟨?_,?_,?_⟩
  · simpa only [heq] using hs
  · simpa only [heq] using hs.of_norm.hasSum
  · simpa only [heq] using hbound

theorem complexHilbertBasis_adjoint_self_diagonal_hasSum
    {ι E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (e : HilbertBasis ι ℂ E) (S : E →L[ℂ] F)
    (hS : Summable (fun i => ‖S (e i)‖^2)) :
    HasSum (fun i => inner ℂ (e i) ((S.adjoint.comp S) (e i)))
      (((∑' i, ‖S (e i)‖^2) : ℝ) : ℂ) := by
  have heq (i : ι) : inner ℂ (e i) ((S.adjoint.comp S) (e i)) =
      ((‖S (e i)‖^2 : ℝ) : ℂ) := by
    calc
      _ = inner ℂ (S (e i)) (S (e i)) := S.adjoint_inner_right (e i) (S (e i))
      _ = (‖S (e i)‖ : ℂ)^2 := inner_self_eq_norm_sq_to_K (S (e i))
      _ = _ := (Complex.ofReal_pow ‖S (e i)‖ 2).symm
  have h : HasSum (fun i => ((‖S (e i)‖^2 : ℝ) : ℂ))
      (((∑' i, ‖S (e i)‖^2) : ℝ) : ℂ) :=
    Complex.ofRealCLM.hasSum hS.hasSum
  simpa only [heq, Complex.ofReal_pow] using h

end ArithCoh.Archimedean
