module

public import RequestProject.Archimedean.HeatKernelSchurBasisSquareSum
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Basis-square summability is preserved by bounded Hilbert-space
composition. Right composition is proved by adjoint Parseval, after deriving
the adjoint square sum through a genuine nonnegative double series.
No orthogonality of a projection, trace identity or heat identity is assumed. -/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean

theorem summable_norm_sq_continuousLinearMap_apply
    {ι F G : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    (A : F →L[ℂ] G) (v : ι → F) (hv : Summable (fun i => ‖v i‖^2)) :
    Summable (fun i => ‖A (v i)‖^2) ∧
      (∑' i, ‖A (v i)‖^2) ≤ ‖A‖^2 * ∑' i, ‖v i‖^2 := by
  have hb (i : ι) : ‖A (v i)‖^2 ≤ ‖A‖^2 * ‖v i‖^2 := by
    calc
      _ ≤ (‖A‖ * ‖v i‖)^2 := pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm _) 2
      _ = _ := mul_pow _ _ _
  have hs := Summable.of_nonneg_of_le (fun i => sq_nonneg ‖A (v i)‖) hb (hv.mul_left (‖A‖^2))
  refine ⟨hs,?_⟩
  calc
    _ ≤ ∑' i, ‖A‖^2 * ‖v i‖^2 := hs.tsum_le_tsum hb (hv.mul_left (‖A‖^2))
    _ = _ := tsum_mul_left

theorem complexHilbertBasis_adjoint_square_sum
    {ι κ E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (e : HilbertBasis ι ℂ E) (f : HilbertBasis κ ℂ F) (T : E →L[ℂ] F)
    (hT : Summable (fun i => ‖T (e i)‖^2)) :
    Summable (fun j => ‖T.adjoint (f j)‖^2) ∧
      (∑' j, ‖T.adjoint (f j)‖^2) = ∑' i, ‖T (e i)‖^2 := by
  let c : ι → κ → ℝ := fun i j => ‖inner ℂ (T (e i)) (f j)‖^2
  have hr (i : ι) : HasSum (c i) (‖T (e i)‖^2) :=
    complexHilbertBasis_hasSum_inner_norm_sq f (T (e i))
  have hc (j : κ) : HasSum (fun i => c i j) (‖T.adjoint (f j)‖^2) := by
    convert complexHilbertBasis_hasSum_inner_norm_sq e (T.adjoint (f j)) using 1
    funext i
    dsimp only [c]
    rw [ContinuousLinearMap.adjoint_inner_left, norm_inner_symm]
  have hre (i : ι) : (∑' j, c i j) = ‖T (e i)‖^2 := (hr i).tsum_eq
  have hce (j : κ) : (∑' i, c i j) = ‖T.adjoint (f j)‖^2 := (hc j).tsum_eq
  have hp : Summable (Function.uncurry c) := by
    apply (summable_prod_of_nonneg (fun p => sq_nonneg ‖inner ℂ (T (e p.1)) (f p.2)‖)).2
    refine ⟨fun i => (hr i).summable,?_⟩
    change Summable (fun i => ∑' j, c i j)
    simpa only [hre] using hT
  have ha := hp.prod_symm.prod
  change Summable (fun j => ∑' i, c i j) at ha
  refine ⟨by simpa only [hce] using ha,?_⟩
  calc
    _ = ∑' j, ∑' i, c i j := tsum_congr fun j => (hce j).symm
    _ = ∑' i, ∑' j, c i j := hp.tsum_comm
    _ = _ := tsum_congr hre

theorem complexHilbertBasis_comp_right_square_sum
    {ι κ δ D E F : Type*}
    [NormedAddCommGroup D] [InnerProductSpace ℂ D] [CompleteSpace D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (d : HilbertBasis δ ℂ D) (e : HilbertBasis ι ℂ E) (f : HilbertBasis κ ℂ F)
    (T : E →L[ℂ] F) (B : D →L[ℂ] E)
    (hT : Summable (fun i => ‖T (e i)‖^2)) :
    Summable (fun i => ‖(T.comp B) (d i)‖^2) ∧
      (∑' i, ‖(T.comp B) (d i)‖^2) ≤ ‖B‖^2 * ∑' i, ‖T (e i)‖^2 := by
  obtain ⟨hTa,hTeq⟩ := complexHilbertBasis_adjoint_square_sum e f T hT
  obtain ⟨hL,hLbound⟩ := summable_norm_sq_continuousLinearMap_apply
    B.adjoint (fun j => T.adjoint (f j)) hTa
  have hL' : Summable (fun j => ‖(B.adjoint.comp T.adjoint) (f j)‖^2) := hL
  obtain ⟨hR,hReq⟩ := complexHilbertBasis_adjoint_square_sum f d (B.adjoint.comp T.adjoint) hL'
  have heq : (B.adjoint.comp T.adjoint).adjoint = T.comp B := by
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
      ContinuousLinearMap.adjoint_adjoint]
  have hnorm : ‖B.adjoint‖ = ‖B‖ := ContinuousLinearMap.adjoint.norm_map B
  rw [heq] at hR hReq
  refine ⟨hR,?_⟩
  calc
    _ = ∑' j, ‖(B.adjoint.comp T.adjoint) (f j)‖^2 := hReq
    _ ≤ ‖B.adjoint‖^2 * ∑' j, ‖T.adjoint (f j)‖^2 := hLbound
    _ = _ := by rw [hnorm,hTeq]

theorem complexHilbertBasis_comp_bounded_square_sum
    {ι κ δ D E F G : Type*}
    [NormedAddCommGroup D] [InnerProductSpace ℂ D] [CompleteSpace D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    (d : HilbertBasis δ ℂ D) (e : HilbertBasis ι ℂ E) (f : HilbertBasis κ ℂ F)
    (A : F →L[ℂ] G) (T : E →L[ℂ] F) (B : D →L[ℂ] E)
    (hT : Summable (fun i => ‖T (e i)‖^2)) :
    Summable (fun i => ‖(A.comp (T.comp B)) (d i)‖^2) ∧
      (∑' i, ‖(A.comp (T.comp B)) (d i)‖^2) ≤
        (‖A‖^2 * ‖B‖^2) * ∑' i, ‖T (e i)‖^2 := by
  obtain ⟨hr,hrbound⟩ := complexHilbertBasis_comp_right_square_sum d e f T B hT
  obtain ⟨hl,hlbound⟩ := summable_norm_sq_continuousLinearMap_apply A (fun i => (T.comp B) (d i)) hr
  refine ⟨hl,?_⟩
  simpa only [ContinuousLinearMap.comp_apply,mul_assoc] using
    hlbound.trans (mul_le_mul_of_nonneg_left hrbound (sq_nonneg ‖A‖))

end ArithCoh.Archimedean
