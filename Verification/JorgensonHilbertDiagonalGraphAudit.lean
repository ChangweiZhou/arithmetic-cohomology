import RequestProject.Jorgenson.ForwardHilbertDiagonalGraph

open ArithCoh.Jorgenson.ForwardHilbertDiagonal

#check diagonalGraph_isClosed
#check diagonalGraph_zero_fst
#check diagonalGraph_basis_pair
#check diagonalOperator_graph
#check diagonalOperator_isClosed
#check diagonalOperator_dense_domain
#check diagonalGraph_finite_span_closure
#print axioms diagonalGraph_isClosed
#print axioms diagonalGraph_zero_fst
#print axioms diagonalGraph_basis_pair
#print axioms diagonalOperator_graph
#print axioms diagonalOperator_isClosed
#print axioms diagonalOperator_dense_domain
#print axioms diagonalGraph_finite_span_closure

example {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (e : HilbertBasis ι ℂ E) (x : E) :
    (x, 0) ∈ diagonalGraph e (fun _ => 0) := by
  intro i
  simp

example {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (e : HilbertBasis ι ℂ E) (μ : ι → ℂ) :
    (0, 0) ∈ diagonalGraph e μ := (diagonalGraph e μ).zero_mem
