import RequestProject.Jorgenson.ForwardHilbertDiagonalSelfAdjoint

open ArithCoh.Jorgenson.ForwardHilbertDiagonal

#check diagonalGraph_adjoint_real
#check diagonalOperator_selfAdjoint
#print axioms diagonalGraph_adjoint_real
#print axioms diagonalOperator_selfAdjoint

example {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (e : HilbertBasis ι ℂ E) : IsSelfAdjoint (diagonalOperator e (fun _ => 0)) :=
  diagonalOperator_selfAdjoint e (fun _ => 0)

example {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (e : HilbertBasis ι ℂ E) : IsSelfAdjoint (diagonalOperator e (fun _ => 1)) :=
  diagonalOperator_selfAdjoint e (fun _ => 1)
