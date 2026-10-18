module

public import RequestProject.DRR.SteinitzDual
public import RequestProject.DRR.ReversedDualCore

/-!
# Ordinary reversed dual and its determinant class

For `P` in cohomological degrees `0,1`, this reversed two-term complex is
`RHom(P,R)[-1]` under `(C[1])^i = C^(i+1)`. Its differential is the negative transpose,
the same elementwise convention as the accepted `Arith.ReversedDual.revD`.
There is no codifferent coefficient here.
-/

