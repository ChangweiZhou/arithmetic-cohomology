import RequestProject.Faltings.Calculus.ForwardOriginalFibreLocalDegreeSum

/-!
Narrow audit for exact original nonreduced special-fibre local degree sum.
SOURCE ONLY: Lean/Lake are unavailable in this session. These #check /
#print axioms declarations are pending verifications, not pass receipts.

timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardOriginalFibreLocalDegreeSum.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardOriginalFibreLocalDegreeSumAudit.lean
-/

#check ArithCoh.Faltings.Calculus.finiteAlgebra_localFinrank
#check ArithCoh.Faltings.Calculus.finiteFieldAlgebra_localCard_eq_pow_finrank
#check ArithCoh.Faltings.Calculus.finiteFieldAlgebra_finrank_eq_sum_local
#check ArithCoh.Faltings.Calculus.originalHorizontal_fibreTensor_finrank_eq_sum_local

#print axioms ArithCoh.Faltings.Calculus.finiteAlgebra_localFinrank
#print axioms ArithCoh.Faltings.Calculus.finiteFieldAlgebra_localCard_eq_pow_finrank
#print axioms ArithCoh.Faltings.Calculus.finiteFieldAlgebra_finrank_eq_sum_local
#print axioms ArithCoh.Faltings.Calculus.originalHorizontal_fibreTensor_finrank_eq_sum_local
