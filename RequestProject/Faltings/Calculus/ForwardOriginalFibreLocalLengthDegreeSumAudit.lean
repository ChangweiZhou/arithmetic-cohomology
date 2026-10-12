import RequestProject.Faltings.Calculus.ForwardOriginalFibreLocalLengthDegreeSum

/-!
NARROW audit for local length × residue extension degree at original
finite Cartier fibres. Source-only until checked with pinned
Lean 4.28.0 and mathlib 8f9d9cff6bd728b17a24e163c9402775d9e6a365.

Each invocation is capped at 280 seconds:
  timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardFiniteLocalLengthResidueDegree.lean
  timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardFiniteFibreLocalLengthWeights.lean
  timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardOriginalFibreLocalLengthDegreeSum.lean
  timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardOriginalFibreLocalLengthDegreeSumAudit.lean

No GitHub Actions, umbrella imports, or root builds are requested.
The presence of this audit file does NOT certify these declarations.
-/

#check ArithCoh.Faltings.Calculus.localCovBy_length_restrictScalars
#check ArithCoh.Faltings.Calculus.finiteLocal_length_restrictScalars
#check ArithCoh.Faltings.Calculus.finiteFieldLocalAlgebra_finrank_eq_length_mul_residueFinrank
#check ArithCoh.Faltings.Calculus.finiteFieldAlgebra_localFinrank_eq_length_mul_residueFinrank
#check ArithCoh.Faltings.Calculus.originalHorizontal_fibreTensor_localDegree_eq_lengthResidueDegree
#check ArithCoh.Faltings.Calculus.finiteFieldAlgebra_finrank_eq_sum_localLengthWeighted
#check ArithCoh.Faltings.Calculus.originalHorizontal_fibreTensor_finrank_eq_sum_localLengthWeighted

#print axioms ArithCoh.Faltings.Calculus.localCovBy_length_restrictScalars
#print axioms ArithCoh.Faltings.Calculus.finiteLocal_length_restrictScalars
#print axioms ArithCoh.Faltings.Calculus.finiteFieldLocalAlgebra_finrank_eq_length_mul_residueFinrank
#print axioms ArithCoh.Faltings.Calculus.finiteFieldAlgebra_localFinrank_eq_length_mul_residueFinrank
#print axioms ArithCoh.Faltings.Calculus.originalHorizontal_fibreTensor_localDegree_eq_lengthResidueDegree
#print axioms ArithCoh.Faltings.Calculus.finiteFieldAlgebra_finrank_eq_sum_localLengthWeighted
#print axioms ArithCoh.Faltings.Calculus.originalHorizontal_fibreTensor_finrank_eq_sum_localLengthWeighted
