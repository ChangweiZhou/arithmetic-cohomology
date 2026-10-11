import RequestProject.Faltings.Calculus.ForwardOriginalFibreProjectionStalk

 /-!
 # Faltings §2 original geometric affine-to-stalk source audit

 Each #check tests the actual exported declaration, and each
 #print axioms must be inspected after a successful pinned
 Lean 4.28.0 build with Mathlib 8f9d9cff6bd728b17a24e163c9402775d9e6a365.
 This is an UNEXECUTED audit driver, not a compiler receipt.
 Do not import Faltings umbrella or trigger GitHub Actions.
 -/

#check ArithCoh.Faltings.Calculus.originalHorizontal_affineFibreComparison
#check ArithCoh.Faltings.Calculus.originalHorizontal_affineFibreComparison_fst
#check ArithCoh.Faltings.Calculus.originalHorizontal_affineFibreComparison_eq_hom
#check ArithCoh.Faltings.Calculus.originalHorizontal_fibreTensorSpecIso_projection
#check ArithCoh.Faltings.Calculus.originalHorizontal_fibreTensorSpecIso_projection_stalkMap

#print axioms ArithCoh.Faltings.Calculus.originalHorizontal_affineFibreComparison
#print axioms ArithCoh.Faltings.Calculus.originalHorizontal_affineFibreComparison_fst
#print axioms ArithCoh.Faltings.Calculus.originalHorizontal_affineFibreComparison_eq_hom
#print axioms ArithCoh.Faltings.Calculus.originalHorizontal_fibreTensorSpecIso_projection
#print axioms ArithCoh.Faltings.Calculus.originalHorizontal_fibreTensorSpecIso_projection_stalkMap
