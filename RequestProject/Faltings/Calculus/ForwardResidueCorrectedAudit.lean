import RequestProject.Faltings.Calculus.ForwardResidueBaseComparison

/-!
# Focused Faltings §2 corrected-residue-weight audit

This must be executed under pinned Lean4.28 / Mathlib to accept it.
The finite arithmetic intersection here weights by log #κ(x), not
merely log #κ(v). Correctness for nontrivial residue extensions
is part of the theorem statements, not a comment-only convention.
-/

#check ArithCoh.Faltings.Calculus.surfacePointResidueCard
#check ArithCoh.Faltings.Calculus.schemeFiniteResidueIntersection
#check ArithCoh.Faltings.Calculus.schemeFiniteResidueIntersection_mul_left
#check ArithCoh.Faltings.Calculus.schemeResidueFinitePrimeKernel_symm
#check ArithCoh.Faltings.Calculus.schemeResidueTotalKernel_symm
#check ArithCoh.Faltings.Calculus.projectiveCurveResidueArakelovPairing_symm
#check ArithCoh.Faltings.Calculus.surfacePointResidueLog_base_norm
#check ArithCoh.Faltings.Calculus.schemeFiniteResidueIntersection_eq_base_norm
#check ArithCoh.Faltings.Calculus.schemeResidueFinitePrimeKernel_frame_change
#check ArithCoh.Faltings.Calculus.schemeResidueArakelovPairing_frame_change
#check ArithCoh.Faltings.Calculus.originalSurfaceResidueIntersection_eq_base_degree
#check ArithCoh.Faltings.Calculus.originalSurfaceFiniteIntersection_eq_residue_of_degreeOne
#check ArithCoh.Faltings.Calculus.originalSurfacePrimeKernel_eq_residue_of_degreeOne

#print axioms ArithCoh.Faltings.Calculus.schemeFiniteResidueIntersection_mul_left
#print axioms ArithCoh.Faltings.Calculus.projectiveCurveResidueArakelovPairing_symm
#print axioms ArithCoh.Faltings.Calculus.surfacePointResidueLog_base_norm
#print axioms ArithCoh.Faltings.Calculus.schemeFiniteResidueIntersection_eq_base_norm
#print axioms ArithCoh.Faltings.Calculus.schemeResidueArakelovPairing_frame_change
#print axioms ArithCoh.Faltings.Calculus.originalSurfacePrimeKernel_eq_residue_of_degreeOne
