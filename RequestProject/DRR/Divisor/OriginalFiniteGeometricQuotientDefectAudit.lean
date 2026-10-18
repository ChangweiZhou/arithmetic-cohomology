import RequestProject.DRR.Divisor.OriginalFiniteGeometricDeterminantDefect

/-!
# DRR Round 27 — UNEXECUTED geometric-vs-split total quotient audit

The source chain is:
  1. Original R24 staged/direct finite S6 kernel homotopy;
  2. its integral two-term strictification retaining ALL differentials;
  3. STRICT original finite double-Cartier kernel inclusion square;
  4. forced factorization of actual geometric total quotient
     q_strict = theta ∘ q_split in the entire finite degree zero;
  5. actual chain homotopy between R25 q_geometric and q_strict;
  6. generic integral H0/H1 quasiisomorphism rigidity:
     if degree-one comparison is bijective, degree zero is bijective;
  7. theta's TRUE integral automorphism proof, not generic-fibre only;
  8. transport of the original full finite-projective E/F
     supported/total 3x3 ExactTwoTerm filtration through theta;
  9. preservation of genuine original nonacyclic degree-one block;
 10. the already proved graded/Koszul canonicalInsertionMap_filtration
     on the forced geometrically corrected 3x3;
 11. integral original supported determinant automorphism from
     the ACTUAL two rowDeterminantMap producers;
 12. its EXACT nonzero field-coordinate multiplier
     s_geo / s_split, without assuming this ratio is one.

STILL OPEN:
- prove the E/F vs F/E relation of the TWO forced geometric
  quotient correction automorphisms and the original
  total-cokernel order swap;
- determine their relative determinant scalar under the
  quotient-factor graded/Koszul permutation;
- deduce equality of TWO published original nonacyclic
  arithmeticTwoStageInsertion maps after genuine source swap;
- global integral CUBE/VAR, universal moving/vertical support,
  Quillen/Bott-Chern/constants/Noether and geometric base change.

NO Lean build, kernel axiom printing, tests or CI executed.
All new source theorems remain UNVERIFIED candidates.
-/

#print axioms ArithCoh.DRR.InsertionMaps.TwoTermHom.strictifyByHomotopy
#print axioms ArithCoh.DRR.InsertionMaps.TwoTermHom.strictifyByHomotopy_homotopy
#print axioms ArithCoh.DRR.InsertionMaps.TwoTermHom.strictifyByHomotopy_kernel
#print axioms ArithCoh.DRR.Divisor.originalTwoStageToTotalStrictFiniteComparison
#print axioms ArithCoh.DRR.Divisor.originalTwoStageToTotalStrictFiniteComparison_homotopy
#print axioms ArithCoh.DRR.Divisor.originalTwoStageToTotalStrictFiniteComparison_isQuasiIso
#print axioms ArithCoh.DRR.Divisor.originalTwoStageToTotalStrictFiniteComparison_kernelSquare
#print axioms ArithCoh.DRR.Divisor.originalTwoStageStrictTotalProjection
#print axioms ArithCoh.DRR.Divisor.originalTwoStageStrictTotalProjection_geometricHomotopy
#print axioms ArithCoh.DRR.Divisor.originalTwoStageStrictTotalProjection_kernel_zero
#print axioms ArithCoh.DRR.Divisor.originalTwoStageTotalQuotientDefect
#print axioms ArithCoh.DRR.Divisor.originalTwoStageStrictTotalProjection_factor
#print axioms ArithCoh.DRR.Divisor.originalTwoStageGeometricVsSplitTotalProjection
#print axioms ArithCoh.DRR.InsertionMaps.TwoTermHom.bijective_f0_of_quasiIso_and_bijective_f1
#print axioms ArithCoh.DRR.Divisor.originalTwoStageToTotalStrictFiniteComparison_f1_id
#print axioms ArithCoh.DRR.Divisor.originalTwoStageToTotalStrictFiniteComparison_f0_bijective
#print axioms ArithCoh.DRR.Divisor.originalTwoStageTotalQuotientDefect_injective
#print axioms ArithCoh.DRR.Divisor.originalTwoStageTotalQuotientDefect_surjective
#print axioms ArithCoh.DRR.Divisor.originalTwoStageTotalQuotientDefectEquiv
#print axioms ArithCoh.DRR.InsertionMaps.ExactRow.transportQuotient
#print axioms ArithCoh.DRR.InsertionMaps.ExactRow.transportMiddle
#print axioms ArithCoh.DRR.InsertionMaps.FiltrationSquare.transportTotalQuotient
#print axioms ArithCoh.DRR.Divisor.originalFiniteStageGeometricTotalExact
#print axioms ArithCoh.DRR.Divisor.originalFiniteStageGeometricTotalExact_projection
#print axioms ArithCoh.DRR.Divisor.originalFiniteStageGeometricTotalExact_augmentationHomotopy
#print axioms ArithCoh.DRR.Divisor.originalFiniteStageGeometricSupportedExact
#print axioms ArithCoh.DRR.Divisor.originalFiniteStageGeometricFiltrationSquare0
#print axioms ArithCoh.DRR.Divisor.originalFiniteStageGeometricFiltrationSquare1
#print axioms ArithCoh.DRR.Divisor.originalFiniteGeometricCanonicalGradedFiltration
#print axioms ArithCoh.DRR.Divisor.originalFiniteGeometricSupportedDeterminant
#print axioms ArithCoh.DRR.Divisor.originalFiniteSplitSupportedDeterminant
#print axioms ArithCoh.DRR.Divisor.originalFiniteGeometricSupportedDeterminantDefect
#print axioms ArithCoh.DRR.Divisor.originalFiniteGeometricSupportedDeterminantDefect_triangle
#print axioms ArithCoh.DRR.Divisor.originalFiniteGeometricSupportedDefectScalar
#print axioms ArithCoh.DRR.Divisor.originalFiniteGeometricSupportedDefectScalar_ne_zero
#print axioms ArithCoh.DRR.Divisor.originalFiniteGeometricSupportedDefect_coordinate
