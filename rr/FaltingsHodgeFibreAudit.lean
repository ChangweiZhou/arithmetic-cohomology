import FaltingsHodgeVertical

/-! # Audit for roadmap M15 (rows H01–H04, lane H): `#print axioms` receipts. -/

open ArithCoh.Faltings.Hodge

-- H01
#print axioms faltingsHodge_fibreShift_square
#print axioms faltingsHodge_exists_positive_square
-- H02
#print axioms faltingsHodge_fibreMatrix_symm
#print axioms faltingsHodge_fibreMatrix_off_nonneg
#print axioms faltingsHodge_fibreMatrix_row_zero
#print axioms faltingsHodge_fibre_negSemidef
#print axioms faltingsHodge_fibre_pair_eq
#print axioms faltingsHodge_fibre_pair_nonpos
-- H03
#print axioms faltingsHodge_fibreMatrix_reachable
#print axioms faltingsHodge_fibre_square_zero_iff
#print axioms faltingsHodge_fibre_pair_zero_iff
#print axioms faltingsHodge_infiniteFibre_square
-- H04
#print axioms faltingsHodge_pair_vertical_distinct_places
#print axioms faltingsHodge_pair_vertical_infiniteFibre
#print axioms faltingsHodge_pair_vertical_includeInfinite
#print axioms faltingsHodge_verticalMatrix_block
#print axioms faltingsHodge_vertical_eq_sum
#print axioms faltingsHodge_vertical_negSemidef
#print axioms faltingsHodge_vertical_pair_eq
#print axioms faltingsHodge_vertical_pair_nonpos
-- bridge additions (rr/FaltingsRRPublicNamesUnfold.lean)
#print axioms ArithCoh.Faltings.RR.distinctPrimeMeeting_support_mem
#print axioms ArithCoh.Faltings.RR.distinctPrimeFiniteIntersection_eq_zero_of_disjoint
#print axioms ArithCoh.Faltings.RR.primeGenericDegree_vertical
#print axioms ArithCoh.Faltings.RR.divisorSheaf_locallyRankOne
