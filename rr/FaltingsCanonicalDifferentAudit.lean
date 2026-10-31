import FaltingsCanonicalDifferentCodifferent
import FaltingsCanonicalDifferentNorm
import FaltingsCanonicalSectionAdjunction

/-! Audit for M13 (A07 and C02 finite part, K lane). -/
open ArithCoh.Faltings.RiemannRochConstruction
open ArithCoh.Faltings.RiemannRochConstruction.FrrCanonicalCodifferent

-- A07, lattice form
#print axioms frrCanonicalTraceDual_localize
#print axioms frrCanonicalResidueH0Image_eq_codifferent
-- A07, norm form
#print axioms frrCanonicalTraceScalar_self
#print axioms frrCanonicalDiscr_codifferent_product
#print axioms frrCanonicalOrderDiscriminant_index
#print axioms frrCanonicalDifferentLogNorm_eq
#print axioms frrCanonicalHorizontalConstant_eq
#print axioms frrCanonicalHorizontalConstant_eq_different
-- C02, finite part
#print axioms frrCanonicalSection_codifferent_eq
#print axioms frrCanonicalSection_orderDiscriminant
#print axioms frrCanonicalSection_differentLogNorm
#print axioms frrCanonicalSection_orderedPoints_length
#print axioms frrCanonicalSection_horizontalConstant
#print axioms frrCanonicalSection_adjunction_finite
#print axioms frrCanonicalSection_horizontalConstant_eq_zero
#print axioms frrCanonicalSection_adjunction
