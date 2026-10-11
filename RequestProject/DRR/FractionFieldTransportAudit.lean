import RequestProject.DRR.FractionFieldSteinitzTransport

/-!
# Audit the actual Picard/Steinitz fraction-field transport

No declaration postulates a Picard equality. The field-independent
statement for invertible submodules is unconditional; the determinant
endpoints require an explicit generator-level principal transport
identity, not a Mumford normalization or desired Picard equality.
-/

#print axioms ArithCoh.DRR.FractionFieldPicard.mapSubmoduleUnit
#print axioms ArithCoh.DRR.FractionFieldPicard.mapSubmoduleUnit_val
#print axioms ArithCoh.DRR.FractionFieldPicard.unitsToPic_mapSubmoduleUnit
#print axioms ArithCoh.DRR.FractionFieldPicard.detClass_eq_of_detIdeal_map
#print axioms ArithCoh.DRR.FractionFieldPicard.detClass_eq_of_detIdeal_principal_map

#print axioms ArithCoh.DRR.FractionFieldSteinitz.stClass_eq_of_principal_detIdeal_transport
#print axioms ArithCoh.DRR.FractionFieldSteinitz.lambdaClass_eq_of_stClass_field
#print axioms ArithCoh.DRR.FractionFieldSteinitz.modDet_eq_of_presentation_stClass_field
#print axioms ArithCoh.DRR.FractionFieldSteinitz.s4_detComplex_eq_modelLambda_of_principal_transports
