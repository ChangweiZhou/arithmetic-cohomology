import RequestProject.DRR.MumfordS4FractionBridge

/-!
# Final S4 fraction-field specialization audit

The actual structure-sheaf S4 model is retained. The canonical
algebra-equivalence is used, but the two explicit ideal-generator
transport obligations are theorem parameters, not assumed Picard
equalities. The global Mumford data is also still parameterized.
-/

#print axioms ArithCoh.DRR.MumfordS4FractionBridge.canonicalFractionEquiv
#print axioms ArithCoh.DRR.MumfordS4FractionBridge.unitS4PrincipalTransport
#print axioms ArithCoh.DRR.MumfordS4FractionBridge.unit_hodge_eq_curveLambda_of_principal_transport
#print axioms ArithCoh.DRR.MumfordS4FractionBridge.unit_absolute_mumford_of_principal_transport
