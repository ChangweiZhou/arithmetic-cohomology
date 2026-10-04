import RequestProject.SerreLambda.ExtGlobalConormalChartUnitCore

/-! Audit the complete inferred proposition and its axiom closure without
printing the proof-producing definition's value. -/

set_option pp.universes true in
#check @ArithCoh.SerreLambda.conormalAffineSpecIso_generator_proof

#print axioms ArithCoh.SerreLambda.conormalAffineSpecIso_generator_proof
