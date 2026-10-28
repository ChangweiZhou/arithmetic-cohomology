import RequestProject.Deligne.TwoTermBaseChange
import RequestProject.Deligne.CohModel

/-! Axiom audit for Deligne D1c (§1.1): perfect models of a two-term complex, independence of
the model, base change, the cohomology model and the Weierstrass regression test. -/

open ArithCoh.Deligne ArithCoh.UniversalWeierstrass

#print axioms IsQIso.of_homotopy
#print axioms IsQIso.of_comp
#print axioms exists_lift
#print axioms lift_homotopic
#print axioms IsLift.isQIso
#print axioms IsLift.trans
#print axioms detQ_lift_indep
#print axioms modelIso_eq
#print axioms modelIso_self
#print axioms modelIso_trans
#print axioms bcAlg_coe_map
#print axioms IsQIso.baseChange
#print axioms bcDet_extBCR
#print axioms conePhi_baseChange
#print axioms pushQ_baseChange
#print axioms detQ_baseChange
#print axioms IsLift.baseChange
#print axioms modelIso_baseChange
#print axioms cohModel_isQIso
#print axioms weierstrass_cohModel_isQIso
#print axioms weierstrass_H0_rank
#print axioms weierstrass_H1_rank
