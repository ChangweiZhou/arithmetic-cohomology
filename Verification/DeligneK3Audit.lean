import RequestProject.Deligne.SerreInvRescale

/-! Axiom audit for Deligne K3 (worker K): G's rescaling lemma for `var2Pr`, and the necessity
of tying the Serre inputs together in `Resp761`/`Resp762`. -/

open ArithCoh.Deligne ArithCoh.Deligne.RR.P1C

#print axioms smulOfUnit_trans_smulOfUnit
#print axioms arrowCongr_trans_smul_left
#print axioms arrowCongr_trans_smul_right
#print axioms unit_eq_of_trans_smul
#print axioms unit_eq_of_comp
#print axioms mDetDual_trans_smul
#print axioms prSerre_trans_smul
#print axioms var2Pr_trans_smul
#print axioms resp762_rescale
#print axioms resp761_rescale
