import RequestProject.Deligne.VecBundleSESBC
import RequestProject.Deligne.VecBundleSESBCLam

/-! Axiom audit for §9 inputs F2 (worker F): base change of short exact sequences of bundles,
of their models, and of the additivity isomorphism `SES.lamAdd`. -/

open ArithCoh.Deligne ArithCoh.Deligne.RR

#print axioms RRBunModel.Model.BCQ
#print axioms RRBunModel.prodRight_comp_baseChange_prodMap
#print axioms RRBunModel.SES.baseChange
#print axioms RRBunModel.SES.Model.bc
#print axioms RRBunModel.cmp_symm
#print axioms RRBunModel.SES.lamAdd_symm_tmul
#print axioms RRBunModel.SES.lamAdd_baseChange
#print axioms RRBunModel.SES.lamAdd_baseChange_flat
