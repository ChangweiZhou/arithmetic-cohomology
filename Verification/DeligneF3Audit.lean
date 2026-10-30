import RequestProject.Deligne.StepComp
import RequestProject.Deligne.VecBundleAssoc
import RequestProject.Deligne.VecBundleFilt3Regroup
import RequestProject.Deligne.VecBundleSESBCLam

/-! Axiom audit for F3 (worker F): B's `detSES_assoc` (VecBundleAssoc) renamed to
`detSES_assocFilt3`, so that `StepComp` (whose `detSES_assoc` is unchanged) and
`VecBundleAssoc` import together; downstream modules rebuilt. -/

open ArithCoh.Deligne ArithCoh.Deligne.RR

#print axioms detSES_assoc
#print axioms detSES_assocFilt3
#print axioms detSESK_assoc
#print axioms RRBunModel.ModelFilt3.assoc_tmul
#print axioms RRBunModel.SES.lamAdd_assoc
#print axioms RRBunModel.Filt.lam_regroup
#print axioms RRBunModel.SES.lamAdd_baseChange_flat
