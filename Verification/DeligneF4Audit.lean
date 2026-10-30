import RequestProject.Deligne.Ic2BCLines
import RequestProject.Deligne.Ic2BC
import RequestProject.Deligne.VecBundleIc2BC

/-! Axiom audit for §9 inputs F4 (worker F): base change of the `I c²` line algebra, of `ic2`
lines and of the additivity `ic2Add`; bundle version for short exact sequences. -/

open ArithCoh.Deligne ArithCoh.Deligne.RR ArithCoh.Deligne.BC

#print axioms compat_refl
#print axioms compat_trans
#print axioms compat_symm
#print axioms compat_comm
#print axioms compat_congr
#print axioms compat_arrowCongr
#print axioms compat_tH
#print axioms compat_cancO
#print axioms compat_compL
#print axioms compat_tP
#print axioms compat_mulEquiv
#print axioms redBC_isBaseChange
#print axioms detBC_isBaseChange
#print axioms ic2BC_isBaseChange
#print axioms pairLineBC_isBaseChange
#print axioms compat_redAdd
#print axioms compat_detAdd
#print axioms compat_homSplitP
#print axioms compat_ic2Add
#print axioms ic2Add_isoBC
#print axioms RRBunModel.lamBCL
#print axioms RRBunModel.lamBCL_isBaseChange
#print axioms RRBunModel.SES.compat_lamAdd
#print axioms RRBunModel.SES.ic2Add_baseChange
#print axioms RRBunModel.SES.ic2Add_baseChange_flat
