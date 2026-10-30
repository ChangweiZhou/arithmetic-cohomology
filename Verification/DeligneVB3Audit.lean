import RequestProject.Deligne.VecBundleIc2Lines
import RequestProject.Deligne.VecBundleIc2
import RequestProject.Deligne.VecBundleIc2Bun

/-! Axiom audit for §9 inputs VB3: additivity (9.7.9) of `I c²` on short exact sequences,
`I c²(E) ≃ (I c²(E') ⊗ I c²(E'')) ⊗ ⟨det E', det E''⟩`, natural and model independent. -/

open ArithCoh.Deligne ArithCoh.Deligne.RR

#print axioms tH_nat
#print axioms cancO_nat
#print axioms compL_tmul
#print axioms compL_nat
#print axioms tP_tmul
#print axioms tP_nat
#print axioms redAdd
#print axioms detAdd
#print axioms homSplitP
#print axioms ic2Add
#print axioms redAdd_nat
#print axioms detAdd_nat
#print axioms homSplitP_nat
#print axioms ic2Add_nat
#print axioms RRBunModel.SES.lamAdd_remodel
#print axioms RRBunModel.SES.ic2Add
#print axioms RRBunModel.SES.ic2Add_indep
