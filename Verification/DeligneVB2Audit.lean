import RequestProject.Deligne.VecBundleAdd
import RequestProject.Deligne.VecBundleSum
import RequestProject.Deligne.VecBundleAddIndep

/-! Axiom audit for §9 inputs VB2: additivity `λ(E) ≃ λ(E') ⊗ λ(E'')` on short exact sequences of
vector bundles (Deligne (11.1.3)), Koszul-corrected, independent of all models. -/

open ArithCoh.Deligne ArithCoh.Deligne.RR

#print axioms RRBunModel.SES.cech
#print axioms RRBunModel.SES.Model.add
#print axioms RRBunModel.SES.exists_model
#print axioms RRBunModel.SES.lamAdd
#print axioms RRBunModel.isLift_strict
#print axioms RRBunModel.Model.Hom.cmp_eq
#print axioms RRBunModel.SES.Model.add_natural
#print axioms ker_isQIso
#print axioms RRBunModel.Model.sumSES
#print axioms RRBunModel.Model.sum
#print axioms RRBunModel.Model.inlHom
#print axioms RRBunModel.Model.inrHom
#print axioms RRBunModel.SES.Model.sum_ses
#print axioms RRBunModel.SES.Model.sum
#print axioms RRBunModel.SES.Model.inlHom
#print axioms RRBunModel.SES.Model.inrHom
#print axioms RRBunModel.SES.Model.add_indep
#print axioms RRBunModel.SES.lamAdd_eq
