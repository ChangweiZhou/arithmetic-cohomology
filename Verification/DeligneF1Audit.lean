import RequestProject.Deligne.VecBundleHorseshoeData
import RequestProject.Deligne.VecBundleHorseshoeQIso
import RequestProject.Deligne.VecBundleSESData
import RequestProject.Deligne.VecBundleFilt3
import RequestProject.Deligne.VecBundleFilt3Assoc
import RequestProject.Deligne.VecBundleFilt3Regroup

/-! Axiom audit for §9 inputs F1 (worker F): the horseshoe with explicit lift data, the
`3 × 3` horseshoe (`ModelFilt3.exists`), associativity of `SES.lamAdd` on bundles and
regrouping of `Filt.lam`. -/

open ArithCoh.Deligne ArithCoh.Deligne.RR

#print axioms hsD
#print axioms hsU0
#print axioms hsU1
#print axioms hsD_inl
#print axioms snd_hsD
#print axioms hsU0_inl
#print axioms hsU1_inl
#print axioms K0_hsU0
#print axioms K1_hsU1
#print axioms exists_hs_data
#print axioms hs_isQIso
#print axioms ShortExact.inl_comp_prodMap
#print axioms RRBunModel.SES.HsData
#print axioms RRBunModel.SES.HsData.exists
#print axioms RRBunModel.SES.Model.ofData
#print axioms RRBunModel.Filt3Compat
#print axioms RRBunModel.Filt3Compat.ci0
#print axioms RRBunModel.Filt3Compat.cp0
#print axioms RRBunModel.Filt3Compat.cc0
#print axioms RRBunModel.Filt3Compat.dataF
#print axioms RRBunModel.ModelFilt3.ofData
#print axioms RRBunModel.ModelFilt3.exists
#print axioms RRBunModel.modelIso_self_castExt
#print axioms RRBunModel.ModelFilt3.cmp_σ23_σ13
#print axioms RRBunModel.ModelFilt3.assoc_equiv
#print axioms RRBunModel.congr_congr_lin
#print axioms RRBunModel.congr_assoc_lin
#print axioms RRBunModel.toLam
#print axioms RRBunModel.ofLam
#print axioms RRBunModel.cmp_refl
#print axioms RRBunModel.toLam_ofLam
#print axioms RRBunModel.SES.lamAdd_eq_any
#print axioms RRBunModel.SES.cmp_lamAdd
#print axioms RRBunModel.SES.lamAdd_assoc
#print axioms RRBunModel.Filt.lam_regroup
