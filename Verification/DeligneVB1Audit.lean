import RequestProject.Deligne.VecBundle
import RequestProject.Deligne.VecBundleChart
import RequestProject.Deligne.VecBundleHorseshoe
import RequestProject.Deligne.VecBundleSESAux
import RequestProject.Deligne.VecBundleSESNat
import RequestProject.Deligne.VecBundleSESPush
import RequestProject.Deligne.VecBundleSESSign

/-! Axiom audit for §9 inputs VB1: rank-`r` chart bundles, `λ` independent of the model and
compatible with base change, Mumford's universal model, the horseshoe lemma for models, and the
Koszul-corrected naturality of `detSES`. -/

open ArithCoh.Deligne ArithCoh.Deligne.RR

#print axioms RRBunModel.cmp
#print axioms RRBunModel.remodel
#print axioms RRBunModel.cmp_self
#print axioms RRBunModel.cmp_trans
#print axioms RRBunModel.baseChange
#print axioms RRBunModel.lamBC
#print axioms RRBunModel.cmp_baseChange
#print axioms RRBunModel.cmp_baseChange_flat
#print axioms RRBunModel.ofCech
#print axioms RRBunModel.ofCech_universal
#print axioms VBun.ofCech
#print axioms CBun.toVBun
#print axioms CBun.lam_toVBun
#print axioms exists_horseshoe
#print axioms ShortExact.prodMap
#print axioms eaMap_absorb
#print axioms detMulEquiv_ea
#print axioms pushQ_ea
#print axioms exists_adapted_section
#print axioms detSES_nat_key
#print axioms pushQ_detSES_elt
#print axioms pushQ_detSES
#print axioms detQ_sign_parity
#print axioms detSESK
#print axioms detQ_detSESK
