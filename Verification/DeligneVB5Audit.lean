import RequestProject.Deligne.VecBundleAssoc
import RequestProject.Deligne.VecBundleFilt

/-! Axiom audit for §9 inputs VB5: associativity of the (Koszul-corrected) additivity
isomorphism (Deligne 4.3(d)) and filtrations `λ(E) ≃ ⊗ λ(Lᵢ)`. -/

open ArithCoh.Deligne ArithCoh.Deligne.RR

#print axioms detMul_assoc_ea
#print axioms CxFilt3
#print axioms castCx
#print axioms detSES_assocFilt3
#print axioms detSESK_assoc
#print axioms RRBunModel.lamList
#print axioms RRBunModel.Filt.lam
#print axioms RRBunModel.Filt.lam_step
#print axioms RRBunModel.ModelFilt3.σ23
#print axioms RRBunModel.ModelFilt3.σ13
#print axioms RRBunModel.ModelFilt3.assoc_tmul
