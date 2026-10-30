import RequestProject.Deligne.WeierstrassTwist
import RequestProject.Deligne.P1Var2

/-! Axiom audit for Deligne D4c-2: the UniversalWeierstrass models of `𝒪(±n·O)` in the Deligne
framework (old `DetLine` = `detCx`, cohomology models in two-chart form, `modelIso` to any
perfect model, `λ(𝒪)` of `weierstrassData`). Also re-audits `P1Var2` after replacing its
duplicate `isQIso_of_equiv` by D1b's `isQIso_of_iso`. -/

open ArithCoh.Deligne ArithCoh.UniversalWeierstrass

#print axioms detLineEquiv
#print axioms cohSec
#print axioms cohSec_spec
#print axioms cechN_prodComm
#print axioms modelN_isQIso
#print axioms lamEquiv
#print axioms lamModelIso
#print axioms cechN_yEquiv
#print axioms lam0EquivDeligne
#print axioms cechNeg_prodComm
#print axioms modelNeg_isQIso
#print axioms lamNegEquiv
#print axioms lamNegModelIso
#print axioms laurentP
#print axioms laurentTw
#print axioms p1DivisorDet
#print axioms p1Var2
