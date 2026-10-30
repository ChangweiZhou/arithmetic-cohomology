import RequestProject.Deligne.DRRCurve

/-! Axiom audit for Deligne I1 (worker I): `OmegaData` from a principal trace dual
(`OmegaData.ofPrincipal`), its instances (monogenic, `ℙ¹_R`, Weierstrass, hyperelliptic, each equal
to the earlier hand-built `OmegaData`), and the top-level Theorem 9.9 entry point `drr_curve`
with its corollaries. -/

open ArithCoh.Deligne ArithCoh.Deligne.RR.P1C ArithCoh.Deligne.RR.P1C.OP

-- OmegaPrincipalChart
#print axioms trD
#print axioms trD_expand
#print axioms trDEv
#print axioms trDualMap
#print axioms cdual
#print axioms principal_iff
-- OmegaPrincipalLoc
#print axioms frame01
#print axioms theta_mul_of
#print axioms loc0
#print axioms loc0_rho0
#print axioms loc0_unique
#print axioms dco
#print axioms dco_rho0
#print axioms dco_bijective
-- OmegaPrincipal
#print axioms dco_g
#print axioms dco_w_rho1
#print axioms PrincipalTraceDual
#print axioms PrincipalTraceDual.bij0
#print axioms PrincipalTraceDual.bij1
#print axioms OmegaData.ofPrincipal
#print axioms OmegaData.ofPrincipal_w
-- OmegaPrincipalInst
#print axioms OmegaData.ext_of
#print axioms ArithCoh.Deligne.Mgc.MonoData.prin
#print axioms ArithCoh.Deligne.Mgc.MonoData.loc0_ell0
#print axioms ArithCoh.Deligne.Mgc.MonoData.ofPrincipal_prin
#print axioms selfPrin
#print axioms ofPrincipal_selfPrin
#print axioms ArithCoh.Deligne.Mgc.wPrin
#print axioms ArithCoh.Deligne.Mgc.ofPrincipal_wPrin
#print axioms ArithCoh.Deligne.Mgc.hypPrin
#print axioms ArithCoh.Deligne.Mgc.ofPrincipal_hypPrin
-- DRRCurve
#print axioms drr_curve
#print axioms drr_curve_rk
#print axioms drr_curve_ii
#print axioms drr_curve_i
#print axioms drr_curve_theta
#print axioms drr_curve_P1
#print axioms drr_curve_hyp
#print axioms drr_curve_weierstrass
