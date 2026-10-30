import RequestProject.Deligne.RROmega

/-! Axiom audit for Deligne RR6: `ω` as the trace dual of `π_*𝒪`; self-adjointness of
multiplication; canonical, pairing-compatible local trace duality for every `L_t`. -/

open ArithCoh.Deligne ArithCoh.Deligne.RR ArithCoh.Deligne.RR.P1C

#print axioms fun_laurent_smul
#print axioms fun_sum_single
#print axioms OmegaData.Θ_mul
#print axioms OmegaData.δ_mul
#print axioms dualM_bm'
#print axioms traceDualOf
#print axioms traceDualOf_pairing
#print axioms rr12Omega
#print axioms thetaOmega
