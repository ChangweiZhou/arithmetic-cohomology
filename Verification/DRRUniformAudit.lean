import RequestProject.Mumford.UniversalWeierstrass.DRRUniform

/-! Axiom audit: point steps, `𝒪(n·O − Q)`, the uniform VAR2, DRR from it; and a re-check of the
T1 results after the `finrank_FQ → finrank_FQw` rename. -/

open ArithCoh.UniversalWeierstrass ArithCoh.Infrastructure

#print axioms PointStep.range_h0Map
#print axioms PointStep.range_evH0
#print axioms PointStep.range_conn
#print axioms PointStep.h1Map_surjective
#print axioms PointStep.h1Map_bijective_of_surjective
#print axioms PointStep.conn_injective_of_zero
#print axioms detCongr_gen
#print axioms detStepS_gen
#print axioms detStepZ_gen
#print axioms det_rotate_unipotent
#print axioms kerBasis
#print axioms splitOfLifts
#print axioms cancelLine_apply
#print axioms var2Up_apply
#print axioms var2Down_apply
#print axioms regroupLine_apply
#print axioms dualStep_gen
#print axioms drrAssemble_apply'
#print axioms stepP
#print axioms stepN
#print axioms h1QPEquiv
#print axioms h0QPBasis
#print axioms rQP_gen
#print axioms rQN_gen
#print axioms qP_gen
#print axioms qN_gen
#print axioms qM_gen
#print axioms vP_gen
#print axioms vM_gen
#print axioms vQP_gen
#print axioms vQN_gen
#print axioms drrP_section
#print axioms drrM_section
#print axioms drrQP_section
#print axioms drrQN_section
#print axioms universalWeierstrass_drr_uniform
#print axioms universalWeierstrass_drr_twistQ
#print axioms restrictNeg_gen
#print axioms h1NegBasis_det_h1Ad
#print axioms var2Neg_gen
#print axioms drrIsoNeg_section
#print axioms universalWeierstrass_drr_neg
