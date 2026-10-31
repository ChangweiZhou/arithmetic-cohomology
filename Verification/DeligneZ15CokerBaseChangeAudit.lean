import RequestProject.Deligne.FRR.ZKCokerBaseChange

/-! Axiom audit for Z15T: `ℂ ⊗_K −` preserves cokernels and their dimension, the two-chart Čech cokernel after base
change, and the image of the inclusion Čech map (row Z15 `hdual`, (R3) step 6, worker wF1). -/

open ArithCoh.Deligne.FRR

#print axioms zd_exact_baseChange_mkQ
#print axioms zd_surjective_baseChange_mkQ
#print axioms zdCokerBaseChangeEquiv
#print axioms zd_finrank_coker_baseChange
#print axioms zd_finrank_coker_congr
#print axioms zd_finrank_coker_cech2
#print axioms zd_range_cech2_incl
