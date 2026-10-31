import RequestProject.Deligne.FRR.HodgeVerticalSolve

/-! Axiom audit for HVS (worker wF2): integral solvability of `M z = m b` on a fibre whose
intersection form has radical `ℚ·a` (Zariski), the linear algebra of `FaltingsHodgeVerticalSplit`.
Consumer patches `docs/consumer_patches/FaltingsHodgeVerticalSplit.lean`,
`docs/consumer_patches/FaltingsHodgeAlmostAllIrreducible.lean`. -/

open ArithCoh.Deligne.FRR

#print axioms frrHVS_ker_le_span
#print axioms frrHVS_mem_range
#print axioms frrHVS_clear_denominators
#print axioms frrHVS_solve
#print axioms frrHVS_solve_real
