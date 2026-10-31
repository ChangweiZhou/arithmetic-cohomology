import RequestProject.Deligne.FRR.A02DegreePos

/-! Axiom audit for A02 `hpos` (worker wF1): `ℂ ⊗[K] L` has a maximal ideal, so every rank indexed by
FRR's horizontal point index `MaximalSpectrum (ℂ ⊗[K] L)` is positive. -/

open ArithCoh.Deligne.FRR

#print axioms frrA02_tensor_nontrivial
#print axioms frrA02_maximalSpectrum_nonempty
#print axioms frrA02_card_maximalSpectrum_pos
#print axioms frrA02_rank_pos_of_pointEquiv
