import RequestProject.Faltings.Degenerating.Graph.TwoVertex
import RequestProject.Faltings.Degenerating.Graph.SubdivisionWeights

/-! Axiom audit, Faltings (2021) graph layer, milestone G2: Lemma 6 (identity unconditionally,
estimate under `K ≥ 0`, counterexample for a genus-0 leaf), the edge identity
`g(A-B,A-B) = -s(1-w)`, the p.82 midpoint identity, and edge subdivision. -/

open ArithCoh.Faltings.Degenerating.Graph ArithCoh.Faltings.Degenerating.Graph.GenusGraph

#check @lemma6_rel
#check @lemma6_ineq
#check @lemma6_ineq_fails_genus0_leaf
#check @greenB_edge
#check @greenB_midpoint
#check @subdiv_green_mid

#print axioms greenB_dipole
#print axioms green_edge
#print axioms greenB_edge
#print axioms greenB_midpoint
#print axioms diag_edge
#print axioms cGam_nonneg
#print axioms laplacian_diag
#print axioms lemma6_rel
#print axioms gKK_eq
#print axioms lemma6_ineq
#print axioms TwoV.gG
#print axioms TwoV.cGam
#print axioms TwoV.gKK
#print axioms lemma6_ineq_fails_genus0_leaf
#print axioms lap_ext
#print axioms lap_tent
#print axioms subdiv_green_old
#print axioms subdiv_green_mid_row
#print axioms subdiv_green_mid
#print axioms subdiv_green_mid'
#print axioms subdiv_weight_half
#print axioms subdiv_weight_none
#print axioms subdiv_weight_other
#print axioms subdiv_genusTotal
