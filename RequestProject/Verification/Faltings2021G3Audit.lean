import RequestProject.Faltings.Degenerating.Graph.ContinuityRHS
import RequestProject.Faltings.Degenerating.Graph.Examples
import RequestProject.Faltings.Degenerating.DefectBridge
import RequestProject.Faltings.Degenerating.MetricDefectBridge_Lemma1
import RequestProject.Faltings.Degenerating.PrintedSignRegression

/-! Axiom audit, Faltings (2021) graph layer, milestone G3: Theorem 7 algebra (p.82 second
display = Theorem 7; first display differs), the lower bound, homogeneity and continuity, the
two worked examples of p.83, and the rebased legacy Degenerating files. -/

open ArithCoh.Faltings.Degenerating.Graph ArithCoh.Faltings.Degenerating.Graph.GenusGraph

#check @rhs82_eq_rhs7
#check @rhs82first_eq
#check @rhs7_lower
#check @TwoV.separating
#check @LoopG.nonseparating

#print axioms sum_val_mul
#print axioms gMid_eq
#print axioms sum_canon_diag
#print axioms rhs82_eq_rhs7
#print axioms rhs82first_eq
#print axioms excess_pos
#print axioms rhs7_lower
#print axioms gKK_scale
#print axioms cGam_scale
#print axioms rhs7_scale
#print axioms amat_mulVec
#print axioms amat_inj
#print axioms amat_solve
#print axioms amat_inv_continuousOn
#print axioms weight_eq_amat
#print axioms weight_continuousOn
#print axioms muPrime_continuousOn
#print axioms gG_eq_amat
#print axioms gG_continuousOn
#print axioms rhs7_continuousOn
#print axioms TwoV.separating
#print axioms TwoV.printed_sign_not_normalized
#print axioms TwoV.printed_sign_KK
#print axioms TwoV.gG_eq_twoVertexGreen
#print axioms TwoV.rhs7_eq_twoVertexDeltaExpression
#print axioms LoopG.genusTotal
#print axioms LoopG.nonseparating
#print axioms LoopG.rhs7_eq_oneLoopDeltaLinear
#print axioms ArithCoh.Faltings.Degenerating.weight_mem
#print axioms ArithCoh.Faltings.Degenerating.muPrime_prob
#print axioms ArithCoh.Faltings.Degenerating.cGamma_nonneg
#print axioms ArithCoh.Faltings.Degenerating.cGamma_homog
#print axioms ArithCoh.Faltings.Degenerating.gKK_homog
#print axioms ArithCoh.Faltings.Degenerating.lemma6_rel
#print axioms ArithCoh.Faltings.Degenerating.lemma6_ineq
#print axioms ArithCoh.Faltings.Degenerating.thm7RHS_expand
#print axioms ArithCoh.Faltings.Degenerating.rhs_homogeneous
#print axioms ArithCoh.Faltings.Degenerating.loglog_identified_in_defect
#print axioms ArithCoh.Faltings.Degenerating.loglog_dominated_by_linear
#print axioms ArithCoh.Faltings.Degenerating.delta_lower_bound
#print axioms ArithCoh.Faltings.Degenerating.defectObligations_status
#print axioms ArithCoh.Faltings.Degenerating.Bridge.principal_eq
#print axioms ArithCoh.Faltings.Degenerating.Bridge.principal_part_unique
#print axioms ArithCoh.Faltings.Degenerating.Bridge.sepGraph_values
#print axioms ArithCoh.Faltings.Degenerating.Bridge.separatingNodeData_of
#print axioms ArithCoh.Faltings.Degenerating.Bridge.loopGraph_graphPart
#print axioms ArithCoh.Faltings.Degenerating.Bridge.loopGraph_principal_one
#print axioms ArithCoh.Faltings.Degenerating.Bridge.loopNodeData_of
#print axioms ArithCoh.Faltings.Degenerating.Bridge.loopNodePrincipal_agrees_oneLoopDeltaModel
