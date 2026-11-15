import RequestProject.Faltings.Degenerating.Graph.Measure
import RequestProject.Faltings.Degenerating.Graph.Cor3Remark

/-! Axiom audit, Faltings (2021) graph layer, milestone G1: Lemma 2, Corollary 3 and its
Remark, the weights `w_e` (Foster, bounds, bridges, homogeneity), `μ′`, `K`, and `g_Γ`
(symmetry, homogeneity, minimum principle, `g(A,A) ≤ 0`, minimal energy). -/

open ArithCoh.Faltings.Degenerating.Graph ArithCoh.Faltings.Degenerating.Graph.GenusGraph

#check @proj_abs_le
#check @cor3
#check @cor3_remark_scaled
#check @cor3_remark_limit
#check @sum_weight
#check @weight_dual_norm
#check @weight_eq_zero_iff_isBridge
#check @muPrime_sum
#check @gG_min

#print axioms proj_unique
#print axioms proj_scale
#print axioms proj_abs_le
#print axioms cor3_general
#print axioms cor3
#print axioms cor3_remark_scaled
#print axioms cor3_remark_limit
#print axioms sInner_proj_single
#print axioms sInner_perp_single
#print axioms weight_nonneg
#print axioms weight_le_one
#print axioms weight_dual_norm
#print axioms weight_scale
#print axioms weight_loop
#print axioms weight_eq_zero_iff_cycles
#print axioms sum_weight
#print axioms finrank_cycles_add_card
#print axioms isBridge_iff_cycles
#print axioms weight_eq_zero_iff_isBridge
#print axioms green_poisson
#print axioms green_mean
#print axioms green_unique
#print axioms green_symm
#print axioms green_scale
#print axioms green_diag_energy
#print axioms green_diag_nonpos
#print axioms green_diag_isLeast
#print axioms green_diag_eq_perp
#print axioms green_min
#print axioms green_diag_le_mean
#print axioms muPrime_nonneg
#print axioms muPrime_sum
#print axioms muPrime_scale
#print axioms two_g_muPrime
#print axioms canon_sum
#print axioms gG_poisson
#print axioms gG_mean
#print axioms gG_symm
#print axioms gG_scale
#print axioms gG_min
#print axioms gG_diag_nonpos
