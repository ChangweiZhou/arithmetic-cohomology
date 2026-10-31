import RequestProject.Deligne.FRR.E08Core

/-! Axiom audit for the E08 intersection core (worker wF1): over any `AdditiveIntersection`,
numerical minimality + `(F_v, K) = 0` give `(C, K) = 0` for every fibre component, and the
decomposition `K = P + V + W` with `(K, P) = (K, W) = 0` gives `(K, K) = 0`. -/

open ArithCoh.Deligne.FRR

#print axioms frrE08PairLeft
#print axioms frrE08_pair_sum_left
#print axioms frrE08_component_orthogonal
#print axioms frrE08_self_pair_zero
