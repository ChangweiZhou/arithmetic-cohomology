import RequestProject.Deligne.FRR.OrderNormIndex

/-! Axiom audit for the global half of FRR M5b (`ArakelovPrincipalFiniteNormFormula`), worker wF2:
index of an order = finite mass of the relative norm. -/

open ArithCoh.Deligne.FRR

#print axioms natCard_quot_span_singleton_eq_natAbs_norm
#print axioms algebraMap_int_injective_of_free
#print axioms isLocalization_int_of_isFractionRing
#print axioms log_card_quot_eq_neg_log_finiteMass_norm
