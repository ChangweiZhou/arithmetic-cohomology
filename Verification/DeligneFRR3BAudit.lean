import RequestProject.Deligne.FRR.LocalLengthBaseChange
import RequestProject.Deligne.FRR.LocalLengthStalk
import RequestProject.Deligne.FRR.FractionalLinePullback

/-! Axiom audit for FRR3B: local intersection lengths as `log #(R/(I+J))` and their base change
(A05, finite part); base change of metrized fractional lines and FRR's `hProjection` (Z17). -/

open ArithCoh.Deligne.FRR

#print axioms localLength_eq_add
#print axioms localLength_simple_of_ne
#print axioms localLength_simple_self
#print axioms localLength_ne_top
#print axioms log_card_eq_sum_localLength
#print axioms sum_localLength_baseChange
#print axioms length_quotient_map_eq_localLength
#print axioms absNorm_map_ringOfIntegers
#print axioms absNorm_extendedHomₐ
#print axioms fractionalLine_pullback_degree
#print axioms cover_hProjection_fractional
