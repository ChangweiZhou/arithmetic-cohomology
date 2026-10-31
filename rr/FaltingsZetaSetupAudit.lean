import FaltingsIfaceZeta
import FaltingsZetaSetupQuotient

/-! # Axiom audit for M21b (Z lane): d10 `FaltingsZetaSetup` (Z01) and Z02 -/

open ArithCoh.Faltings.Zeta

-- d10 (rr/FaltingsIfaceZeta.lean)
#print axioms FaltingsZetaSetup
#print axioms FaltingsZetaMinusTwoCurve
#print axioms faltingsZetaGenus
#print axioms faltingsZetaDegree
#print axioms faltingsZetaFibre_base
#print axioms faltingsZeta_mem_fibre_support
#print axioms FaltingsZetaSetup.pair_prime_nonneg
#print axioms FaltingsZetaSetup.pair_infiniteFibre
#print axioms FaltingsZetaSetup.pair_infiniteFibre_pos
#print axioms FaltingsZetaSetup.genus_ne_zero

-- Z02 (rr/FaltingsZetaSetupQuotient.lean)
#print axioms faltingsZeta_log_card_mem_zmultiples
#print axioms faltingsZeta_base_eq_of_mem_closure
#print axioms faltingsZeta_log_residueCard_mem
#print axioms faltingsZeta_kernel_mem_zmultiples
#print axioms faltingsZeta_pair_vertical_mem_zmultiples
#print axioms faltingsZeta_log_norm_le_pair
#print axioms faltingsZetaHeight_eq_sum
#print axioms mem_faltingsZetaMinusTwoSet_iff
#print axioms FaltingsZetaSetup.minusTwoCurve
#print axioms faltingsZetaHeight_eq_zero_of_mem
#print axioms faltingsZetaDegree_eq_zero_of_mem
#print axioms faltingsZetaHeight_eq_of_mk_eq
#print axioms faltingsZetaDegree_eq_of_mk_eq
#print axioms mem_faltingsZetaEffectiveClasses_iff
#print axioms faltingsZeta
#print axioms faltingsZeta_term_norm
#print axioms faltingsZetaClassHeight_nonneg
#print axioms faltingsZeta_term_norm_le_one
#print axioms faltingsZeta_vertical_normLe_finite
#print axioms faltingsZeta_vertical_locallyFinite
#print axioms faltingsZeta_locallyFinite_fixedPart
