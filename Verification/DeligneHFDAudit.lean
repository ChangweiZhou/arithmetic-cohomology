import RequestProject.Deligne.FRR.HodgeFibreDegree

/-! Axiom audit for HFD (worker wF2): `FaltingsHodgeFibreDegree` reduced to primes, the vertical-prime
case, failure under rescaling the fibre, and a finite place exists. Consumer patch
`docs/consumer_patches/FaltingsHodgeFibreDegree.lean`. -/

open ArithCoh.Deligne.FRR

#print axioms frrHFD_finite_of_primes
#print axioms frrHFD_of_primes
#print axioms frrHFD_prime_of_row_zero
#print axioms frrHFD_not_both
#print axioms frrHFD_nonempty_place
