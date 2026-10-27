import RequestProject.Mumford.UniversalWeierstrass.DivisorNorm

/-! Axiom audit for `DivisorNorm.lean` (multiplicativity of the norm in the divisor).
Receipt: `verification/universal_weierstrass/RECEIPT_2026-10-27_A_divisorNorm.txt`. -/

open ArithCoh.UniversalWeierstrass

#print axioms MonicPolar.mul
#print axioms MonicPolar.mul_eq_zero
#print axioms mulFMap_injective
#print axioms ker_projF
#print axioms norm_mul_divisor
