import RequestProject.Faltings.Calculus.ArakelovFiniteKernelInfinityGluing
import RequestProject.Faltings.Calculus.ReverseNoetherToOriginalFibreGaussian

/-!
Targeted acceptance check for Faltings 1984 reverse §2 -> §8 gluing.
Run with the repo-pinned Lean/Mathlib only. This file is a proof
CHECKER, not evidence that a check has already succeeded.

The included results must have only Lean's standard logical axioms,
and no imported sorryAx or custom geometry axioms. Keep this outside
the umbrella root until the focused closure actually compiles.
-/

#print axioms ArithCoh.Faltings.Calculus.archFibreMass_add
#print axioms ArithCoh.Faltings.Calculus.arakelovInfinityPair_add_right
#print axioms ArithCoh.Faltings.Calculus.arakelovInfinityPair_symm
#print axioms ArithCoh.Faltings.Calculus.arakelovInfinityExtension_pair_fibre
#print axioms ArithCoh.Faltings.Calculus.arakelovInfinityExtension_fibre_fibre
#print axioms ArithCoh.Faltings.Calculus.arakelovInfinityExtension_base_fibre
#print axioms ArithCoh.Faltings.Calculus.arakelovInfinityExtension_canonical_fibre
#print axioms ArithCoh.Faltings.Calculus.p422_expansion_from_infinite_fibres_and_weighted_matrix
#print axioms ArithCoh.Faltings.Calculus.class_intersection_coercive_of_rr_theta
#print axioms ArithCoh.Faltings.Calculus.reverse_node_rr_theta_to_arithmetic_class_gaussian

#print axioms ArithCoh.Faltings.Calculus.finiteKernelAdditiveIntersection
#print axioms ArithCoh.Faltings.Calculus.finiteGenericDegreeHom
#print axioms ArithCoh.Faltings.Calculus.arakelovInfinityExtension_eq_pairingReverse
#print axioms ArithCoh.Faltings.Calculus.finiteCartierGreenAdditiveIntersection
#print axioms ArithCoh.Faltings.Calculus.localCartierGreen_fullPair_eq_extension
#print axioms ArithCoh.Faltings.Calculus.arakelovInfinityExtension_base_principal_zero
