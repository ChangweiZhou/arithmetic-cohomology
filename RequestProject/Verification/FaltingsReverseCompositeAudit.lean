import RequestProject.Faltings.Calculus.ReverseNodeNoetherToZetaGaussian

/-!
Focused kernel/axiom audit for the three newly composed conditional
reverse-chain endpoints, without importing the Faltings umbrella root.
Run only after the exact Lean 4.28.0 / pinned Mathlib targeted build.
The three reported axioms should be the standard Lean logical axioms;
a failed build means NO verification.
-/

#print axioms ArithCoh.Faltings.Calculus.rr_of_actual_node_noether_three_insertion_rules
#print axioms ArithCoh.Faltings.Calculus.reverse_noether_rr_theta_to_zeta_gaussian
#print axioms ArithCoh.Faltings.Calculus.reverse_original_node_noether_to_zeta_gaussian
