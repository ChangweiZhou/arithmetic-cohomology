import RequestProject.Faltings.Calculus.P1NaiveVolumeRemark
import RequestProject.Faltings.RRToHodgeReverse
import RequestProject.Faltings.Calculus.CanonicalSquareNonnegativeReverse

/-!
Focused source-level audit for new post-Riemann--Roch / remarks.
This file has NOT been run with the repo-pinned Lean toolchain.
Do not import into the accepted project root before it typechecks.
Expected exact-file command:
  timeout 280s lake env lean RequestProject/Verification/FaltingsPostRRAudit.lean
-/

#print axioms ArithCoh.Faltings.Calculus.p1NaiveFactor_one
#print axioms ArithCoh.Faltings.Calculus.p1NaiveFactor_two
#print axioms ArithCoh.Faltings.Calculus.p1NaiveFactor_three
#print axioms ArithCoh.Faltings.Calculus.p1NaiveFactor_four
#print axioms ArithCoh.Faltings.Calculus.p1NaiveFactor_cubic_ratio
#print axioms ArithCoh.Faltings.Calculus.p1_naive_four_sample_log_nonquadratic

#print axioms ArithCoh.Faltings.hodge_height_identity_of_rr_theta
#print axioms ArithCoh.Faltings.hodge_index_nonpos_of_rr_theta
#print axioms ArithCoh.Faltings.hodge_index_nonpos_of_vertical_orthogonal_decomposition
#print axioms ArithCoh.Faltings.canonical_section_bound_of_hodge
#print axioms ArithCoh.Faltings.canonical_section_bound_of_rr_theta

#print axioms ArithCoh.Faltings.Calculus.canonical_square_nonneg_of_rational_effective_bounds
