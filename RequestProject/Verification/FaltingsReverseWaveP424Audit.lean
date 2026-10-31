module

public import RequestProject.Faltings.Calculus.DivisorZetaAllResidueDegrees
public import RequestProject.Faltings.Calculus.DivisorZetaInfiniteResiduePartition
public import RequestProject.Faltings.Calculus.DivisorZetaSelectedLiftDegrees
public import RequestProject.Faltings.Calculus.QuadraticBadImageLocus
public import RequestProject.Faltings.Calculus.ClosedPointResidueDegree
public import RequestProject.Faltings.Calculus.FiniteFieldSquareCoverContrast
public import RequestProject.Faltings.Calculus.IrreducibleDivisorPoleReverse
public import RequestProject.Faltings.Calculus.ReducibleDivisorPoleGap
public import RequestProject.Faltings.Calculus.DivisorZetaReducibleConvolution

@[expose] public section

/-!
Faltings 1984 reverse wave §8 p.424 → p.422, focused declaration and
axiom-closure audit. WIP FILE ONLY: this has not been compiled.

Using the pinned project toolchain, first compile each of the nine
imports SEPARATELY, <= 280 seconds each, then this file:
  timeout 280s lake env lean RequestProject/Verification/FaltingsReverseWaveP424Audit.lean
Do not add these to RequestProject/Faltings.lean, merge to main,
or declare paper-level theorems before the geometric producers exist.
-/

#print axioms ArithCoh.Faltings.Calculus.mem_smallResidueDegrees_iff
#print axioms ArithCoh.Faltings.Calculus.smallResidueDegrees_finite_weight_partition
#print axioms ArithCoh.Faltings.Calculus.smallResidueDegrees_strict_pole_separation
#print axioms ArithCoh.Faltings.Calculus.theorem9b_all_small_residue_degrees_conditional

#print axioms ArithCoh.Faltings.Calculus.smallResidueSigmaEquiv
#print axioms ArithCoh.Faltings.Calculus.smallResidue_tsum_partition
#print axioms ArithCoh.Faltings.Calculus.selectedLowResidueLift_image
#print axioms ArithCoh.Faltings.Calculus.selectedLowResidueLift_small
#print axioms ArithCoh.Faltings.Calculus.selectedBadSigmaEquiv
#print axioms ArithCoh.Faltings.Calculus.selectedLowResidue_tsum_partition

#print axioms ArithCoh.Faltings.Calculus.quadratic_collision_forces_linear_coeff_zero
#print axioms ArithCoh.Faltings.Calculus.quadratic_bad_image_locus_iff_linear_coeff_zero
#print axioms ArithCoh.Faltings.Calculus.quadratic_bad_image_locus_proper

#print axioms ArithCoh.Faltings.Calculus.closed_point_residue_degree_tower
#print axioms ArithCoh.Faltings.Calculus.finite_field_square_cover_positive_point_fraction

#print axioms ArithCoh.Faltings.Calculus.irreducible_series_positive_pole_of_factorization
#print axioms ArithCoh.Faltings.Calculus.infinitely_many_irreducibles_of_positive_pole

#print axioms ArithCoh.Faltings.Calculus.mem_properDegreeSplits_iff
#print axioms ArithCoh.Faltings.Calculus.h0max_proper_summand_bound
#print axioms ArithCoh.Faltings.Calculus.proper_summand_pole_strict_gap
#print axioms ArithCoh.Faltings.Calculus.reducible_subseries_density_zero_of_convolution

#print axioms ArithCoh.Faltings.Calculus.reducibleSelectedPair_injective
#print axioms ArithCoh.Faltings.Calculus.reducible_tsum_le_positive_pair_tsum
#print axioms ArithCoh.Faltings.Calculus.positivePairDegreeSigmaEquiv
#print axioms ArithCoh.Faltings.Calculus.positive_pair_tsum_eq_degree_convolution
#print axioms ArithCoh.Faltings.Calculus.reducible_tsum_le_degree_convolution
