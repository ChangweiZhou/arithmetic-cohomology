module

public import RequestProject.Faltings.Calculus.DivisorZetaUniformSectionPacking
public import RequestProject.Faltings.Calculus.DivisorZetaGlobalPoleFromPacking
public import RequestProject.Faltings.Calculus.DivisorZetaClassGaussianSummable
public import RequestProject.Faltings.Calculus.DivisorZetaJensenLatticeSeparation
public import RequestProject.Faltings.Calculus.DivisorZetaFiniteIndexCosetGaussian
public import RequestProject.Faltings.Calculus.DivisorZetaHaarBallPacking
public import RequestProject.Faltings.Calculus.DivisorZetaGeometricShellCount
public import RequestProject.Faltings.Calculus.DivisorZetaDyadicSectionPartition

@[expose] public section

/-!
Narrow independent acceptance test: Faltings 1984 §8 Theorem 8,
Z13 uniform class envelope from Hodge + Jensen + packing.

This file HAS NOT been executed under the pinned Lean toolchain.
Use <=280 seconds per exact-file check, in dependency order:
  DivisorZetaUniformSectionPacking
  DivisorZetaClassGaussianSummable
  DivisorZetaJensenLatticeSeparation
  DivisorZetaGlobalPoleFromPacking
  FaltingsZ13UniformPackingAudit
Do not import WIP into RequestProject.Faltings or trigger full build.

Mathematical original-geometry requirements remain:
  * source section lattice and class-lattice identification,
  * actual norm and Dirichlet K-unit orbit quotient,
  * uniform volume-packing theorem from min separation,
  * finite-index/coset class bookkeeping,
  * positive fixed-class leading residue.
-/

#print axioms ArithCoh.Faltings.Calculus.class_minimum_L2_norm_of_gaussian_height
#print axioms ArithCoh.Faltings.Calculus.arithmetic_section_lattice_pairwise_separated
#print axioms ArithCoh.Faltings.Calculus.class_dyadic_shell_bound_of_count_and_norm
#print axioms ArithCoh.Faltings.Calculus.class_series_uniform_gaussian_of_shell_bounds
#print axioms ArithCoh.Faltings.Calculus.gaussian_le_inverse_even_power
#print axioms ArithCoh.Faltings.Calculus.class_gaussian_summable_on_discrete_ZLattice
#print axioms ArithCoh.Faltings.Calculus.class_gaussian_envelope_summable
#print axioms ArithCoh.Faltings.Calculus.global_positive_divisor_pole_of_uniform_section_packing

#print axioms ArithCoh.Faltings.Calculus.shifted_norm_square_lower
#print axioms ArithCoh.Faltings.Calculus.translated_gaussian_le_unshifted
#print axioms ArithCoh.Faltings.Calculus.class_gaussian_summable_on_lattice_translate
#print axioms ArithCoh.Faltings.Calculus.class_gaussian_summable_on_finitely_many_cosets

-- Newest reverse sweep: quantitative Haar packing and true lattice dyadic partition.
#print axioms ArithCoh.Faltings.Calculus.haar_separated_finset_card_mul_bound
#print axioms ArithCoh.Faltings.Calculus.haar_separated_finset_card_le_pow
#print axioms ArithCoh.Faltings.Calculus.haar_dyadic_shell_card_le
#print axioms ArithCoh.Faltings.Calculus.haar_dyadic_shell_card_le_maxrank
#print axioms ArithCoh.Faltings.Calculus.genuineHaar_unitBall_real_pos
#print axioms ArithCoh.Faltings.Calculus.lattice_dyadic_shell_count_of_hodge_jensen
#print axioms ArithCoh.Faltings.Calculus.existsUnique_dyadic_interval
#print axioms ArithCoh.Faltings.Calculus.integralSectionDyadicIndex_spec
#print axioms ArithCoh.Faltings.Calculus.integralSectionDyadicIndex_eq_iff
#print axioms ArithCoh.Faltings.Calculus.integralSectionDyadicSigmaEquiv
#print axioms ArithCoh.Faltings.Calculus.nonzero_integral_sections_tsum_eq_dyadic_shells
