module

public import RequestProject.Faltings.Calculus.DivisorZetaIdealClassArithmeticScaling

@[expose] public section

/-!
Faltings 1984 reverse Z07, number-field ideal-class arithmetic model.

The decisive producers ALREADY in pinned Mathlib are:
* NumberField.Ideal.tendsto_norm_le_and_mk_eq_div_atTop,
  classwise lattice/Dirichlet-fundamental-cone norm counting;
* LSeries_tendsto_sub_mul_nhds_one_of_tendsto_sum_div_and_nonneg,
  actual nonnegative Dirichlet-series positive residue;
* NumberField.mixedEmbedding.fundamentalCone.exists_unit_smul_mem,
  the K-unit fundamental-cone reduction modulo torsion;
* NumberField.mixedEmbedding.fundamentalCone.volume_normLeOne,
  positive finite fundamental cone norm-ball volume.

General full Euclidean lattice Poisson summation is ALREADY proved
in RequestProject/Lattice/Poisson.lean on both main and Faltings;
we deliberately do NOT import/rebuild it in this focused check.

The new two modules use those actual number-field results to derive:
(1) coefficient counts and positive ideal-class zeta residue at 1
    for EVERY class C and EVERY number field K;
(2) the source arithmetic degree variable r>0 and exact residue
    1/r times the original class constant at s=1/r.

This is **not** the higher-rank projective-curve H0/Green quotient.
In particular no result here proves Faltings's general Z07,
meromorphic continuation, original L²-to-Green norm equality,
or true effective-Cartier-divisor/unit-orbit identification.

UNEXECUTED pending pinned Lean toolchain. Do single-file checks,
not a full root import or Actions run.
-/

#check NumberField.Ideal.tendsto_norm_le_and_mk_eq_div_atTop
#check LSeries_tendsto_sub_mul_nhds_one_of_tendsto_sum_div_and_nonneg
#check NumberField.mixedEmbedding.fundamentalCone.exists_unit_smul_mem
#check NumberField.mixedEmbedding.fundamentalCone.volume_normLeOne
#check NumberField.mixedEmbedding.fundamentalCone.idealSetEquivNorm

#print axioms ArithCoh.Faltings.Calculus.idealClassNormCount_sum_eq_bound
#print axioms ArithCoh.Faltings.Calculus.idealClassResidue_pos
#print axioms ArithCoh.Faltings.Calculus.idealClassDirichletZeta_positive_residue
#print axioms ArithCoh.Faltings.Calculus.idealClassZeta_arithmetic_degree_positive_residue
