import RequestProject.SerreLambda.RegularSequenceAllCodimensions
import RequestProject.SerreLambda.QuotientExtScalars

/-! Focused audit of actual local Ext computation, including codimension zero,
and genuine quotient scalars. The uncompiled conormal comparison is excluded.
Equation-change naturality, geometric trace, and global duality are outside this audit. -/

#print axioms ArithCoh.SerreLambda.equationHom_coprod_cycle_iff
#print axioms ArithCoh.SerreLambda.equationHom_zero_cycle
#print axioms ArithCoh.SerreLambda.equationHom_exact_below_top
#print axioms ArithCoh.SerreLambda.equationTopSyzygyHomEquiv
#print axioms ArithCoh.SerreLambda.equationTopExtMap
#print axioms ArithCoh.SerreLambda.equationTopExtMap_surjective
#print axioms ArithCoh.SerreLambda.equationTopExtMap_eq_zero_iff
#print axioms ArithCoh.SerreLambda.equationTopExtMap_ker
#print axioms ArithCoh.SerreLambda.equationTopHomExtEquiv
#print axioms ArithCoh.SerreLambda.equationTopHomExtEquiv_mk
#print axioms ArithCoh.SerreLambda.equationTopExtQuotientEquiv
#print axioms ArithCoh.SerreLambda.equationTopExtQuotientEquiv_map
#print axioms ArithCoh.SerreLambda.equationTopExtGenerator
#print axioms ArithCoh.SerreLambda.equationTopExtGenerator_normalization
#print axioms ArithCoh.SerreLambda.equationResolutionProjection_inclusion
#print axioms ArithCoh.SerreLambda.equationResolutionProjection_differential
#print axioms ArithCoh.SerreLambda.equationExt_zero_degree
#print axioms ArithCoh.SerreLambda.equationExt_positive_below_top
#print axioms ArithCoh.SerreLambda.equationExt_below_top
#print axioms ArithCoh.SerreLambda.equationExt_above_top
#print axioms ArithCoh.SerreLambda.equationExt_eq_zero_of_ne_top
#print axioms ArithCoh.SerreLambda.zeroEquationIdeal_eq_bot
#print axioms ArithCoh.SerreLambda.zeroEquationQuotientEquiv
#print axioms ArithCoh.SerreLambda.zeroEquationQuotientEquiv_mk
#print axioms ArithCoh.SerreLambda.zeroEquationQuotientEquiv_one
#print axioms ArithCoh.SerreLambda.zeroEquationQuotientEquiv_symm_one
#print axioms ArithCoh.SerreLambda.equationZeroExtScalarEquiv
#print axioms ArithCoh.SerreLambda.equationZeroExtScalarEquiv_mk
#print axioms ArithCoh.SerreLambda.equationZeroExtQuotientEquiv
#print axioms ArithCoh.SerreLambda.equationZeroExtGenerator
#print axioms ArithCoh.SerreLambda.equationZeroExtGenerator_normalization
#print axioms ArithCoh.SerreLambda.equationExtTopQuotientEquiv
#print axioms ArithCoh.SerreLambda.equationExtTopGenerator
#print axioms ArithCoh.SerreLambda.equationExtTopGenerator_normalization
#print axioms ArithCoh.SerreLambda.weaklyRegular_topExtQuotientEquiv
#print axioms ArithCoh.SerreLambda.weaklyRegular_ext_eq_zero_of_ne_length
#print axioms ArithCoh.SerreLambda.quotientExt_smul_eq_zero_of_mem
#print axioms ArithCoh.SerreLambda.quotientExt_isTorsionByIdeal
#print axioms ArithCoh.SerreLambda.quotientExtModule
#print axioms ArithCoh.SerreLambda.quotientExt_mk_smul
#print axioms ArithCoh.SerreLambda.quotientExt_isScalarTower
