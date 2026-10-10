import RequestProject.Faltings

/-!
# Lean kernel receipts for the independent two-paper Faltings slice

Execute with:
  lake build RequestProject.Faltings
  lake env lean RequestProject/Faltings/Audit.lean

This file has not been executed in the source-writing environment.
Print the accepted axioms, do not assume that any output already exists.
-/

#print axioms ArithCoh.Faltings.verticalIntersection_nonpos
#print axioms ArithCoh.Faltings.verticalIntersection_eq_zero_iff
#print axioms ArithCoh.Faltings.verticalIntersection_eq_zero_iff_constant
#print axioms ArithCoh.Faltings.Degeneration.poisson_unique_of_mean_zero
#print axioms ArithCoh.Faltings.Degeneration.graphGreen_diagonal_nonpos
#print axioms ArithCoh.Faltings.Degeneration.graphGreen_symmetric
#print axioms ArithCoh.Faltings.Arithmetic.componentIntersection_eq_neg_difference
#print axioms ArithCoh.Faltings.Arithmetic.componentIntersection_nonpos
#print axioms ArithCoh.Faltings.Arithmetic.intersection_square_zero_implies_edge_constant
#print axioms ArithCoh.Faltings.Arithmetic.componentIntersection_zero_iff_fibre
#print axioms ArithCoh.Faltings.Calculus.fibreIntersection_weighted_difference_formula
#print axioms ArithCoh.Faltings.Calculus.fibreIntersection_nonpos
#print axioms ArithCoh.Faltings.Calculus.fibreIntersection_zero_iff_multiple_of_full_fibre
#print axioms ArithCoh.Faltings.Calculus.formalArakelov_decompose
#print axioms ArithCoh.Faltings.Calculus.formalArakelov_finite_eq_infinite_iff
#print axioms ArithCoh.Faltings.Calculus.infiniteFibre_at_self
#print axioms ArithCoh.Faltings.Degeneration.unit_poisson_current_abs_le_one
#print axioms ArithCoh.Faltings.Degeneration.projectionBasisFlow_divergence_zero
#print axioms ArithCoh.Faltings.Degeneration.projectionBasisFlow_orthogonal
#print axioms ArithCoh.Faltings.Degeneration.projectionBasisFlow_abs_le_two
#print axioms ArithCoh.Faltings.Degeneration.weightedCycleOperator_divergence_zero
#print axioms ArithCoh.Faltings.Degeneration.weightedCycleOperator_residual_orthogonal
#print axioms ArithCoh.Faltings.Degeneration.weightedCycleOperator_fix_cycle
#print axioms ArithCoh.Faltings.Degeneration.weightedCycleOperator_idempotent
#print axioms ArithCoh.Faltings.Degeneration.weightedCycleOperator_abs_le
#print axioms ArithCoh.Faltings.Degeneration.weightedCycleOperator_add
#print axioms ArithCoh.Faltings.Degeneration.weightedCycleOperator_smul
#print axioms ArithCoh.Faltings.Degeneration.weightedCycleOperator_range_iff_cycle
#print axioms ArithCoh.Faltings.Degeneration.finiteLaplacian_total_zero
#print axioms ArithCoh.Faltings.Degeneration.pinnedLaplacianLinear_injective
#print axioms ArithCoh.Faltings.Degeneration.finiteUnitPoissonPotential_poisson
#print axioms ArithCoh.Faltings.Degeneration.connectedWeightedCycleLinear_range_iff
#print axioms ArithCoh.Faltings.Degeneration.connectedWeightedCycleLinear_idempotent
#print axioms ArithCoh.Faltings.Degeneration.connectedWeightedCycleLinear_abs_le
#print axioms ArithCoh.Faltings.Degeneration.finitePoisson_same_current
#print axioms ArithCoh.Faltings.Degeneration.finiteUnitPoissonPotential_current_anchor_independent
#print axioms ArithCoh.Faltings.Degeneration.connectedWeightedCycleLinear_anchor_independent
#print axioms ArithCoh.Faltings.Degenerating.Bridge.loopNodePrincipal_agrees_oneLoopDeltaModel
#print axioms ArithCoh.Faltings.rrQuadratic_add
#print axioms ArithCoh.Faltings.rrQuadratic_vertical_step
#print axioms ArithCoh.Faltings.rrQuadratic_serre_symmetry
#print axioms ArithCoh.Faltings.Arithmetic.insertion_order_independent
#print axioms ArithCoh.Faltings.Calculus.reducedGreenLogMetric_insert
#print axioms ArithCoh.Faltings.Calculus.exists_reducedGreenInsertionPrimitive
#print axioms ArithCoh.Faltings.Calculus.reducedGreenInsertionPrimitive_unique
#print axioms ArithCoh.Faltings.Calculus.greenSymmetry_necessary_for_insertionPrimitive
#print axioms ArithCoh.Faltings.Calculus.reducedGreenNormScale_pos
#print axioms ArithCoh.Faltings.Calculus.reducedGreenNormScale_insert
#print axioms ArithCoh.Faltings.Calculus.reducedGreenProductScale_pos
#print axioms ArithCoh.Faltings.Calculus.greenPointFibreProduct_pos
#print axioms ArithCoh.Faltings.Calculus.reducedGreenProductScale_insert
#print axioms ArithCoh.Faltings.Calculus.reducedGreenProductScale_unique
#print axioms ArithCoh.Faltings.Calculus.reducedGreenProductScale_pair
#print axioms ArithCoh.Faltings.Degeneration.cycleMean_orthogonal
#print axioms ArithCoh.Faltings.Degeneration.cycleMean_abs_le
#print axioms ArithCoh.Faltings.Degeneration.cycleMean_unique
#print axioms ArithCoh.Faltings.Degeneration.subdivisionBump_poisson
#print axioms ArithCoh.Faltings.Degeneration.subdivisionBump_energy
#print axioms ArithCoh.Faltings.Degeneration.subdivisionCorrected_middle_poisson
#print axioms ArithCoh.Faltings.Degeneration.integral_annularTent
#print axioms ArithCoh.Faltings.Degeneration.integral_integral_annularTent
#print axioms ArithCoh.Faltings.Degeneration.twoVertexGreen_poisson
#print axioms ArithCoh.Faltings.Degeneration.twoVertexGreen_mean_zero
#print axioms ArithCoh.Faltings.Degeneration.printed_negative_offdiag_incompatible
#print axioms ArithCoh.Faltings.Degeneration.twoVertexDeltaExpression_eq
#print axioms ArithCoh.Faltings.Degeneration.oneLoopDeltaLinear_eq
