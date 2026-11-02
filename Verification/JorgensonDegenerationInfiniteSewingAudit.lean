import RequestProject.Jorgenson.Degeneration.AtlasMetricReindex
import RequestProject.Jorgenson.Degeneration.PlumbingFiniteAtlas
import RequestProject.Jorgenson.Degeneration.FayCoefficientOperator
import RequestProject.Jorgenson.Degeneration.FaySewingInverse
import RequestProject.Jorgenson.Degeneration.FayCauchyCoefficients
import RequestProject.Jorgenson.Degeneration.FaySewingFamily
import RequestProject.Jorgenson.Degeneration.FayCoefficientFunctions

#print axioms ArithCoh.Jorgenson.Degeneration.Conformal.AtlasMetric.reindex
#print axioms ArithCoh.Jorgenson.Degeneration.Conformal.AtlasMetric.reindex_weight
#print axioms ArithCoh.Jorgenson.Degeneration.Conformal.AtlasMetric.reindex_speed
#print axioms ArithCoh.Jorgenson.Degeneration.Plumbing.finiteMetricIndex
#print axioms ArithCoh.Jorgenson.Degeneration.Plumbing.finitePlumbingChart
#print axioms ArithCoh.Jorgenson.Degeneration.Plumbing.finitePlumbing_cover
#print axioms ArithCoh.Jorgenson.Degeneration.Plumbing.finitePlumbingAtlas
#print axioms ArithCoh.Jorgenson.Degeneration.Plumbing.finitePlumbingMetric
#print axioms ArithCoh.Jorgenson.Degeneration.Plumbing.finitePlumbingMetric_neck_weight
#print axioms ArithCoh.Jorgenson.Degeneration.Plumbing.finitePlumbingMetric_exterior_weight
#print axioms ArithCoh.Jorgenson.Degeneration.Plumbing.finitePlumbingChart_core
#print axioms ArithCoh.Jorgenson.Degeneration.Plumbing.finitePlumbingMetric_core_geodesic
#print axioms ArithCoh.Jorgenson.Degeneration.Fay.CoeffIndex
#print axioms ArithCoh.Jorgenson.Degeneration.Fay.CoeffSpace
#print axioms ArithCoh.Jorgenson.Degeneration.Fay.CoeffOperator
#print axioms ArithCoh.Jorgenson.Degeneration.Fay.KernelColumns
#print axioms ArithCoh.Jorgenson.Degeneration.Fay.KernelColumns.mk
#print axioms ArithCoh.Jorgenson.Degeneration.Fay.KernelColumns.column
#print axioms ArithCoh.Jorgenson.Degeneration.Fay.KernelColumns.column_norm
#print axioms ArithCoh.Jorgenson.Degeneration.Fay.KernelColumns.rank
#print axioms ArithCoh.Jorgenson.Degeneration.Fay.KernelColumns.rank_norm
#print axioms ArithCoh.Jorgenson.Degeneration.Fay.KernelColumns.mode
#print axioms ArithCoh.Jorgenson.Degeneration.Fay.KernelColumns.mode_apply
#print axioms ArithCoh.Jorgenson.Degeneration.Fay.KernelColumns.mode_norm
#print axioms ArithCoh.Jorgenson.Degeneration.Fay.KernelColumns.term
#print axioms ArithCoh.Jorgenson.Degeneration.Fay.KernelColumns.term_norm
#print axioms ArithCoh.Jorgenson.Degeneration.Fay.KernelColumns.term_summable
#print axioms ArithCoh.Jorgenson.Degeneration.Fay.KernelColumns.sewingOperator
#print axioms ArithCoh.Jorgenson.Degeneration.Fay.KernelColumns.sewingOperator_norm
#print axioms ArithCoh.Jorgenson.Degeneration.Fay.KernelColumns.sewingOperator_apply
#print axioms ArithCoh.Jorgenson.Degeneration.Fay.KernelColumns.sewingOperator_zero
#print axioms ArithCoh.Jorgenson.Degeneration.Fay.KernelColumns.admissible
#print axioms ArithCoh.Jorgenson.Degeneration.Fay.KernelColumns.operator_norm_linear
#print axioms ArithCoh.Jorgenson.Degeneration.Fay.KernelColumns.operator_norm_half
#print axioms ArithCoh.Jorgenson.Degeneration.Fay.KernelColumns.solution
#print axioms ArithCoh.Jorgenson.Degeneration.Fay.KernelColumns.solution_equation
#print axioms ArithCoh.Jorgenson.Degeneration.Fay.KernelColumns.solution_unique
#print axioms ArithCoh.Jorgenson.Degeneration.Fay.KernelColumns.solution_norm
#print axioms ArithCoh.Jorgenson.Degeneration.Fay.KernelColumns.solution_error
#print axioms ArithCoh.Jorgenson.Degeneration.Fay.KernelColumns.eventually_admissible
#print axioms ArithCoh.Jorgenson.Degeneration.Fay.circleCoefficient
#print axioms ArithCoh.Jorgenson.Degeneration.Fay.circleCoefficient_norm
#print axioms ArithCoh.Jorgenson.Degeneration.Fay.fixedKernelCoefficient
#print axioms ArithCoh.Jorgenson.Degeneration.Fay.fixedKernelCoefficient_norm
#print axioms ArithCoh.Jorgenson.Degeneration.Fay.KernelColumns.ofCauchyKernel
#print axioms ArithCoh.Jorgenson.Degeneration.Fay.exists_fixedKernel_bound
#print axioms ArithCoh.Jorgenson.Degeneration.Fay.KernelColumns.solvedCoefficients
#print axioms ArithCoh.Jorgenson.Degeneration.Fay.KernelColumns.solvedCoefficients_error
#print axioms ArithCoh.Jorgenson.Degeneration.Fay.KernelColumns.solvedCoefficients_equation
#print axioms ArithCoh.Jorgenson.Degeneration.Fay.KernelColumns.solvedCoefficients_coordinate_equation
#print axioms ArithCoh.Jorgenson.Degeneration.Fay.KernelColumns.solvedCoefficients_tendsto
#print axioms ArithCoh.Jorgenson.Degeneration.Fay.KernelColumns.eventually_solved
#print axioms ArithCoh.Jorgenson.Degeneration.Fay.coefficientSeries
#print axioms ArithCoh.Jorgenson.Degeneration.Fay.coefficientFunction
#print axioms ArithCoh.Jorgenson.Degeneration.Fay.coefficientSeries_radius
#print axioms ArithCoh.Jorgenson.Degeneration.Fay.coefficientFunction_eq_tsum
#print axioms ArithCoh.Jorgenson.Degeneration.Fay.coefficientFunction_holomorphic
#print axioms ArithCoh.Jorgenson.Degeneration.Fay.coefficientFunction_summable
#print axioms ArithCoh.Jorgenson.Degeneration.Fay.coefficientFunction_norm
#print axioms ArithCoh.Jorgenson.Degeneration.Fay.coefficientFunction_sub
#print axioms ArithCoh.Jorgenson.Degeneration.Fay.sewnFunction_error
#print axioms ArithCoh.Jorgenson.Degeneration.Fay.sewnFunction_uniform_error
