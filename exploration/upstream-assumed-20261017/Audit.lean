import MochizukiFinalStep
import UpstreamInsufficiency
import ConditionalAudit
import MochizukiTriangles

/-!
Uncompiled draft; these audit commands have not been run. See `RESULT.txt`.

Audit of the final deduction with upstream statements explicitly assumed.
An axiom audit checks these conditional results; it does not discharge the
realization, output-bound or native-pilot compatibility hypotheses.
-/

#check Iut.MochizukiFinalStep.UpstreamData.variant_of_upstream
#check Iut.MochizukiFinalStep.classicalABC_of_upstream
#check Iut.MochizukiFinalStep.exists_upstreamData_iff_variant
#check Iut.UpstreamAssumed.not_forall_package_scalarComparison
#check Iut.MochizukiFinalStep.classicalABC_of_triangles
#check Iut.classicalABC_of_variant
#print Iut.ClassicalABC

#print axioms Iut.MochizukiFinalStep.UpstreamData.exists_q_output
#print axioms Iut.MochizukiFinalStep.UpstreamData.variant_of_upstream
#print axioms Iut.MochizukiFinalStep.cor312VariantHolds_of_upstream
#print axioms Iut.MochizukiFinalStep.classicalABC_of_upstream
#print axioms Iut.MochizukiFinalStep.exists_upstreamData_iff_variant
#print axioms Iut.UpstreamAssumed.scalarCounterpackage
#print axioms Iut.UpstreamAssumed.scalarCounterpackage_not_comparison
#print axioms Iut.UpstreamAssumed.exists_package_not_scalarComparison
#print axioms Iut.UpstreamAssumed.not_forall_package_scalarComparison
#print axioms Iut.UpstreamAssumed.scalarCounterpackage_not_xi
#print axioms Iut.MochizukiFinalStep.TriangleData.hdd_at_rich
#print axioms Iut.MochizukiFinalStep.TriangleData.hdd_eq_comp
#print axioms Iut.MochizukiFinalStep.TriangleData.realizationSoundness_of_triangles
#print axioms Iut.MochizukiFinalStep.TriangleData.sheCorrect_of_endpoint
#print axioms Iut.MochizukiFinalStep.TriangleData.variant_of_triangles
#print axioms Iut.MochizukiFinalStep.classicalABC_of_triangles
#print axioms Iut.classicalABC_of_variant
