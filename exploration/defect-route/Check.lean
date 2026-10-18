import AbcReduction
import NativeRegionDiagnostic

/-!
# Trust check for the controlled-defect experiment

These commands expose the final conditional theorem's type and the axioms used
by the new algebra, arithmetic reduction, and native-region diagnostic. The
uniform comparison and the native-volume identity remain explicit hypotheses.
This file is not imported by the project's original root modules.
-/

#check Iut.DefectRoute.classicalABC_of_uniformSelectedComparison_genuine

#print axioms Iut.DefectRoute.assembly_height_with_error
#print axioms Iut.Theorem110Invariants.local_rhs_le_arithmeticEnvelope
#print axioms Iut.Theorem110Invariants.theorem110_of_arithmeticComparison
#print axioms Iut.DefectRoute.classicalABC_of_uniformSelectedComparison_genuine
#print axioms Iut.DefectRoute.native_region_linear_cap
