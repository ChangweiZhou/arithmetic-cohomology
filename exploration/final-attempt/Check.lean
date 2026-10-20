import AuxiliaryGeometry
import CalibrationCost
import NumericalObstruction

/-!
Final audit. Standard-axiom checks verify the stated conditional theorem and
scalar lemmas. They do not establish the remaining comparison hypothesis.
-/

#check Iut.FinalAttempt.classicalABC_of_remainingComparison
#check Iut.DefectRoute.FinalAttempt.upper_certificate_does_not_supply_comparison

#print axioms Iut.FinalAttempt.classicalABC_of_remainingComparison
#print axioms Iut.DefectRoute.FinalAttempt.pilotGap_eq
#print axioms Iut.DefectRoute.FinalAttempt.calibration_consumes_height
#print axioms Iut.DefectRoute.FinalAttempt.larger_calibration_consumes_height
#print axioms Iut.DefectRoute.FinalAttempt.shifted_upper_has_no_gain
#print axioms Iut.DefectRoute.FinalAttempt.upper_certificate_does_not_supply_comparison
#print axioms Iut.DefectRoute.FinalAttempt.scalar_height_bound_fails
