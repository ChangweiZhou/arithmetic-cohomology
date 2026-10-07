import RequestProject.Archimedean.ChartRegularCurrent
import RequestProject.Archimedean.ChartExteriorDerivative

/-! Exact local chart declarations and named axiom closures.
No global or graded-complex construction is asserted. -/

#check @ArithCoh.Archimedean.fixedFDerivLM
#check @ArithCoh.Archimedean.seminorm_fixedFDerivLM_le
#check @ArithCoh.Archimedean.fixedFDerivCLM
#check @ArithCoh.Archimedean.testFDerivCLM
#check @ArithCoh.Archimedean.chartTestContinuousSMul
#check @ArithCoh.Archimedean.localDbar
#check @ArithCoh.Archimedean.chartDbar
#check @ArithCoh.Archimedean.chartDbar_support
#check @ArithCoh.Archimedean.localDbar_id
#check @ArithCoh.Archimedean.localDbar_conj
#check @ArithCoh.Archimedean.chartCurrentDbar
#check @ArithCoh.Archimedean.chartCurrentDbar_transpose
#check @ArithCoh.Archimedean.chartPairing_continuous_test
#check @ArithCoh.Archimedean.chartPairing_continuous_current
#check @ArithCoh.Archimedean.wedgeOne
#check @ArithCoh.Archimedean.dbarz_wedge_dz_orientation
#check @ArithCoh.Archimedean.dz_wedge_dbarz_orientation
#check @ArithCoh.Archimedean.form01_antilinear
#check @ArithCoh.Archimedean.form10_complex_linear
#check @ArithCoh.Archimedean.complementary_wedge_coefficient
#check @ArithCoh.Archimedean.form01_wedge_form01
#check @ArithCoh.Archimedean.localDbar_squared
#check @ArithCoh.Archimedean.localDbarComplementary_coefficient
#check @ArithCoh.Archimedean.test_directional_integration_by_parts
#check @ArithCoh.Archimedean.test_localDbar_integration_by_parts
#check @ArithCoh.Archimedean.chartIntegrationPair_eq_wedge
#check @ArithCoh.Archimedean.chartIntegrationPair_stokes
#check @ArithCoh.Archimedean.boundedRegularPairCLM
#check @ArithCoh.Archimedean.chartRegularCurrent
#check @ArithCoh.Archimedean.chartCurrentDbar_regular
#check @ArithCoh.Archimedean.chartIntegrationPair_continuous_left
#check @ArithCoh.Archimedean.chartIntegrationPair_continuous_right

#print axioms ArithCoh.Archimedean.fixedFDerivLM
#print axioms ArithCoh.Archimedean.seminorm_fixedFDerivLM_le
#print axioms ArithCoh.Archimedean.fixedFDerivCLM
#print axioms ArithCoh.Archimedean.testFDerivCLM
#print axioms ArithCoh.Archimedean.chartTestContinuousSMul
#print axioms ArithCoh.Archimedean.localDbar
#print axioms ArithCoh.Archimedean.chartDbar
#print axioms ArithCoh.Archimedean.chartDbar_support
#print axioms ArithCoh.Archimedean.localDbar_id
#print axioms ArithCoh.Archimedean.localDbar_conj
#print axioms ArithCoh.Archimedean.chartCurrentDbar
#print axioms ArithCoh.Archimedean.chartCurrentDbar_transpose
#print axioms ArithCoh.Archimedean.chartPairing_continuous_test
#print axioms ArithCoh.Archimedean.chartPairing_continuous_current
#print axioms ArithCoh.Archimedean.wedgeOne
#print axioms ArithCoh.Archimedean.dbarz_wedge_dz_orientation
#print axioms ArithCoh.Archimedean.dz_wedge_dbarz_orientation
#print axioms ArithCoh.Archimedean.form01_antilinear
#print axioms ArithCoh.Archimedean.form10_complex_linear
#print axioms ArithCoh.Archimedean.complementary_wedge_coefficient
#print axioms ArithCoh.Archimedean.form01_wedge_form01
#print axioms ArithCoh.Archimedean.localDbar_squared
#print axioms ArithCoh.Archimedean.localDbarComplementary_coefficient
#print axioms ArithCoh.Archimedean.test_directional_integration_by_parts
#print axioms ArithCoh.Archimedean.test_localDbar_integration_by_parts
#print axioms ArithCoh.Archimedean.chartIntegrationPair_eq_wedge
#print axioms ArithCoh.Archimedean.chartIntegrationPair_stokes
#print axioms ArithCoh.Archimedean.boundedRegularPairCLM
#print axioms ArithCoh.Archimedean.chartRegularCurrent
#print axioms ArithCoh.Archimedean.chartCurrentDbar_regular
#print axioms ArithCoh.Archimedean.chartIntegrationPair_continuous_left
#print axioms ArithCoh.Archimedean.chartIntegrationPair_continuous_right

#check @ArithCoh.Archimedean.wedgeOne_eq_dbarCoefficient
#check @ArithCoh.Archimedean.extDeriv_form10_eq_wedge
#check @ArithCoh.Archimedean.extDeriv_form10_eq_localDbarComplementary
#check @ArithCoh.Archimedean.extDeriv_form10_orientedCoefficient

#print axioms ArithCoh.Archimedean.wedgeOne_eq_dbarCoefficient
#print axioms ArithCoh.Archimedean.extDeriv_form10_eq_wedge
#print axioms ArithCoh.Archimedean.extDeriv_form10_eq_localDbarComplementary
#print axioms ArithCoh.Archimedean.extDeriv_form10_orientedCoefficient
