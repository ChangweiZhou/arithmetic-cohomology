import RequestProject.TwistGeneration.FiniteDenominatorGluingCore
import RequestProject.TwistGeneration.ProjectiveDenominatorsCore
import RequestProject.TwistGeneration.CanonicalTwistMapCore
import RequestProject.TwistGeneration.ProjectiveTwistExtensionCore

set_option pp.proofs true
set_option pp.proofs.threshold 1000000
set_option pp.deepTerms true
set_option pp.maxSteps 1000000
set_option pp.universes true
set_option pp.fullNames true

#check @ArithCoh.TwistGeneration.resR
#print axioms ArithCoh.TwistGeneration.resR
#check @ArithCoh.TwistGeneration.resR_resR
#print axioms ArithCoh.TwistGeneration.resR_resR
#check @ArithCoh.TwistGeneration.resM
#print axioms ArithCoh.TwistGeneration.resM
#check @ArithCoh.TwistGeneration.resM_refl
#print axioms ArithCoh.TwistGeneration.resM_refl
#check @ArithCoh.TwistGeneration.resM_resM
#print axioms ArithCoh.TwistGeneration.resM_resM
#check @ArithCoh.TwistGeneration.resM_smul
#print axioms ArithCoh.TwistGeneration.resM_smul
#check @ArithCoh.TwistGeneration.resM_zero
#print axioms ArithCoh.TwistGeneration.resM_zero
#check @ArithCoh.TwistGeneration.resM_sub
#print axioms ArithCoh.TwistGeneration.resM_sub
#check @ArithCoh.TwistGeneration.finite_denominator_gluing
#print axioms ArithCoh.TwistGeneration.finite_denominator_gluing
#check @ArithCoh.TwistGeneration.resR_eq_resO
#print axioms ArithCoh.TwistGeneration.resR_eq_resO
#check @ArithCoh.TwistGeneration.projective_exists_twisted_coefficients
#print axioms ArithCoh.TwistGeneration.projective_exists_twisted_coefficients
#check @ArithCoh.TwistGeneration.projective_twisted_coefficients_raise
#print axioms ArithCoh.TwistGeneration.projective_twisted_coefficients_raise
#check @ArithCoh.TwistGeneration.projective_exists_eventually_twisted_coefficients
#print axioms ArithCoh.TwistGeneration.projective_exists_eventually_twisted_coefficients
#check @ArithCoh.Projective.twistCoefficient_dual_compatible
#print axioms ArithCoh.Projective.twistCoefficient_dual_compatible
#check @ArithCoh.Projective.twistMapOfCompatible
#print axioms ArithCoh.Projective.twistMapOfCompatible
#check @ArithCoh.Projective.twistMapOfCompatible_app_frame
#print axioms ArithCoh.Projective.twistMapOfCompatible_app_frame
#check @ArithCoh.Projective.twistMapOfCompatible_app_on_chart
#print axioms ArithCoh.Projective.twistMapOfCompatible_app_on_chart
#check @ArithCoh.TwistGeneration.projective_exists_twist_map
#print axioms ArithCoh.TwistGeneration.projective_exists_twist_map
#check @ArithCoh.TwistGeneration.projective_exists_eventually_twist_map
#print axioms ArithCoh.TwistGeneration.projective_exists_eventually_twist_map
