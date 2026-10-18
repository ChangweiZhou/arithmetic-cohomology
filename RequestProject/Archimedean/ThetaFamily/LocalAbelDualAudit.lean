import RequestProject.Archimedean.ThetaFamily.LocalAbelDualOverlap

set_option pp.proofs true
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

open ArithCoh.Archimedean.ThetaFamily

#check @holomorphicFormLocalPrimitive_add
#check @holomorphicFormLocalPrimitive_smul
#check @localAbelDualLift
#check @localAbelDualLift_apply
#check @localAbelDualLift_center
#check @localAbelDualLift_evaluation_analytic
#check @localAbelDualLift_overlap_vector
#check @localAbelDualLift_overlap_difference

#print axioms holomorphicFormLocalPrimitive_add
#print axioms holomorphicFormLocalPrimitive_smul
#print axioms localAbelDualLift
#print axioms localAbelDualLift_apply
#print axioms localAbelDualLift_center
#print axioms localAbelDualLift_evaluation_analytic
#print axioms localAbelDualLift_overlap_vector
#print axioms localAbelDualLift_overlap_difference
