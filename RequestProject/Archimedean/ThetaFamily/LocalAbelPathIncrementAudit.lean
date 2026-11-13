import RequestProject.Archimedean.ThetaFamily.LocalAbelPathIncrement

set_option pp.proofs true
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

open ArithCoh.Archimedean.ThetaFamily

#check @localAbelChartDisk
#check @localAbelChartDisk_isOpen
#check @localAbelChartIncrement
#check @localAbelChartIncrement_eq_of_path

#print axioms localAbelChartDisk
#print axioms localAbelChartDisk_isOpen
#print axioms localAbelChartIncrement
#print axioms localAbelChartIncrement_eq_of_path
