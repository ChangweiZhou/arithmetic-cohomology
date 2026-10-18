import RequestProject.Archimedean.ThetaFamily.LocalAbelDiskCover

set_option pp.proofs true
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

open ArithCoh.Archimedean.ThetaFamily

#print AbelChartDisk
#check @AbelChartDisk.domain
#check @AbelChartDisk.isOpen_domain
#check @exists_abelChartDisk_at
#check @exists_abelPathSubdivision

#print axioms AbelChartDisk.domain
#print axioms AbelChartDisk.isOpen_domain
#print axioms exists_abelChartDisk_at
#print axioms exists_abelPathSubdivision
