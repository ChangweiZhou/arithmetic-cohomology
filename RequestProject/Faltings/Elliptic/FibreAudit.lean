import RequestProject.Faltings.Elliptic.FibreGreenChartLaplacian
import RequestProject.Faltings.Elliptic.FibreTorusMeasure
import RequestProject.Faltings.Elliptic.FibreTorusGreen

/-! Axiom audit for the fibre-side E03 identification (items 3 and 6, M20b/M20d).
Not a `module`: `#print axioms` is not allowed in module files. -/

open ArithCoh.Faltings.Elliptic

#print axioms faltingsElliptic_fibrePotential_chart_laplacian
#print axioms faltingsEllipticFundDomain_exists
#print axioms faltingsEllipticFundDomain_unique
#print axioms faltingsEllipticFundDomain_volume
#print axioms FaltingsEllipticFibreUniformization.lintegral_areaMeasure
#print axioms FaltingsEllipticFibreUniformization.areaMeasure_eq
#print axioms FaltingsEllipticFibreUniformization.area_eq
#print axioms FaltingsEllipticFibreUniformization.integral_areaMeasure
#print axioms FaltingsEllipticFibreUniformization.greenReg
#print axioms FaltingsEllipticFibreUniformization.greenSing
#print axioms FaltingsEllipticFibreUniformization.greenMean
#print axioms FaltingsEllipticFibreUniformization.green_eq
