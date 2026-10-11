import RequestProject.Archimedean.ComplexFibreAreaScalingLaplacianEigen

/-!
Original unbounded T* T eigenvalue law: the actual area-scaling unitary takes
lam-eigenvectors into (lam/c)-eigenvectors with exact operator domains. No
supplied spectral scaling or named Quillen metric assumption is used here.
This isolated branch builds on the accepted main adjoint-transport proofs.
-/

#check @ArithCoh.Archimedean.complexFibreAreaScaleAlpha_mul_self
#check @ArithCoh.Archimedean.complexFibreIntegratedWeakLaplacianEigen_areaScale_forward

#print axioms ArithCoh.Archimedean.complexFibreAreaScaleAlpha_mul_self
#print axioms ArithCoh.Archimedean.complexFibreIntegratedWeakLaplacianEigen_areaScale_forward
