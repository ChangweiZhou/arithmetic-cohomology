import RequestProject.Archimedean.ComplexFibreAreaScalingLaplacianEigen

/-!
Original domain-exact unbounded Dolbeault Laplacian eigenvalue scaling.
The implication is forward, with the real geometric c>0 area density,
not a free hscale premise on a set of eigenvalue labels.

Canonical resolvent index reindexing and Mellin/zeta determinant scaling
must still be constructed separately, using actual operator spectra.
-/

#check @ArithCoh.Archimedean.complexFibreAreaScaleAlpha_mul_self
#check @ArithCoh.Archimedean.complexFibreIntegratedWeakLaplacianEigen_areaScale_forward

#print axioms ArithCoh.Archimedean.complexFibreAreaScaleAlpha_mul_self
#print axioms ArithCoh.Archimedean.complexFibreIntegratedWeakLaplacianEigen_areaScale_forward

/-! CI iteration: all original adjoint transport producers compiled; fix the sole local-unitary projection error in the eigenvalue endpoint. -/
