import RequestProject.Archimedean.ComplexFibreAreaScalingAdjointForward

/-!
M2 original closed Dolbeault adjoint scaling: uses the actual scaled
graph and Hilbert adjoint, not a supplied equality between spectra.
The reverse adjoint comparison and full T*T eigenvalue law remain open.
-/

#check @ArithCoh.Archimedean.complexFibreAreaScaleAlpha_star
#check @ArithCoh.Archimedean.complexFibreAreaScale_closedDbar_on_invUnitary
#check @ArithCoh.Archimedean.complexFibreIntegratedDbarAdjoint_areaScale_forward

#print axioms ArithCoh.Archimedean.complexFibreAreaScaleAlpha_star
#print axioms ArithCoh.Archimedean.complexFibreAreaScale_closedDbar_on_invUnitary
#print axioms ArithCoh.Archimedean.complexFibreIntegratedDbarAdjoint_areaScale_forward

/-! Rerun after original domain-transport fixes and local Hilbert-unitary projection repairs. -/
