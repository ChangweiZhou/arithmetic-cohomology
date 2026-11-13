import RequestProject.Faltings.Calculus.ForwardVerticalKernelInclusion

/-!
# Focused Faltings §2: vertical affine tensor / original stalk kernel audit
No root import, full build or GitHub Actions needed. This is only
an audit DRIVER: the pinned Lean compiler/kernel must still run.
-/

#check ArithCoh.Faltings.Calculus.ringHom_map_kernel_le_kernel_of_square
#check ArithCoh.Faltings.Calculus.originalHorizontalVertical_fibreSquare_comm
#check ArithCoh.Faltings.Calculus.originalHorizontalVertical_localVerticalImage_le_fibreKernel

#print axioms ArithCoh.Faltings.Calculus.ringHom_map_kernel_le_kernel_of_square
#print axioms ArithCoh.Faltings.Calculus.originalHorizontalVertical_fibreSquare_comm
#print axioms ArithCoh.Faltings.Calculus.originalHorizontalVertical_localVerticalImage_le_fibreKernel
