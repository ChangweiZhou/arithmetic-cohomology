import RequestProject.Faltings.Calculus.ForwardSpecStalkKernelBridge

/-!
# Narrow audit driver: affine Spec stalk kernel bridge

Source-only at creation. Must be executed with the pinned Lean 4.28
toolchain, after dependent forward modules elaborate. A committed
`#print axioms` line is NOT an axiom-freeness certificate by itself.

  timeout 280s lake env lean \
    RequestProject/Faltings/Calculus/ForwardSpecStalkKernelBridge.lean
  timeout 280s lake env lean \
    RequestProject/Faltings/Calculus/ForwardSpecStalkKernelBridgeAudit.lean
-/

#check ArithCoh.Faltings.Calculus.originalSurjectiveAffine_specStalkKernel
#check ArithCoh.Faltings.Calculus.originalAffineVerticalTensor_specStalkKernel

#print axioms ArithCoh.Faltings.Calculus.originalSurjectiveAffine_specStalkKernel
#print axioms ArithCoh.Faltings.Calculus.originalAffineVerticalTensor_specStalkKernel
