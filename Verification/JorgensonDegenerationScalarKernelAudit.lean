import RequestProject.Jorgenson.Degeneration.FayWeakHolomorphicCircle
import RequestProject.Jorgenson.Degeneration.FayCompactKernelFamily
import RequestProject.Jorgenson.Degeneration.FayScalarCircleFamily
import RequestProject.Jorgenson.Degeneration.FayScalarKernelDifferential
import RequestProject.Jorgenson.Degeneration.FayFixedSeedCoefficients
import RequestProject.Jorgenson.Degeneration.FayLocalizedScalarKernel
import RequestProject.Jorgenson.Degeneration.FayFixedScalarKernelData
import RequestProject.Jorgenson.Degeneration.FayScalarKernelConversion
import RequestProject.Jorgenson.Degeneration.FayScalarKernelPeriods

#print axioms ArithCoh.Jorgenson.Degeneration.Fay.circleIntegral_map
#print axioms ArithCoh.Jorgenson.Degeneration.Fay.boundedFamily_cauchy_formula
#print axioms ArithCoh.Jorgenson.Degeneration.Fay.boundedFamily_holomorphic_ball
#print axioms ArithCoh.Jorgenson.Degeneration.Fay.boundedFamily_holomorphic_open
#print axioms ArithCoh.Jorgenson.Degeneration.Fay.compactKernelFamily
#print axioms ArithCoh.Jorgenson.Degeneration.Fay.compactKernelFamily_apply
#print axioms ArithCoh.Jorgenson.Degeneration.Fay.compactKernelFamily_continuousOn
#print axioms ArithCoh.Jorgenson.Degeneration.Fay.compactKernelFamily_holomorphic
#print axioms ArithCoh.Jorgenson.Degeneration.Fay.precomposeBoundedCLM
#print axioms ArithCoh.Jorgenson.Degeneration.Fay.precomposeBoundedCLM_apply
#print axioms ArithCoh.Jorgenson.Degeneration.Fay.PoleCircle
#print axioms ArithCoh.Jorgenson.Degeneration.Fay.poleCircleCompactSpace
#print axioms ArithCoh.Jorgenson.Degeneration.Fay.poleAngle
#print axioms ArithCoh.Jorgenson.Degeneration.Fay.angularKernelFamily
#print axioms ArithCoh.Jorgenson.Degeneration.Fay.poleKernel_joint
#print axioms ArithCoh.Jorgenson.Degeneration.Fay.angularKernelFamily_apply
#print axioms ArithCoh.Jorgenson.Degeneration.Fay.angularKernelFamily_apply_of_continuousOn
#print axioms ArithCoh.Jorgenson.Degeneration.Fay.angularKernelFamily_continuousOn
#print axioms ArithCoh.Jorgenson.Degeneration.Fay.angularKernelFamily_holomorphic
#print axioms ArithCoh.Jorgenson.Degeneration.Fay.scalarKernelDifferential
#print axioms ArithCoh.Jorgenson.Degeneration.Fay.scalarKernelDifferential_coefficient
#print axioms ArithCoh.Jorgenson.Degeneration.Fay.exists_seed_bound
#print axioms ArithCoh.Jorgenson.Degeneration.Fay.fixedSeedBound
#print axioms ArithCoh.Jorgenson.Degeneration.Fay.fixedSeedBound_spec
#print axioms ArithCoh.Jorgenson.Degeneration.Fay.fixedSeedCoefficients
#print axioms ArithCoh.Jorgenson.Degeneration.Fay.fixedSeedCoefficients_apply
#print axioms ArithCoh.Jorgenson.Degeneration.Fay.fixedSeedCoefficients_norm
#print axioms ArithCoh.Jorgenson.Degeneration.Fay.localizedScalarKernel
#print axioms ArithCoh.Jorgenson.Degeneration.Fay.localizedScalarKernel_of_mem
#print axioms ArithCoh.Jorgenson.Degeneration.Fay.localizedScalarKernel_joint
#print axioms ArithCoh.Jorgenson.Degeneration.Fay.localizedScalarKernel_holomorphic
#print axioms ArithCoh.Jorgenson.Degeneration.Fay.localizedScalarKernel_sectionContinuous
#print axioms ArithCoh.Jorgenson.Degeneration.Fay.exists_localizedKernel_bound
#print axioms ArithCoh.Jorgenson.Degeneration.Fay.FixedScalarKernelData
#print axioms ArithCoh.Jorgenson.Degeneration.Fay.FixedScalarKernelData.mk
#print axioms ArithCoh.Jorgenson.Degeneration.Fay.FixedScalarKernelData.totalRegular
#print axioms ArithCoh.Jorgenson.Degeneration.Fay.FixedScalarKernelData.regular
#print axioms ArithCoh.Jorgenson.Degeneration.Fay.FixedScalarKernelData.kernel
#print axioms ArithCoh.Jorgenson.Degeneration.Fay.FixedScalarKernelData.regular_realization
#print axioms ArithCoh.Jorgenson.Degeneration.Fay.FixedScalarKernelData.regular_apply
#print axioms ArithCoh.Jorgenson.Degeneration.Fay.FixedScalarKernelData.kernel_apply
#print axioms ArithCoh.Jorgenson.Degeneration.Fay.FixedScalarKernelData.marked_point_target
#print axioms ArithCoh.Jorgenson.Degeneration.Fay.FixedScalarKernelData.kernelBound
#print axioms ArithCoh.Jorgenson.Degeneration.Fay.FixedScalarKernelData.kernelBound_spec
#print axioms ArithCoh.Jorgenson.Degeneration.Fay.FixedScalarKernelData.regular_holomorphic
#print axioms ArithCoh.Jorgenson.Degeneration.Fay.FixedScalarKernelData.toFixedKernelData
#print axioms ArithCoh.Jorgenson.Degeneration.Fay.FixedScalarKernelData.scalarKernelAt
#print axioms ArithCoh.Jorgenson.Degeneration.Fay.FixedScalarKernelData.kernel_chain_eval
#print axioms ArithCoh.Jorgenson.Degeneration.Fay.FixedScalarKernelData.kernel_chain_zero
#print axioms ArithCoh.Jorgenson.Degeneration.Fay.FixedScalarKernelData.global_chain_normalization
