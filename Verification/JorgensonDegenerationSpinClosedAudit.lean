import RequestProject.Jorgenson.Degeneration.SpinRadialTestSpace
import RequestProject.Jorgenson.Degeneration.SpinRadialTestAdjoint
import RequestProject.Jorgenson.Degeneration.SpinRadialTestFactor
import RequestProject.Jorgenson.Degeneration.SpinRadialClosedFactor
import RequestProject.Jorgenson.Degeneration.SpinRadialHilbertGraph
import RequestProject.Jorgenson.Degeneration.SpinRadialWeakResolvent
import RequestProject.Jorgenson.Degeneration.SpinRadialWeakAdjoint
import RequestProject.Jorgenson.Degeneration.SpinRadialTestLaplacian
import RequestProject.Jorgenson.Degeneration.SpinRadialBarrier

#print axioms ArithCoh.Jorgenson.Degeneration.Spin.RadialTest
#print axioms ArithCoh.Jorgenson.Degeneration.Spin.RadialL2
#print axioms ArithCoh.Jorgenson.Degeneration.Spin.testDeriv
#print axioms ArithCoh.Jorgenson.Degeneration.Spin.testDeriv_apply
#print axioms ArithCoh.Jorgenson.Degeneration.Spin.testDerivLinear
#print axioms ArithCoh.Jorgenson.Degeneration.Spin.test_memLp
#print axioms ArithCoh.Jorgenson.Degeneration.Spin.testL2
#print axioms ArithCoh.Jorgenson.Degeneration.Spin.coeFn_testL2
#print axioms ArithCoh.Jorgenson.Degeneration.Spin.testL2_add
#print axioms ArithCoh.Jorgenson.Degeneration.Spin.testL2_smul
#print axioms ArithCoh.Jorgenson.Degeneration.Spin.testL2Linear
#print axioms ArithCoh.Jorgenson.Degeneration.Spin.testL2_inner
#print axioms ArithCoh.Jorgenson.Degeneration.Spin.denseRange_testL2
#print axioms ArithCoh.Jorgenson.Degeneration.Spin.radialL2_eq_zero_of_test_inner
#print axioms ArithCoh.Jorgenson.Degeneration.Spin.testConj
#print axioms ArithCoh.Jorgenson.Degeneration.Spin.test_integrable_conj_mul
#print axioms ArithCoh.Jorgenson.Degeneration.Spin.test_deriv_pair
#print axioms ArithCoh.Jorgenson.Degeneration.Spin.testDeriv_formalAdjoint
#print axioms ArithCoh.Jorgenson.Degeneration.Spin.superpotential_contDiff
#print axioms ArithCoh.Jorgenson.Degeneration.Spin.testMultiplier
#print axioms ArithCoh.Jorgenson.Degeneration.Spin.testMultiplier_apply
#print axioms ArithCoh.Jorgenson.Degeneration.Spin.testFactor
#print axioms ArithCoh.Jorgenson.Degeneration.Spin.testAdjoint
#print axioms ArithCoh.Jorgenson.Degeneration.Spin.testFactor_apply
#print axioms ArithCoh.Jorgenson.Degeneration.Spin.testAdjoint_apply
#print axioms ArithCoh.Jorgenson.Degeneration.Spin.testMultiplier_pair
#print axioms ArithCoh.Jorgenson.Degeneration.Spin.testFactor_formalAdjoint
#print axioms ArithCoh.Jorgenson.Degeneration.Spin.factorTestGraph
#print axioms ArithCoh.Jorgenson.Degeneration.Spin.factorClosedGraph
#print axioms ArithCoh.Jorgenson.Degeneration.Spin.factorClosedGraph_weak_identity
#print axioms ArithCoh.Jorgenson.Degeneration.Spin.factorClosedGraph_zero
#print axioms ArithCoh.Jorgenson.Degeneration.Spin.closedFactor
#print axioms ArithCoh.Jorgenson.Degeneration.Spin.closedFactor_graph
#print axioms ArithCoh.Jorgenson.Degeneration.Spin.closedFactor_isClosed
#print axioms ArithCoh.Jorgenson.Degeneration.Spin.factorTestGraph_mem
#print axioms ArithCoh.Jorgenson.Degeneration.Spin.testL2_mem_closedFactorDomain
#print axioms ArithCoh.Jorgenson.Degeneration.Spin.closedFactor_denseDomain
#print axioms ArithCoh.Jorgenson.Degeneration.Spin.closedFactor_onTest
#print axioms ArithCoh.Jorgenson.Degeneration.Spin.closedFactor_adjoint_isClosed
#print axioms ArithCoh.Jorgenson.Degeneration.Spin.RadialGraphAmbient
#print axioms ArithCoh.Jorgenson.Degeneration.Spin.factorHilbertGraph
#print axioms ArithCoh.Jorgenson.Degeneration.Spin.factorHilbertGraph_isClosed
#print axioms ArithCoh.Jorgenson.Degeneration.Spin.graphInput
#print axioms ArithCoh.Jorgenson.Degeneration.Spin.graphDerivative
#print axioms ArithCoh.Jorgenson.Degeneration.Spin.graph_mem
#print axioms ArithCoh.Jorgenson.Degeneration.Spin.graphInput_injective
#print axioms ArithCoh.Jorgenson.Degeneration.Spin.graphOfTest
#print axioms ArithCoh.Jorgenson.Degeneration.Spin.graphOfTest_input
#print axioms ArithCoh.Jorgenson.Degeneration.Spin.graphOfTest_derivative
#print axioms ArithCoh.Jorgenson.Degeneration.Spin.graphInput_denseRange
#print axioms ArithCoh.Jorgenson.Degeneration.Spin.graph_inner
#print axioms ArithCoh.Jorgenson.Degeneration.Spin.graph_norm_sq
#print axioms ArithCoh.Jorgenson.Degeneration.Spin.weakSolution
#print axioms ArithCoh.Jorgenson.Degeneration.Spin.weakResolvent
#print axioms ArithCoh.Jorgenson.Degeneration.Spin.WeakEquation
#print axioms ArithCoh.Jorgenson.Degeneration.Spin.weakSolution_variational
#print axioms ArithCoh.Jorgenson.Degeneration.Spin.weakSolution_unique
#print axioms ArithCoh.Jorgenson.Degeneration.Spin.weakSolution_existsUnique
#print axioms ArithCoh.Jorgenson.Degeneration.Spin.weakResolvent_isSelfAdjoint
#print axioms ArithCoh.Jorgenson.Degeneration.Spin.weakResolvent_isPositive
#print axioms ArithCoh.Jorgenson.Degeneration.Spin.weakSolution_injective
#print axioms ArithCoh.Jorgenson.Degeneration.Spin.weakResolvent_injective
#print axioms ArithCoh.Jorgenson.Degeneration.Spin.graphInput_norm_le
#print axioms ArithCoh.Jorgenson.Degeneration.Spin.graphInput_opNorm_le
#print axioms ArithCoh.Jorgenson.Degeneration.Spin.weakSolution_opNorm_le
#print axioms ArithCoh.Jorgenson.Degeneration.Spin.weakResolvent_norm_le
#print axioms ArithCoh.Jorgenson.Degeneration.Spin.weakResolvent_energy
#print axioms ArithCoh.Jorgenson.Degeneration.Spin.domainGraphLift
#print axioms ArithCoh.Jorgenson.Degeneration.Spin.graphInput_mem_domain
#print axioms ArithCoh.Jorgenson.Degeneration.Spin.closedFactor_onGraph
#print axioms ArithCoh.Jorgenson.Degeneration.Spin.weakSolution_adjoint_pairing
#print axioms ArithCoh.Jorgenson.Degeneration.Spin.weakSolution_derivative_mem_adjointDomain
#print axioms ArithCoh.Jorgenson.Degeneration.Spin.weakSolution_adjoint_derivative
#print axioms ArithCoh.Jorgenson.Degeneration.Spin.closedFactor_test_adjoint_pairing
#print axioms ArithCoh.Jorgenson.Degeneration.Spin.testL2_mem_adjointDomain
#print axioms ArithCoh.Jorgenson.Degeneration.Spin.closedFactor_adjoint_onTest
#print axioms ArithCoh.Jorgenson.Degeneration.Spin.closedFactor_adjoint_denseDomain
#print axioms ArithCoh.Jorgenson.Degeneration.Spin.weakLaplacian_solution
#print axioms ArithCoh.Jorgenson.Degeneration.Spin.testAdjoint_testFactor_apply
#print axioms ArithCoh.Jorgenson.Degeneration.Spin.closedFactor_square_onTest
#print axioms ArithCoh.Jorgenson.Degeneration.Spin.fermiSpinEnergy_radialFactor
#print axioms ArithCoh.Jorgenson.Degeneration.Spin.radialFactor_composition
#print axioms ArithCoh.Jorgenson.Degeneration.Spin.half_mode_dirichlet_barrier
