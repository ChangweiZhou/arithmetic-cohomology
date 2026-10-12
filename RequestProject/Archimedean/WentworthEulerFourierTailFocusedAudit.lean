module

public import RequestProject.Archimedean.WentworthFourierEulerUniformTailFamily
public import RequestProject.Archimedean.WentworthHarmonicThreeCircleDerivativeBounds

set_option autoImplicit false

/-!
# Focused source-only theorem/axiom audit requests

THIS FILE HAS NOT BEEN EXECUTED. Its #print commands are not reports.
It isolates the first critical producer chain after the original
Wentworth scalar Fourier trace-density sources:

(1) original Dirichlet Euler trace uniqueness and uniform outer L²,
(2) same original Fourier Euler datum with moving harmonic smooth cutoffs,
(3) true signed-Haar Parseval unwanted-tail bound,
(4) original three-circle harmonic Wronskian and H¹/H² coefficient bounds.

No full geometric H¹ graph closure, determinant, gluing identity,
plumbing family or bosonization constant follows merely by importing.
-/

#print axioms ArithCoh.Archimedean.complexFibreDirichletEuler_sameData_outerRealTrace_eq
#print axioms ArithCoh.Archimedean.exists_complexFibreDirichlet_uniform_outer_bound_for_every_Euler
#print axioms ArithCoh.Archimedean.exists_complexFibreFourierEuler_uniformOuter
#print axioms ArithCoh.Archimedean.exists_complexFibreEuler_realSmoothExterior_fixedOuterTrace
#print axioms ArithCoh.Archimedean.exists_complexFibreEuler_smoothExterior_twoRealCircleTraces
#print axioms ArithCoh.Archimedean.WentworthCollar.harmonicCollar_coeff_threeCircle_interpolation
#print axioms ArithCoh.Archimedean.WentworthCollar.harmonicCollar_coeff_threeCircle_second_derivative_all
#print axioms ArithCoh.Archimedean.exists_complexFibreEuler_exterior_FourierTail_finset_sq_le
#print axioms ArithCoh.Archimedean.exists_complexFibreEuler_smoothExterior_threeRealCircleTraces
#print axioms ArithCoh.Archimedean.exists_complexFibreEuler_exterior_threeCircle_tail_finset_sq_le
#print axioms ArithCoh.Archimedean.exists_complexFibreFourierEuler_uniform_outer_and_tail_family

end
