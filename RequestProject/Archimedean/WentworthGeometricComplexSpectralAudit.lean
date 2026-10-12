module

public import RequestProject.Archimedean.WentworthGeometricSignedHaarRankOneMass
public import RequestProject.Archimedean.WentworthGeometricSignedHaarZeroMode
public import RequestProject.Archimedean.WentworthGeometricComplexConstantFixed
public import RequestProject.Archimedean.WentworthGeometricPhysicalCollarTransfer
public import RequestProject.Archimedean.ComplexFibreGeometricExteriorDtNComplexMean

set_option autoImplicit false

/-!
# Focused Wentworth complex boundary / signed-nuclear acceptance audit

THE COMMANDS BELOW HAVE NOT BEEN RUN. They are an explicit future
kernel acceptance checklist and DO NOT count as passing audits.

The source-level chain now covers:
real-Haar projection/splitting → canonical complexification →
genuine geometric E_R^-1 → physical two-circle ε →
full-complex signed Haar operator and explicit rank-one adjoint
decomposition → zero-mode laws; and the canonical complexified
original bounded Q_geom with smooth DtN-core agreement.

Still missing mathematical producers even if this audit passes:
actual complexified unbounded geometric DtN domain, Wentworth
Prop 3.5 jump identity, Schatten/Fredholm or relative-zeta
determinant and limit 1/2, BFK/disc determinant, normalized
plumbing Arakelov anomalies, actual delta degeneration and
the genus-one bosonization normalization.

No Lean/lake compilation or CI was invoked in this iteration.
-/

#print axioms ArithCoh.Archimedean.WentworthCircle.haarReal_add_I_im
#print axioms ArithCoh.Archimedean.WentworthCircle.realHaarOperatorComplexificationReal_I
#print axioms ArithCoh.Archimedean.WentworthCircle.realHaarOperatorComplexification_opNorm_le
#print axioms ArithCoh.Archimedean.WentworthCircle.realHaarOperatorComplexification_unique
#print axioms ArithCoh.Archimedean.complexFibreExteriorContinuationFullComplexHaar_opNorm_le
#print axioms ArithCoh.Archimedean.complexFibreExteriorContinuationFullComplexHaar_coeff_zero
#print axioms ArithCoh.Archimedean.complexFibreExteriorContinuationFullComplexHaar_mode_zero
#print axioms ArithCoh.Archimedean.complexFibreGeometricSignedHaarTransfer_summable
#print axioms ArithCoh.Archimedean.complexFibreGeometricSignedHaarTransferOperator_norm_le
#print axioms ArithCoh.Archimedean.complexFibreGeometricPhysicalTransfer_norm_le
#print axioms ArithCoh.Archimedean.complexFibreGeometricSignedHaarTransferOperator_coeff_zero
#print axioms ArithCoh.Archimedean.WentworthForward.signedHaarTransferComposed_rankOne_adjoint
#print axioms ArithCoh.Archimedean.complexFibreGeometricSignedHaarRankOne_mass_le
#print axioms ArithCoh.Archimedean.complexFibreGeometricSignedHaarRankOne_tsum_eq_operator
#print axioms ArithCoh.Archimedean.complexFibreActualExteriorBoundedFourierDefectComplex_ofCore
#print axioms ArithCoh.Archimedean.complexFibreActualExteriorBoundedFourierDefectComplex_outerRadius_independent
#print axioms ArithCoh.Archimedean.complexFibreActualExteriorBoundedFourierDefectComplex_coeff_zero

end
