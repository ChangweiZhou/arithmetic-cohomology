import RequestProject.Faltings.Calculus.Theorem1ActualAnalyticSerreGaga

/-!
Focused actual analytic Serre -> original GAGA H1 audit.

The imported analytic pairing is the genuine integrated/harmonic/sheaf
Serre perfect pairing, with oriented integral factor 2i.
Check that H1 bijectivity and inverse-transpose are derived from it,
plus separately visible algebraic trace, dual-H0 identification and
H0 algebraization. This does not assert metric insertion isometry.

Acceptance requires an actual successful pinned Lean build and
an audit excluding sorryAx and custom axioms; this file is not
itself a successful verification receipt.
-/

#check ArithCoh.Archimedean.complexFibreIntegratedSheafH1EquivComplementaryDual
#check ArithCoh.Archimedean.gagaH1_eq_serreDualTransfer

#print axioms ArithCoh.Faltings.Calculus.theorem1_serreGagaPairingData_from_actual_analytic
#print axioms ArithCoh.Faltings.Calculus.theorem1_gagaH1_bijective_of_actual_analytic_serre
#print axioms ArithCoh.Faltings.Calculus.theorem1_gagaH1_inverseTranspose_of_actual_analytic_serre

#print axioms ArithCoh.Faltings.Calculus.theorem1_gagaComparisonData_from_actual_analytic_serre
