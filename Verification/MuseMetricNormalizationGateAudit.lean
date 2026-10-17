/-!
UNCOMPILED COMPATIBILITY UPDATE; NOT EXECUTED (2026-10-17).

The residue declarations below have been updated to the corrected point-twisted
normalization in DetCohomologyGeometric. This broader audit was not rerun.
Only Verification/DetCohomologyGeometricResidueAudit.lean and its eight reports
were executed for the correction. Historical output for the earlier version of
this broader audit does not certify these updated bytes or all its imports.
-/

import RequestProject.Faltings.Calculus.DetCohomologyGeometric
import RequestProject.Faltings.Calculus.FibreComponentGeometry

#print axioms ArithCoh.Faltings.Calculus.Formal.ArithmeticSurface.fieldDegreeR
#print axioms ArithCoh.Faltings.Calculus.Formal.ArithmeticSurface.fieldDegreeR_pos
#print axioms ArithCoh.Faltings.Calculus.Formal.CalcPairing.add_right
#print axioms ArithCoh.Faltings.Calculus.Formal.CalcPairing.smul_right
#print axioms ArithCoh.Faltings.Calculus.Formal.CalcPairing.pair_zero_left
#print axioms ArithCoh.Faltings.Calculus.Formal.CalcPairing.pair_zero_right
#print axioms ArithCoh.Faltings.Calculus.Formal.CalcPairing.pair_neg_left
#print axioms ArithCoh.Faltings.Calculus.Formal.CalcPairing.pair_sub_left
#print axioms ArithCoh.Faltings.Calculus.Formal.CalcPairing.pair_add_add
#print axioms ArithCoh.Faltings.Calculus.Formal.ArakelovSetup.deg_zero
#print axioms ArithCoh.Faltings.Calculus.Formal.ArakelovSetup.deg_neg
#print axioms ArithCoh.Faltings.Calculus.Formal.ArakelovSetup.deg_sub
#print axioms ArithCoh.Faltings.Calculus.Formal.ArakelovSetup.eulerCharRR
#print axioms ArithCoh.Faltings.Calculus.Formal.ArakelovSetup.eulerCharRR_zero
#print axioms ArithCoh.Faltings.Calculus.Formal.MetrizedBundle.canonical
#print axioms ArithCoh.Faltings.Calculus.Formal.MetrizedBundle.scale
#print axioms ArithCoh.Faltings.Calculus.Formal.MetrizedBundle.tensor
#print axioms ArithCoh.Faltings.Calculus.Formal.MetrizedBundle.dual
#print axioms ArithCoh.Faltings.Calculus.Formal.MetrizedBundle.degree
#print axioms ArithCoh.Faltings.Calculus.Formal.MetrizedBundle.degree_canonical
#print axioms ArithCoh.Faltings.Calculus.Formal.MetrizedBundle.degree_scale
#print axioms ArithCoh.Faltings.Calculus.Formal.MetrizedBundle.degree_tensor
#print axioms ArithCoh.Faltings.Calculus.Formal.MetrizedBundle.degree_dual
#print axioms ArithCoh.Faltings.Calculus.Formal.MetrizedBundle.scale_canonical_eq
#print axioms ArithCoh.Faltings.Calculus.Formal.AdmissibleTheory.adm_scale_pos
#print axioms ArithCoh.Faltings.Calculus.Formal.AdmissibleTheory.adm_dual
#print axioms ArithCoh.Faltings.Calculus.Formal.CanonicalGreenData.fibScale_eq_exp_neg
#print axioms ArithCoh.Faltings.Calculus.Formal.CanonicalGreenData.fibScale_add
#print axioms ArithCoh.Faltings.Calculus.Formal.residueNorm_omega_add_point
#print axioms ArithCoh.Faltings.Calculus.Formal.CanonicalGreenData.fibScale_omega_mul_point
#print axioms ArithCoh.Faltings.Calculus.Formal.CanonicalGreenData.greenPair_omega_add_point
#print axioms ArithCoh.Faltings.Calculus.Formal.CanonicalGreenData.greenPair_adjunction
#print axioms ArithCoh.Faltings.Calculus.Formal.CanonicalGreenData.greenPair_self_eq_neg_omega
#print axioms ArithCoh.Faltings.Calculus.Formal.FaltingsTheorem1Complete.toExistence
#print axioms ArithCoh.Faltings.Calculus.Formal.FaltingsTheorem1Complete.residue_at_omega_add_point
#print axioms ArithCoh.Faltings.Calculus.Formal.FaltingsTheorem1Complete.archimedean_det
