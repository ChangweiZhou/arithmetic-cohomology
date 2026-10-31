import RequestProject.Theta.Surface.CupTorusPrimitive
import RequestProject.Theta.Surface.CupPotential
import RequestProject.Theta.Surface.CupDegree
import RequestProject.Theta.Surface.CupUnimodular

/-! Axiom audit for L3′ (cup integrality, unimodularity of `E`, T6a), theta lane follow-up 21. -/

-- Step 2: potentials modulo ℤ, periodic primitives, weighted cup integral
#print axioms ArithCoh.Theta.ModPotential.hasFDerivAt_comp
#print axioms ArithCoh.Theta.ModPotential.chartSmooth_comp
#print axioms ArithCoh.Theta.perPrim_periodic
#print axioms ArithCoh.Theta.wedgeW_eq_formWedge
-- Step 1: chain potentials modulo ℤ
#print axioms ArithCoh.Theta.rePotential_eq_mod
#print axioms ArithCoh.Theta.rePotential_local_mod
#print axioms ArithCoh.Theta.exists_modPotential
#print axioms ArithCoh.Theta.dualForm_modPotential
-- Step 3: degree
#print axioms ArithCoh.Theta.lin_det
#print axioms ArithCoh.Theta.exists_bump
#print axioms ArithCoh.Theta.integral_bump_prod
#print axioms ArithCoh.Theta.sheet_integral
#print axioms ArithCoh.Theta.exists_lift
#print axioms ArithCoh.Theta.exists_regular_value
#print axioms ArithCoh.Theta.exists_sheet
#print axioms ArithCoh.Theta.sum_integral_loc
#print axioms ArithCoh.Theta.formWedge_eq_int
-- Assembly
#print axioms ArithCoh.Theta.cupMatrix_integral
#print axioms ArithCoh.Theta.loopIntersectionUnimodular_of_hodge
#print axioms ArithCoh.Theta.loopArea_of_hodge
#print axioms ArithCoh.Theta.nonempty_nondegChainMarking_of_hodge
#print axioms ArithCoh.Theta.exists_symplecticMarking_of_hodge
#print axioms ArithCoh.Theta.loopIntersectionUnimodular_xSigma
#print axioms ArithCoh.Theta.loopArea_xSigma
#print axioms ArithCoh.Theta.nonempty_nondegChainMarking_xSigma
#print axioms ArithCoh.Theta.exists_symplecticMarking_xSigma
#check @ArithCoh.Theta.formWedge_eq_int
#check @ArithCoh.Theta.loopIntersectionUnimodular_xSigma
#check @ArithCoh.Theta.nonempty_nondegChainMarking_xSigma
