import RequestProject.Theta.Surface.PoincareDualObstruction
import RequestProject.Theta.Surface.DolbeaultReduction

/-! Axiom audit for MT5D (theta lane, follow-up 6). -/

-- `RealForm.smooth` asks for `ContDiffOn ℝ ⊤`, and `⊤ : WithTop ℕ∞` is `ω` (real-analytic):
open scoped ContDiff in
example : (⊤ : WithTop ℕ∞) = ω := rfl
#check @ArithCoh.Theta.RealForm.smooth

-- PoincareDualObstruction.lean
#print axioms ArithCoh.Theta.integral_circleCurve
#print axioms ArithCoh.Theta.circleLoop
#print axioms ArithCoh.Theta.chainIntegral_circleLoop
#print axioms ArithCoh.Theta.exists_nullLoop
#print axioms ArithCoh.Theta.SymplecticMarking.extendNull
#print axioms ArithCoh.Theta.exists_marking_genus_lt_card
#print axioms ArithCoh.Theta.not_harmonicPeriodsExist_extendNull
#print axioms ArithCoh.Theta.not_genusEqMarkingCard_extendNull
#print axioms ArithCoh.Theta.not_deRhamPeriodsExist_extendNull
-- DolbeaultReduction.lean
#print axioms ArithCoh.Theta.realPartForm
#print axioms ArithCoh.Theta.realPartForm_isClosedForm
#print axioms ArithCoh.Theta.chainPeriod_realPartForm
#print axioms ArithCoh.Theta.deRhamPeriodsExist_of_harmonicPeriodsExist
#print axioms ArithCoh.Theta.segPeriod_sub_re_period
#print axioms ArithCoh.Theta.chainPeriod_sub_re_chainIntegral_eq_zero
#print axioms ArithCoh.Theta.hodgeRepresentativesExist_of_hodgeDecomposition
#print axioms ArithCoh.Theta.harmonicPeriodsExist_of_deRhamPeriodsExist
#print axioms ArithCoh.Theta.card_le_genus_of_deRhamPeriodsExist
#print axioms ArithCoh.Theta.genusEqMarkingCard_of_deRhamPeriodsExist
#print axioms ArithCoh.Theta.riemannBilinear_of_deRhamPeriodsExist
#print axioms ArithCoh.Theta.card_le_genus_iff_deRhamPeriodsExist
#print axioms ArithCoh.Theta.card_le_genus_of_hodgeDecomposition
#print axioms ArithCoh.Theta.sum_period_sub_re_chainIntegral_eq_zero
-- C^∞ versions
#print axioms ArithCoh.Theta.RealForm.toSmooth
#print axioms ArithCoh.Theta.deRhamPeriodsExistSmooth_of_deRhamPeriodsExist
#print axioms ArithCoh.Theta.hodgeDecompositionExists_of_smooth
#print axioms ArithCoh.Theta.harmonicPeriodsExist_of_deRhamPeriodsExistSmooth
#print axioms ArithCoh.Theta.card_le_genus_of_deRhamPeriodsExistSmooth
#print axioms ArithCoh.Theta.genusEqMarkingCard_of_deRhamPeriodsExistSmooth
#print axioms ArithCoh.Theta.riemannBilinear_of_deRhamPeriodsExistSmooth
#print axioms ArithCoh.Theta.card_le_genus_iff_deRhamPeriodsExistSmooth
