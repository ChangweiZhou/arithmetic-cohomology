import RequestProject.Theta.Surface.PoincareDualObstruction
import RequestProject.Theta.Surface.DolbeaultReduction
import RequestProject.Theta.Surface.DolbeaultXSigma
import RequestProject.Theta.Surface.MarkingExistenceLattice
import RequestProject.Theta.Surface.MarkingExistenceRank
import RequestProject.Theta.Surface.MarkingExistenceFG
import RequestProject.Theta.Surface.MarkingExistenceCharacters
import RequestProject.Theta.Surface.WedgeIntegral
import RequestProject.Theta.Surface.LoopAreaAnalytic
import RequestProject.Theta.Surface.LoopIntersection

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
-- D1–D3 on X_σ (follow-up 7)
#print axioms ArithCoh.Theta.differentiableAt_of_localDpartial_conj
#print axioms ArithCoh.Theta.localDpartial_antiCoef_im
#print axioms ArithCoh.Theta.coherentOfReal
#print axioms ArithCoh.Theta.coherentOfReal_coefficient
#print axioms ArithCoh.Theta.formalAdjoint_integral_zero
#print axioms ArithCoh.Theta.formalAdjoint_coherentOfReal_im
#print axioms ArithCoh.Theta.hodgeCoef_differentiableAt
#print axioms ArithCoh.Theta.hodgeCoef_transition
#print axioms ArithCoh.Theta.hodgeDecompositionExistsSmooth_xSigma
#print axioms ArithCoh.Theta.card_le_genus_xSigma_of_deRhamPeriodsExistSmooth
#print axioms ArithCoh.Theta.genusEqMarkingCard_xSigma_of_deRhamPeriodsExistSmooth
#print axioms ArithCoh.Theta.riemannBilinear_xSigma_of_deRhamPeriodsExistSmooth
#print axioms ArithCoh.Theta.card_le_genus_xSigma_iff_deRhamPeriodsExistSmooth
#check @ArithCoh.Theta.hodgeDecompositionExistsSmooth_xSigma
-- T6 / L1 and D4 for non-degenerate chain markings (follow-up 8)
#print axioms ArithCoh.Theta.ChainMarking.realPeriods_injective
#print axioms ArithCoh.Theta.NondegChainMarking.realPeriods_surjective
#print axioms ArithCoh.Theta.NondegChainMarking.deRhamPeriodsExistSmooth
#print axioms ArithCoh.Theta.deRhamPeriodsExistSmooth_of_genusEqMarkingCard
#print axioms ArithCoh.Theta.rePotential_local
#print axioms ArithCoh.Theta.rePotential_const
#print axioms ArithCoh.Theta.eq_zero_of_re_loopPeriods
#print axioms ArithCoh.Theta.loopLatticeRank_of_discrete
-- L1 from FG + characters (follow-up 9)
#print axioms ArithCoh.Theta.exists_holForm_of_closed
#print axioms ArithCoh.Theta.loopLatticeRank_of_fg_of_characters
#print axioms ArithCoh.Theta.loopLatticeRank_xSigma_of_fg_of_characters
-- Step 1: finite generation (follow-up 9)
#print axioms ArithCoh.Theta.transitionFun_eventually_eq
#print axioms ArithCoh.Theta.segClaim_unit
#print axioms ArithCoh.Theta.chainIntegral_mem_transitionGroup
#print axioms ArithCoh.Theta.loopPeriodsFG
#print axioms ArithCoh.Theta.loopLatticeRank_of_characters
-- Step 2: characters are periods; L1 (follow-up 9)
#print axioms ArithCoh.Theta.exists_extend_character
#print axioms ArithCoh.Theta.charForm
#print axioms ArithCoh.Theta.charForm_isClosedForm
#print axioms ArithCoh.Theta.charForm_chainPeriod
#print axioms ArithCoh.Theta.loopCharactersRealizable
#print axioms ArithCoh.Theta.loopLatticeRank_of_hodge
#print axioms ArithCoh.Theta.loopLatticeRank_xSigma
#check @ArithCoh.Theta.loopLatticeRank_xSigma
-- L2(A): wedge integral, Stokes for dφ ∧ β, formInner link (follow-up 11)
#print axioms ArithCoh.Theta.integral_cw_closed_eq_zero
#print axioms ArithCoh.Theta.dForm
#print axioms ArithCoh.Theta.integral_cutoff_cw
#print axioms ArithCoh.Theta.sum_integral_cutoff_cw_eq_zero
#print axioms ArithCoh.Theta.formWedge_dForm_eq_zero
#print axioms ArithCoh.Theta.formWedge_antisymm
#print axioms ArithCoh.Theta.formWedge_add_exact
#print axioms ArithCoh.Theta.formWedge_realPartForm
-- L2(A) assembly (follow-up 12)
#print axioms ArithCoh.Theta.exact_of_zero_periods
#print axioms ArithCoh.Theta.realPartForm_comb_exact
#print axioms ArithCoh.Theta.im_formInner_eq_cup
#print axioms ArithCoh.Theta.isRealAreaMatrix_of_im
#print axioms ArithCoh.Theta.isRealAreaMatrix_cupMatrix
#print axioms ArithCoh.Theta.loopAreaIntegral_of_integral
#print axioms ArithCoh.Theta.isRealAreaMatrix_cupMatrix_xSigma
-- Intersection form E, K = −E⁻¹, restated T6 (follow-up 14)
#print axioms ArithCoh.Theta.formInner_rieszForm
#print axioms ArithCoh.Theta.im_formInner_of_isRealAreaMatrix
#print axioms ArithCoh.Theta.areaMatrix_mul_intersection
#print axioms ArithCoh.Theta.intersectionMatrix_det_ne_zero
#print axioms ArithCoh.Theta.loopArea_of_intersection
#print axioms ArithCoh.Theta.exists_symplecticMarking_of_intersection
