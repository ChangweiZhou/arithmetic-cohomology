import RequestProject.Theta.Surface.MarkingExistenceLattice
import RequestProject.Theta.Surface.MarkingExistenceRank
import RequestProject.Theta.Surface.MarkingExistenceFG
import RequestProject.Theta.Surface.MarkingExistenceCharacters
import RequestProject.Theta.Surface.WedgeIntegral
import RequestProject.Theta.Surface.LoopAreaAnalytic
import RequestProject.Theta.Surface.LoopIntersection
import RequestProject.Theta.Analytic.SegmentPompeiu
import RequestProject.Theta.Surface.ChordIntersection
import RequestProject.Theta.Surface.ChordRealize

/-! Axiom audit for T6 (loop lattice, area and intersection forms), theta lane follow-ups 8–14. -/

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
-- L2′ port: planar segment function and segment Cauchy–Pompeiu (follow-up 15)
#print axioms ArithCoh.Theta.segRatio_mem_slitPlane
#print axioms ArithCoh.Theta.segExp_contDiffAt
#print axioms ArithCoh.Theta.segTheta_contDiff
#print axioms ArithCoh.Theta.localDbar_segExp
#print axioms ArithCoh.Theta.segExp_mul_sub
#print axioms ArithCoh.Theta.log_div_eq_integral
#print axioms ArithCoh.Theta.integral_dbar_mul_log
#print axioms ArithCoh.Theta.integral_segTheta_mul
-- L2′: chord functions, Fs, J/R forms, pairing, integrality (follow-ups 16–18)
#print axioms ArithCoh.Theta.ChartSeg.E_local_form
#print axioms ArithCoh.Theta.ChordLoop.Fs_contDiffAt
#print axioms ArithCoh.Theta.ChordLoop.Jform_chainPeriod_mem
#print axioms ArithCoh.Theta.ChordLoop.dbarCoefficient_Lc
#print axioms ArithCoh.Theta.ChordLoop.thetaK_integral
#print axioms ArithCoh.Theta.ChordLoop.theta_integral
#print axioms ArithCoh.Theta.ChordLoop.formWedge_Jform
#print axioms ArithCoh.Theta.ChordLoop.im_chainIntegral_rieszForm_mem
#print axioms ArithCoh.Theta.loopIntersectionIntegral_of_chordRealizable
#print axioms ArithCoh.Theta.chordRealizable
#print axioms ArithCoh.Theta.loopIntersectionIntegral_of_hodge
#print axioms ArithCoh.Theta.loopIntersectionIntegral_xSigma
