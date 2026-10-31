import RequestProject.Theta.Surface.MarkingExistenceReduction
import RequestProject.Theta.Surface.MarkingChainNondeg

/-! Axiom audit for the T6 groundwork files `Theta/Surface/MarkingExistence{Loops,Chain}`.
Not a `module`: `#print axioms` is not allowed in module files. -/

-- MarkingExistenceLoops.lean
#print axioms ArithCoh.Theta.loopOfChain
#print axioms ArithCoh.Theta.pointLoop
#print axioms ArithCoh.Theta.pointChain_integral
#print axioms ArithCoh.Theta.chainIntegral_pointLoop
#print axioms ArithCoh.Theta.exists_loop_sub
#print axioms ArithCoh.Theta.loopPeriods
#print axioms ArithCoh.Theta.chainIntegral_mem_loopPeriods
#print axioms ArithCoh.Theta.singleLoopPeriods
#print axioms ArithCoh.Theta.mem_loopPeriods_iff

-- MarkingExistenceChain.lean
#print axioms ArithCoh.Theta.symplPair
#print axioms ArithCoh.Theta.symplPair_eq_neg_dotProduct_J
#print axioms ArithCoh.Theta.castMat_J
#print axioms ArithCoh.Theta.castMat_symplectic
#print axioms ArithCoh.Theta.symplPair_mulVec
#print axioms ArithCoh.Theta.conj_castMat_mulVec
#print axioms ArithCoh.Theta.cast_vecMul
#print axioms ArithCoh.Theta.ChainMarking
#print axioms ArithCoh.Theta.PeriodMarking
#print axioms ArithCoh.Theta.EmbeddedRealisable
#print axioms ArithCoh.Theta.SymplecticMarking.toChainMarking
#print axioms ArithCoh.Theta.ChainMarking.toPeriodMarking
#print axioms ArithCoh.Theta.PeriodMarking.toChainMarking
#print axioms ArithCoh.Theta.PeriodMarking.toSymplecticMarking
#print axioms ArithCoh.Theta.PeriodMarking.toSymplecticMarking_A
#print axioms ArithCoh.Theta.PeriodMarking.toSymplecticMarking_B
#print axioms ArithCoh.Theta.PeriodMarking.transform
#print axioms ArithCoh.Theta.PeriodMarking.transform_P
#print axioms ArithCoh.Theta.nonempty_symplecticMarking_of_transform

#check @ArithCoh.Theta.mem_loopPeriods_iff
#check @ArithCoh.Theta.PeriodMarking.transform
#check @ArithCoh.Theta.nonempty_symplecticMarking_of_transform

-- MarkingChainCompat.lean
#print axioms ArithCoh.Theta.ChainMarking.A_toChainMarking
#print axioms ArithCoh.Theta.ChainMarking.periodMatrix
#print axioms ArithCoh.Theta.ChainMarking.periodMatrix_spec
#print axioms ArithCoh.Theta.ChainMarking.isNormalizedPeriodMatrix_toChainMarking
#print axioms ArithCoh.Theta.ChainMarking.periodMatrix_toChainMarking
#print axioms ArithCoh.Theta.ChainMarking.normalizedBasisExists_toChainMarking
#print axioms ArithCoh.Theta.ChainMarking.riemannBilinear_toChainMarking
#print axioms ArithCoh.Theta.ChainMarking.genusEqMarkingCard_toChainMarking
#print axioms ArithCoh.Theta.spinQuadratic_eq_chartSpinQuadratic
#print axioms ArithCoh.Theta.ChainMarking.isSpinCharacteristic_toChainMarking
#print axioms ArithCoh.Theta.ChainMarking.spinThetaVanishing_toChainMarking
#print axioms ArithCoh.Theta.NondegChainMarking
#print axioms ArithCoh.Theta.SymplecticMarking.toNondegChainMarking

-- MarkingChainNondeg.lean
#print axioms ArithCoh.Theta.ChainMarking.aPeriods_injective
#print axioms ArithCoh.Theta.ChainMarking.genus_le_card
#print axioms ArithCoh.Theta.NondegChainMarking.aPeriods_surjective
#print axioms ArithCoh.Theta.NondegChainMarking.A_ne_zero
#print axioms ArithCoh.Theta.NondegChainMarking.B_ne_zero

-- MarkingExistenceFrobenius.lean
#print axioms ArithCoh.Theta.Frobenius.exists_symplecticFamily
#print axioms ArithCoh.Theta.Frobenius.IsSymplecticFamily.linearIndependent
#print axioms ArithCoh.Theta.Frobenius.exists_symplectic_congr

-- MarkingExistenceReduction.lean
#print axioms ArithCoh.Theta.IsAreaMatrix
#print axioms ArithCoh.Theta.LoopLatticeRank
#print axioms ArithCoh.Theta.LoopAreaIntegral
#print axioms ArithCoh.Theta.LoopAreaUnimodular
#print axioms ArithCoh.Theta.PrimitiveEmbeddable
#print axioms ArithCoh.Theta.periodMarkingOfBasis
#print axioms ArithCoh.Theta.periodMarkingOfBasis_isPrimitive
#print axioms ArithCoh.Theta.nonempty_periodMarking
#print axioms ArithCoh.Theta.nonempty_nondegChainMarking
#print axioms ArithCoh.Theta.exists_symplecticMarking

#check @ArithCoh.Theta.Frobenius.exists_symplectic_congr
#check @ArithCoh.Theta.nonempty_nondegChainMarking
#check @ArithCoh.Theta.exists_symplecticMarking
