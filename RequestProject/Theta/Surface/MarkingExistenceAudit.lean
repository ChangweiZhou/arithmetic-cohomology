import RequestProject.Theta.Surface.MarkingExistenceChain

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
