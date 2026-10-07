import RequestProject.Archimedean.AffineGeneratorPoint

/-!
Exact declaration types and named axiom closures for the specified-generator
coordinate closed embedding and compact coordinatewise unit-bound set.
The input is the actual algebra-generation equality for the same family.
The inverse descends through its full kernel; neither generator finiteness
nor kernel finite generation is assumed. No whole-fibre compactness,
manifold, Dolbeault/current, harmonic, or regularization claim is made here.
-/

#check @ArithCoh.Archimedean.coordinateEvaluation
#print axioms ArithCoh.Archimedean.coordinateEvaluation
#check @ArithCoh.Archimedean.coordinateEvaluation_apply
#print axioms ArithCoh.Archimedean.coordinateEvaluation_apply
#check @ArithCoh.Archimedean.generator_aeval_surjective
#print axioms ArithCoh.Archimedean.generator_aeval_surjective
#check @ArithCoh.Archimedean.generatorKernelZeroSet
#print axioms ArithCoh.Archimedean.generatorKernelZeroSet
#check @ArithCoh.Archimedean.GeneratorKernelZeroLocus
#print axioms ArithCoh.Archimedean.GeneratorKernelZeroLocus
#check @ArithCoh.Archimedean.eval_coordinateEvaluation
#print axioms ArithCoh.Archimedean.eval_coordinateEvaluation
#check @ArithCoh.Archimedean.coordinateEvaluation_mem_kernelZeroSet
#print axioms ArithCoh.Archimedean.coordinateEvaluation_mem_kernelZeroSet
#check @ArithCoh.Archimedean.generatorToZeroLocus
#print axioms ArithCoh.Archimedean.generatorToZeroLocus
#check @ArithCoh.Archimedean.generatorToZeroLocus_apply
#print axioms ArithCoh.Archimedean.generatorToZeroLocus_apply
#check @ArithCoh.Archimedean.generatorKernelZeroLocus_ker
#print axioms ArithCoh.Archimedean.generatorKernelZeroLocus_ker
#check @ArithCoh.Archimedean.descendAlgebraMap
#print axioms ArithCoh.Archimedean.descendAlgebraMap
#check @ArithCoh.Archimedean.descendAlgebraMap_apply
#print axioms ArithCoh.Archimedean.descendAlgebraMap_apply
#check @ArithCoh.Archimedean.generatorFromZeroLocus
#print axioms ArithCoh.Archimedean.generatorFromZeroLocus
#check @ArithCoh.Archimedean.generatorFromZeroLocus_aeval
#print axioms ArithCoh.Archimedean.generatorFromZeroLocus_aeval
#check @ArithCoh.Archimedean.generatorFromZeroLocus_toZeroLocus
#print axioms ArithCoh.Archimedean.generatorFromZeroLocus_toZeroLocus
#check @ArithCoh.Archimedean.generatorToZeroLocus_fromZeroLocus
#print axioms ArithCoh.Archimedean.generatorToZeroLocus_fromZeroLocus
#check @ArithCoh.Archimedean.continuous_coordinateEvaluation
#print axioms ArithCoh.Archimedean.continuous_coordinateEvaluation
#check @ArithCoh.Archimedean.continuous_generatorToZeroLocus
#print axioms ArithCoh.Archimedean.continuous_generatorToZeroLocus
#check @ArithCoh.Archimedean.continuous_generatorFromZeroLocus
#print axioms ArithCoh.Archimedean.continuous_generatorFromZeroLocus
#check @ArithCoh.Archimedean.generatorPointHomeomorph
#print axioms ArithCoh.Archimedean.generatorPointHomeomorph
#check @ArithCoh.Archimedean.generatorPointHomeomorph_apply
#print axioms ArithCoh.Archimedean.generatorPointHomeomorph_apply
#check @ArithCoh.Archimedean.generatorKernelZeroSet_isClosed
#print axioms ArithCoh.Archimedean.generatorKernelZeroSet_isClosed
#check @ArithCoh.Archimedean.coordinateEvaluation_isClosedEmbedding
#print axioms ArithCoh.Archimedean.coordinateEvaluation_isClosedEmbedding
#check @ArithCoh.Archimedean.unitCoordinatePolydisk_isCompact
#print axioms ArithCoh.Archimedean.unitCoordinatePolydisk_isCompact
#check @ArithCoh.Archimedean.boundedGeneratorCoordinates_isCompact
#print axioms ArithCoh.Archimedean.boundedGeneratorCoordinates_isCompact

/- Minimal reused interfaces for algebra descent and the topological endpoint. -/
#check @ArithCoh.Archimedean.AffineComplexPoint.continuous_iff
#print axioms ArithCoh.Archimedean.AffineComplexPoint.continuous_iff
#check @ArithCoh.Archimedean.AffineComplexPoint.continuous_eval
#print axioms ArithCoh.Archimedean.AffineComplexPoint.continuous_eval
#check @Algebra.adjoin_range_eq_range_aeval
#print axioms Algebra.adjoin_range_eq_range_aeval
#check @AlgHom.range_eq_top
#print axioms AlgHom.range_eq_top
#check @AlgHom.liftOfSurjective
#print axioms AlgHom.liftOfSurjective
#check @AlgHom.liftOfSurjective_apply
#print axioms AlgHom.liftOfSurjective_apply
#check @MvPolynomial.comp_aeval_apply
#print axioms MvPolynomial.comp_aeval_apply
#check @MvPolynomial.continuous_eval
#print axioms MvPolynomial.continuous_eval
#check @isClosed_biInter
#print axioms isClosed_biInter
#check @isClosed_eq
#print axioms isClosed_eq
#check @Homeomorph.isClosedEmbedding
#print axioms Homeomorph.isClosedEmbedding
#check @IsClosed.isClosedEmbedding_subtypeVal
#print axioms IsClosed.isClosedEmbedding_subtypeVal
#check @isCompact_pi_infinite
#print axioms isCompact_pi_infinite
#check @isCompact_closedBall
#print axioms isCompact_closedBall
#check @Topology.IsClosedEmbedding.isCompact_preimage
#print axioms Topology.IsClosedEmbedding.isCompact_preimage
