import RequestProject.Archimedean.PresentationPointHomeomorph

/-!
Exact declaration types and named axiom closures for the intrinsic evaluation
topology and the actual finite-presentation complex-point homeomorphism.

The inverse is an algebra homomorphism constructed by quotient descent, and
its continuity follows from polynomial representatives of regular functions.
The finite endpoint has explicit finite generator and relation index types.
This audit makes no manifold, chart-overlap, proper-fibre compactness,
Dolbeault-complex, harmonic, or regularized-determinant claim.
-/

#check @ArithCoh.Archimedean.AffineComplexPoint
#check @ArithCoh.Archimedean.AffineComplexPoint.toAlgHom
#check @ArithCoh.Archimedean.AffineComplexPoint.toAlgHom_apply
#check @ArithCoh.Archimedean.AffineComplexPoint.ext
#check @ArithCoh.Archimedean.AffineComplexPoint.instTopologicalSpace
#check @ArithCoh.Archimedean.AffineComplexPoint.continuous_toFun
#check @ArithCoh.Archimedean.AffineComplexPoint.continuous_iff
#check @ArithCoh.Archimedean.AffineComplexPoint.continuous_eval
#check @ArithCoh.Archimedean.AffineComplexPoint.instT2Space
#check @ArithCoh.Archimedean.PresentationZeroLocus
#check @ArithCoh.Archimedean.presentationCoordinates
#check @ArithCoh.Archimedean.eval_presentationCoordinates
#check @ArithCoh.Archimedean.presentationCoordinates_relation
#check @ArithCoh.Archimedean.presentationToZeroLocus
#check @ArithCoh.Archimedean.presentationToZeroLocus_apply
#check @ArithCoh.Archimedean.presentationZeroLocus_ker
#check @ArithCoh.Archimedean.presentationQuotientEvaluation
#check @ArithCoh.Archimedean.presentationFromZeroLocus
#check @ArithCoh.Archimedean.presentationFromZeroLocus_apply
#check @ArithCoh.Archimedean.presentationFromZeroLocus_aeval
#check @ArithCoh.Archimedean.presentationFromZeroLocus_toZeroLocus
#check @ArithCoh.Archimedean.presentationToZeroLocus_fromZeroLocus
#check @ArithCoh.Archimedean.continuous_presentationToZeroLocus
#check @ArithCoh.Archimedean.continuous_presentationFromZeroLocus
#check @ArithCoh.Archimedean.presentationPointHomeomorph
#check @ArithCoh.Archimedean.presentationPointHomeomorph_apply
#check @ArithCoh.Archimedean.presentationPointHomeomorph_symm_apply

#print axioms ArithCoh.Archimedean.AffineComplexPoint
#print axioms ArithCoh.Archimedean.AffineComplexPoint.toAlgHom
#print axioms ArithCoh.Archimedean.AffineComplexPoint.toAlgHom_apply
#print axioms ArithCoh.Archimedean.AffineComplexPoint.ext
#print axioms ArithCoh.Archimedean.AffineComplexPoint.instTopologicalSpace
#print axioms ArithCoh.Archimedean.AffineComplexPoint.continuous_toFun
#print axioms ArithCoh.Archimedean.AffineComplexPoint.continuous_iff
#print axioms ArithCoh.Archimedean.AffineComplexPoint.continuous_eval
#print axioms ArithCoh.Archimedean.AffineComplexPoint.instT2Space
#print axioms ArithCoh.Archimedean.PresentationZeroLocus
#print axioms ArithCoh.Archimedean.presentationCoordinates
#print axioms ArithCoh.Archimedean.eval_presentationCoordinates
#print axioms ArithCoh.Archimedean.presentationCoordinates_relation
#print axioms ArithCoh.Archimedean.presentationToZeroLocus
#print axioms ArithCoh.Archimedean.presentationToZeroLocus_apply
#print axioms ArithCoh.Archimedean.presentationZeroLocus_ker
#print axioms ArithCoh.Archimedean.presentationQuotientEvaluation
#print axioms ArithCoh.Archimedean.presentationFromZeroLocus
#print axioms ArithCoh.Archimedean.presentationFromZeroLocus_apply
#print axioms ArithCoh.Archimedean.presentationFromZeroLocus_aeval
#print axioms ArithCoh.Archimedean.presentationFromZeroLocus_toZeroLocus
#print axioms ArithCoh.Archimedean.presentationToZeroLocus_fromZeroLocus
#print axioms ArithCoh.Archimedean.continuous_presentationToZeroLocus
#print axioms ArithCoh.Archimedean.continuous_presentationFromZeroLocus
#print axioms ArithCoh.Archimedean.presentationPointHomeomorph
#print axioms ArithCoh.Archimedean.presentationPointHomeomorph_apply
#print axioms ArithCoh.Archimedean.presentationPointHomeomorph_symm_apply
