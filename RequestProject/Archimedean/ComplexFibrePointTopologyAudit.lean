import RequestProject.Archimedean.ComplexFibrePointTopology

/-!
Focused declaration types and axiom closures for the actual global point topology
on the unchanged ComplexRationalPoint carrier, its literal affine inclusions,
and affine coverage. The topology remains explicit through local instances.

No smoothness hypothesis is required for these topology declarations. This audit
adds no charted-space, full-overlap compatibility, manifold, separation,
countability, analytic compactness, forms/currents, or spectral claim.
-/

#check @ArithCoh.Archimedean.complexRationalPointEquivGlobal
#check @ArithCoh.Archimedean.complexRationalPointTopology
#check @ArithCoh.Archimedean.complexRationalPointHomeomorphGlobal
#check @ArithCoh.Archimedean.complexRationalPointHomeomorphGlobal_apply_point
#check @ArithCoh.Archimedean.ComplexFibreAffinePoint.homeomorphGlobal_toComplexRationalPoint
#check @ArithCoh.Archimedean.ComplexFibreAffinePoint.mem_range_toComplexRationalPoint_iff
#check @ArithCoh.Archimedean.ComplexFibreAffinePoint.isOpenEmbedding_toComplexRationalPoint
#check @ArithCoh.Archimedean.ComplexFibreAffinePoint.continuous_toComplexRationalPoint
#check @ArithCoh.Archimedean.ComplexFibreAffinePoint.isOpenMap_toComplexRationalPoint
#check @ArithCoh.Archimedean.complexRationalPoint_exists_affine
#check @ArithCoh.Archimedean.complexRationalPoint_isOpen_iff

#print axioms ArithCoh.Archimedean.complexRationalPointEquivGlobal
#print axioms ArithCoh.Archimedean.complexRationalPointTopology
#print axioms ArithCoh.Archimedean.complexRationalPointHomeomorphGlobal
#print axioms ArithCoh.Archimedean.complexRationalPointHomeomorphGlobal_apply_point
#print axioms ArithCoh.Archimedean.ComplexFibreAffinePoint.homeomorphGlobal_toComplexRationalPoint
#print axioms ArithCoh.Archimedean.ComplexFibreAffinePoint.mem_range_toComplexRationalPoint_iff
#print axioms ArithCoh.Archimedean.ComplexFibreAffinePoint.isOpenEmbedding_toComplexRationalPoint
#print axioms ArithCoh.Archimedean.ComplexFibreAffinePoint.continuous_toComplexRationalPoint
#print axioms ArithCoh.Archimedean.ComplexFibreAffinePoint.isOpenMap_toComplexRationalPoint
#print axioms ArithCoh.Archimedean.complexRationalPoint_exists_affine
#print axioms ArithCoh.Archimedean.complexRationalPoint_isOpen_iff
