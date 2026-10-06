import RequestProject.Archimedean.ComplexFibreChartedSpace

/-!
Exact declaration types and named axiom closures for the actual global point
topology, its literal affine inclusions, the once-chosen actual regular-chart
witnesses, and the genuine global chart cover. The topology is explicit on the
unchanged `ComplexRationalPoint` carrier and needs no smoothness hypothesis.
Every chart comes from the proved single-point construction under exactly smooth
relative dimension one of the generic-fibre map, then the actual affine-open
point embedding.

The endpoint is `ChartedSpace`, with literal source, target, inverse, regular
coordinate, center, and covering identities. This audit does not assert
full-overlap analytic compatibility, `IsManifold`, Hausdorffness, second
countability, analytic compactness, forms/currents, or any spectral result.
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

#check @ArithCoh.Archimedean.ComplexFibreRegularChartData
#check @ArithCoh.Archimedean.ComplexFibreRegularChartData.analytic_inverse_evaluation
#check @ArithCoh.Archimedean.complexFibreRegularChartData_nonempty
#check @ArithCoh.Archimedean.complexFibreChosenChart
#check @ArithCoh.Archimedean.complexFibreGlobalChartAt
#check @ArithCoh.Archimedean.complexFibreGlobalChartAt_source
#check @ArithCoh.Archimedean.complexFibreGlobalChartAt_target
#check @ArithCoh.Archimedean.complexFibreGlobalChartAt_symm
#check @ArithCoh.Archimedean.complexFibreGlobalChartAt_apply
#check @ArithCoh.Archimedean.complexFibreGlobalChartAt_regularCoordinate
#check @ArithCoh.Archimedean.complexFibreGlobalChartAt_mem_source
#check @ArithCoh.Archimedean.complexFibreGlobalChartAt_center
#check @ArithCoh.Archimedean.complexFibreGlobalChartAt_sources_cover
#check @ArithCoh.Archimedean.complexFibreChartedSpace
#check @ArithCoh.Archimedean.complexFibreChartedSpace_atlas
#check @ArithCoh.Archimedean.complexFibreChartedSpace_chartAt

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

#print axioms ArithCoh.Archimedean.complexFibreRegularChartData_nonempty
#print axioms ArithCoh.Archimedean.complexFibreChosenChart
#print axioms ArithCoh.Archimedean.complexFibreGlobalChartAt
#print axioms ArithCoh.Archimedean.complexFibreGlobalChartAt_source
#print axioms ArithCoh.Archimedean.complexFibreGlobalChartAt_target
#print axioms ArithCoh.Archimedean.complexFibreGlobalChartAt_symm
#print axioms ArithCoh.Archimedean.complexFibreGlobalChartAt_apply
#print axioms ArithCoh.Archimedean.complexFibreGlobalChartAt_regularCoordinate
#print axioms ArithCoh.Archimedean.complexFibreGlobalChartAt_mem_source
#print axioms ArithCoh.Archimedean.complexFibreGlobalChartAt_center
#print axioms ArithCoh.Archimedean.complexFibreGlobalChartAt_sources_cover
#print axioms ArithCoh.Archimedean.complexFibreChartedSpace
#print axioms ArithCoh.Archimedean.complexFibreChartedSpace_atlas
#print axioms ArithCoh.Archimedean.complexFibreChartedSpace_chartAt
