import RequestProject.Archimedean.ComplexFibreIsManifold

/-!
Exact declaration types and named axiom closures for the fixed actual global
chart maps, the actual point identity under restriction, the restricted inverse
and transition identities, and the common-principal neighborhood of every full
overlap point. The final targets retain the literal full forward and inverse
transition domains and the constructed complex-analytic manifold structure.

The topology and charted-space instances remain explicit. The global analytic
and manifold endpoints assume exactly smooth relative dimension one of the
generic-fibre map. The restriction helpers expose their actual open embeddings;
the full endpoint derives these from genuine common principal refinements.
No separation, countability, compactness, forms/currents, harmonic, spectral,
regularization, or Quillen-comparison conclusion is asserted here.
-/

#check @ArithCoh.Archimedean.complexRationalPointTopology
#check @ArithCoh.Archimedean.complexFibreGlobalChartAt
#check @ArithCoh.Archimedean.complexFibreGlobalChartAt_symm
#check @ArithCoh.Archimedean.complexFibreGlobalChartAt_apply
#check @ArithCoh.Archimedean.complexFibreChartedSpace
#check @ArithCoh.Archimedean.complexFibreChartedSpace_atlas
#check @ArithCoh.Archimedean.ComplexFibreAffinePoint.toComplexRationalPoint_mapOfLE
#check @ArithCoh.Archimedean.complexFibreGlobalChartAt_restrictChart_symm
#check @ArithCoh.Archimedean.complexFibreGlobalChartAt_restrictTransition_source_subset
#check @ArithCoh.Archimedean.complexFibreGlobalChartAt_restrictTransition_eqOn
#check @ArithCoh.Archimedean.complexFibreGlobalChartAt_transition_exists_commonPrincipal
#check @ArithCoh.Archimedean.complexFibreGlobalChartAt_transition_analyticOnNhd
#check @ArithCoh.Archimedean.complexFibreGlobalChartAt_transition_symm_analyticOnNhd
#check @ArithCoh.Archimedean.complexFibreGlobalChartAt_transition_analyticOnNhd_both
#check @ArithCoh.Archimedean.complexFibre_isManifold

#print axioms ArithCoh.Archimedean.complexRationalPointTopology
#print axioms ArithCoh.Archimedean.complexFibreGlobalChartAt
#print axioms ArithCoh.Archimedean.complexFibreGlobalChartAt_symm
#print axioms ArithCoh.Archimedean.complexFibreGlobalChartAt_apply
#print axioms ArithCoh.Archimedean.complexFibreChartedSpace
#print axioms ArithCoh.Archimedean.complexFibreChartedSpace_atlas
#print axioms ArithCoh.Archimedean.ComplexFibreAffinePoint.toComplexRationalPoint_mapOfLE
#print axioms ArithCoh.Archimedean.complexFibreGlobalChartAt_restrictChart_symm
#print axioms ArithCoh.Archimedean.complexFibreGlobalChartAt_restrictTransition_source_subset
#print axioms ArithCoh.Archimedean.complexFibreGlobalChartAt_restrictTransition_eqOn
#print axioms ArithCoh.Archimedean.complexFibreGlobalChartAt_transition_exists_commonPrincipal
#print axioms ArithCoh.Archimedean.complexFibreGlobalChartAt_transition_analyticOnNhd
#print axioms ArithCoh.Archimedean.complexFibreGlobalChartAt_transition_symm_analyticOnNhd
#print axioms ArithCoh.Archimedean.complexFibreGlobalChartAt_transition_analyticOnNhd_both
#print axioms ArithCoh.Archimedean.complexFibre_isManifold
