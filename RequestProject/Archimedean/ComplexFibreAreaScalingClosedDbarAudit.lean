import RequestProject.Archimedean.ComplexFibreAreaScalingClosedDbar

/-!
Actual original unbounded dbar area-scaling proof gate. Both domain
and operator action equalities are derived from the exact closed
Hilbert graph, not from an assumed spectral eigenvalue law.
-/

#check @ArithCoh.Archimedean.complexFibreAreaScaleAlpha_ne_zero
#check @ArithCoh.Archimedean.complexFibreIntegratedDbarOperator_domain_areaScale_iff
#check @ArithCoh.Archimedean.complexFibreIntegratedDbarOperator_areaScale_apply

#print axioms ArithCoh.Archimedean.complexFibreAreaScaleAlpha_ne_zero
#print axioms ArithCoh.Archimedean.complexFibreIntegratedDbarOperator_domain_areaScale_iff
#print axioms ArithCoh.Archimedean.complexFibreIntegratedDbarOperator_areaScale_apply

/-! Recheck after successful true-graph CI run 38081497461 and fix explicit alpha\nparameter scope and graph-membership fst witness reductions. -/

/-! Focused rebuild after confirmed graph kernel pass and proof irrelevance normalization in the domain equivalence. -/
