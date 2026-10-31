import RequestProject.Theta.Core.Statements

/-! Axiom audit for milestone T0 (statement files `Theta/Core/{Sections,Marking,Statements}`).
Not a `module`: `#print axioms` is not allowed in module files. -/

-- Sections.lean
#print axioms ArithCoh.Theta.junkFreeSpace
#print axioms ArithCoh.Theta.lineSectionSpace
#print axioms ArithCoh.Theta.lineSectionSpace_le_junkFreeSpace
#print axioms ArithCoh.Theta.mem_lineSectionSpace_iff_analyticOnNhd
#print axioms ArithCoh.Theta.analyticOnNhd_of_mem_complexGroupoid
#print axioms ArithCoh.Theta.LineCocycle
#print axioms ArithCoh.Theta.LineCocycle.sections
#print axioms ArithCoh.Theta.LineCocycle.h0
#print axioms ArithCoh.Theta.canonicalCocycle
#print axioms ArithCoh.Theta.canonicalCocycle_coeff_of_mem
#print axioms ArithCoh.Theta.holForms
#print axioms ArithCoh.Theta.genus
#print axioms ArithCoh.Theta.genus_eq_finrank
#print axioms ArithCoh.Theta.genus_eq_h0_canonical
#print axioms ArithCoh.Theta.mem_holForms_iff
#print axioms ArithCoh.Theta.holForms_eq_zero_off_target
#print axioms ArithCoh.Theta.holForms_eq_inf
#print axioms ArithCoh.Theta.holForms_le_differentialSpace
#print axioms ArithCoh.Theta.holFormToDifferential
#print axioms ArithCoh.Theta.coefficient_holFormToDifferential
#print axioms ArithCoh.Theta.differentialToHolForm
#print axioms ArithCoh.Theta.differentialToHolForm_apply_of_mem
#print axioms ArithCoh.Theta.differentialToHolForm_holFormToDifferential
#print axioms ArithCoh.Theta.transition_analyticOnNhd
#print axioms ArithCoh.Archimedean.AtlasPort.LineAtlas.holSections
#print axioms ArithCoh.Archimedean.AtlasPort.LineAtlas.h0
#print axioms ArithCoh.Theta.LineCocycle.toLineAtlas
#print axioms ArithCoh.Theta.LineCocycle.toLineAtlas_ι
#print axioms ArithCoh.Theta.LineCocycle.toLineAtlas_chart
#print axioms ArithCoh.Theta.LineCocycle.toLineAtlas_coeff
#print axioms ArithCoh.Theta.LineCocycle.holSections_toLineAtlas
#print axioms ArithCoh.Theta.LineCocycle.h0_toLineAtlas
#print axioms ArithCoh.Theta.genus_eq_h0_toLineAtlas

-- Marking.lean
#print axioms ArithCoh.Theta.ChartLoop
#print axioms ArithCoh.Theta.ImmersedLoop
#print axioms ArithCoh.Theta.EmbeddedLoop
#print axioms ArithCoh.Theta.chartChain_integral_smul
#print axioms ArithCoh.Theta.chartChainIntegral
#print axioms ArithCoh.Theta.chainIntegral
#print axioms ArithCoh.Theta.chainIntegral_apply
#print axioms ArithCoh.Theta.chartChainIntegral_differentialToHolForm
#print axioms ArithCoh.Theta.chainIntegral_differentialToHolForm
#print axioms ArithCoh.Theta.ChartPartition
#print axioms ArithCoh.Theta.formInner
#print axioms ArithCoh.Theta.SymplecticMarking
#print axioms ArithCoh.Theta.SymplecticMarking.A
#print axioms ArithCoh.Theta.SymplecticMarking.B
#print axioms ArithCoh.Theta.SymplecticMarking.holo_alt'
#print axioms ArithCoh.Theta.IsNormalizedPeriodMatrix
#print axioms ArithCoh.Theta.periodMatrix
#print axioms ArithCoh.Theta.periodMatrix_spec

-- Statements.lean
#print axioms ArithCoh.Theta.NormalizedBasisExists
#print axioms ArithCoh.Theta.RiemannBilinear
#print axioms ArithCoh.Theta.GenusEqMarkingCard
#print axioms ArithCoh.Theta.periodMatrix_spec_of_normalizedBasisExists
#print axioms ArithCoh.Theta.RiemannBilinear.isSiegel
#print axioms ArithCoh.Theta.SpinData
#print axioms ArithCoh.Theta.SpinLiftPeriodic
#print axioms ArithCoh.Theta.spinQuadraticOf
#print axioms ArithCoh.Theta.spinQuadratic
#print axioms ArithCoh.Theta.IsSpinCharacteristic
#print axioms ArithCoh.Theta.SpinThetaVanishing
#print axioms ArithCoh.Theta.isSpinCharacteristic_iff
#print axioms ArithCoh.Theta.existsUnique_isSpinCharacteristic

-- The statement types, for the record.
#check @ArithCoh.Theta.LineCocycle.h0_toLineAtlas
#check @ArithCoh.Theta.holForms_eq_inf
#check @ArithCoh.Theta.SymplecticMarking.inner_eq
#check @ArithCoh.Theta.SymplecticMarking.generates
#check @ArithCoh.Theta.SpinThetaVanishing
