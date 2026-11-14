import RequestProject.Jorgenson.Surface.PaperJTorus

/-! Axiom audit for the paper-normalized J (Phase 0 items 2–3). -/

-- core: rescaling, scaling lemma, paperJ, the M8 shift
#print axioms ArithCoh.Archimedean.AtlasPort.PaperJ.rescaledZeta_hasDerivAt
#print axioms ArithCoh.Archimedean.AtlasPort.PaperJ.scaledSpectralZeta_eq_tsum
#print axioms ArithCoh.Archimedean.AtlasPort.PaperJ.log_scaledZetaDeterminant
#print axioms ArithCoh.Archimedean.AtlasPort.PaperJ.scaledZetaDeterminant_eq_rpow
#print axioms ArithCoh.Archimedean.AtlasPort.PaperJ.paperLogDet_eq
#print axioms ArithCoh.Archimedean.AtlasPort.PaperJ.paperJ_eq_naiveJ_add
#print axioms ArithCoh.Archimedean.AtlasPort.PaperJ.paperJ_eq_naiveJ_sub_four_log_two
#print axioms ArithCoh.Jorgenson.Theta.thetaCharNormSq_zero
#print axioms ArithCoh.Jorgenson.Theta.thetaCharNormSq_genus_zero
-- transfer
#print axioms ArithCoh.Archimedean.AtlasPort.PaperJ.eqOn_puncturedHalfPlane
#print axioms ArithCoh.Archimedean.AtlasPort.PaperJ.transfer_logDet
#print axioms ArithCoh.Archimedean.AtlasPort.PaperJ.transfer_zetaZero
#print axioms ArithCoh.Archimedean.AtlasPort.PaperJ.transfer_vol
#print axioms ArithCoh.Archimedean.AtlasPort.PaperJ.summable_of_match
#print axioms ArithCoh.Archimedean.AtlasPort.PaperJ.scaledSpectralZeta_eq_of_match
-- explicit spectra, residues, genus-one theta
#print axioms ArithCoh.Archimedean.AtlasPort.PaperJ.sphereScalar_tsum
#print axioms ArithCoh.Archimedean.AtlasPort.PaperJ.sphereSpinor_tsum
#print axioms ArithCoh.Archimedean.AtlasPort.PaperJ.sphereZetaContinued_residue_one
#print axioms ArithCoh.Archimedean.AtlasPort.PaperJ.originalEllipticScalarZeta_residue_one
#print axioms ArithCoh.Archimedean.AtlasPort.PaperJ.thetaCharNormSq_genusOne
#print axioms ArithCoh.Archimedean.AtlasPort.PaperJ.p1_scalar_of_spectrum
#print axioms ArithCoh.Archimedean.AtlasPort.PaperJ.p1_spin_of_spectrum
#print axioms ArithCoh.Archimedean.AtlasPort.PaperJ.torus_scalar_of_spectrum
#print axioms ArithCoh.Archimedean.AtlasPort.PaperJ.torus_spin_of_spectrum
-- abstract normalization tests
#print axioms ArithCoh.Archimedean.AtlasPort.PaperJ.paperJ_P1_of_spectrum
#print axioms ArithCoh.Archimedean.AtlasPort.PaperJ.paperJ_torus_of_spectrum
-- surfaces and plumbing
#print axioms ArithCoh.Archimedean.AtlasPort.PaperJ.surface_same_area
#print axioms ArithCoh.Archimedean.AtlasPort.PaperJ.surface_spin_metric
#print axioms ArithCoh.Archimedean.AtlasPort.PaperJ.surfacePaperJ_eq
#print axioms ArithCoh.Archimedean.AtlasPort.PaperJ.plumbingSpinZetaDeterminant_pos
#print axioms ArithCoh.Archimedean.AtlasPort.PaperJ.plumbingSpinPaperLogDet_eq
#print axioms ArithCoh.Archimedean.AtlasPort.PaperJ.plumbingPaperJ_eq
#print axioms ArithCoh.Archimedean.AtlasPort.PaperJ.plumbing_same_area
#print axioms ArithCoh.Archimedean.AtlasPort.PaperJ.plumbing_spin_metric
-- concrete P¹ (two charts, µ_ah, O(−1)) and test (a)
#print axioms ArithCoh.Archimedean.AtlasPort.PaperJ.P1.invHomeomorph
#print axioms ArithCoh.Archimedean.AtlasPort.PaperJ.P1.p1Atlas
#print axioms ArithCoh.Archimedean.AtlasPort.PaperJ.P1.p1RoundMetric
#print axioms ArithCoh.Archimedean.AtlasPort.PaperJ.P1.p1Spin
#print axioms ArithCoh.Archimedean.AtlasPort.PaperJ.P1.p1_spinLine_coeff
#print axioms ArithCoh.Archimedean.AtlasPort.PaperJ.P1.p1_spin_metric_weight
#print axioms ArithCoh.Archimedean.AtlasPort.PaperJ.P1.p1PaperJ_eq_a0
-- concrete flat torus (four charts, flat metric, three even spin characters) and test (b)
#print axioms ArithCoh.Archimedean.AtlasPort.PaperJ.Torus.circle_local_translation
#print axioms ArithCoh.Archimedean.AtlasPort.PaperJ.Torus.torusTransition_locally
#print axioms ArithCoh.Archimedean.AtlasPort.PaperJ.Torus.torusAtlas
#print axioms ArithCoh.Archimedean.AtlasPort.PaperJ.Torus.torusFlatMetric
#print axioms ArithCoh.Archimedean.AtlasPort.PaperJ.Torus.torusSpin
#print axioms ArithCoh.Archimedean.AtlasPort.PaperJ.Torus.torus_spin_metric_weight
#print axioms ArithCoh.Archimedean.AtlasPort.PaperJ.Torus.flatTorusPaperJ_eq
