import RequestProject.Archimedean.ComplexFibreAreaScalingSmoothUnitary

/-!
M2 independently check actual positive-area-density smooth complex unitary,
its exact norm and literal smooth dbar scaling. Constructor grouping has been repaired after the first failed CI; the
pinned kernel must now check the actual smooth unitary rather than
accepting a source-only claim. This audit does NOT
claim the completed Hilbert space or Laplacian eigenvalue rescaling.
-/

#check @ArithCoh.Archimedean.complexFibreLineEnergySectionAreaScaleEquiv_norm
#check @ArithCoh.Archimedean.complexFibreLineEnergySectionAreaScaleUnitary
#check @ArithCoh.Archimedean.complexFibreLineEnergySectionAreaScaleUnitary_apply
#check @ArithCoh.Archimedean.complexFibreLineL2SmoothDbar_areaScaleUnitary

#print axioms ArithCoh.Archimedean.complexFibreLineEnergySectionAreaScaleEquiv_norm
#print axioms ArithCoh.Archimedean.complexFibreLineEnergySectionAreaScaleUnitary
#print axioms ArithCoh.Archimedean.complexFibreLineEnergySectionAreaScaleUnitary_apply
#print axioms ArithCoh.Archimedean.complexFibreLineL2SmoothDbar_areaScaleUnitary
