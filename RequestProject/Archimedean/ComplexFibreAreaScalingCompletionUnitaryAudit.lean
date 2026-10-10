import RequestProject.Archimedean.ComplexFibreAreaScalingCompletionUnitary

/-!
M2 original Hilbert completion unitary audit, independent of spectral
eigenvalue assumptions. The completed map is constructed via the
accepted dense original L2 embedding and Mathlib's dense-extension API.
No dbar graph equality, actual Laplacian scaling or Quillen isometry
is asserted by these declarations.
-/

#check @ArithCoh.Archimedean.complexFibreAreaScaledEmbeddings_norm
#check @ArithCoh.Archimedean.complexFibreLineL2AreaScaleUnitary
#check @ArithCoh.Archimedean.complexFibreLineL2AreaScaleUnitary_onSmooth

#print axioms ArithCoh.Archimedean.complexFibreAreaScaledEmbeddings_norm
#print axioms ArithCoh.Archimedean.complexFibreLineL2AreaScaleUnitary
#print axioms ArithCoh.Archimedean.complexFibreLineL2AreaScaleUnitary_onSmooth

/-! Recheck source identical to the 2026-10-10 verified main producer;
    the local branch retained the original separate audit workflow. -/
