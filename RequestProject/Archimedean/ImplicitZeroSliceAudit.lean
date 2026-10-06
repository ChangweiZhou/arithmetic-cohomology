import RequestProject.Archimedean.ImplicitZeroSliceChart

/-!
Named declaration and axiom audit for the generic topological zero-slice
adapter. Its only geometric input is an actual open partial homeomorphism.
The supplied basepoint only makes the inverse total outside its open target;
it is not used to claim ambient zero-fibre membership there.
-/

#check @ArithCoh.Archimedean.ImplicitZeroSlice
#check @ArithCoh.Archimedean.implicitZeroSlice_coordinates
#check @ArithCoh.Archimedean.implicitZeroSliceInverse
#check @ArithCoh.Archimedean.implicitZeroSliceInverse_val
#check @ArithCoh.Archimedean.implicitZeroSliceInverse_of_notMem
#check @ArithCoh.Archimedean.implicitZeroSliceChart
#check @ArithCoh.Archimedean.implicitZeroSliceChart_source
#check @ArithCoh.Archimedean.implicitZeroSliceChart_target
#check @ArithCoh.Archimedean.implicitZeroSliceChart_mem_source
#check @ArithCoh.Archimedean.implicitZeroSliceChart_mem_target
#check @ArithCoh.Archimedean.implicitZeroSliceChart_apply
#check @ArithCoh.Archimedean.implicitZeroSliceChart_symm_apply_val
#check @ArithCoh.Archimedean.implicitZeroSliceChart_left_inv
#check @ArithCoh.Archimedean.implicitZeroSliceChart_right_inv
#check @ArithCoh.Archimedean.implicitZeroSliceChart_open_source
#check @ArithCoh.Archimedean.implicitZeroSliceChart_open_target
#check @ArithCoh.Archimedean.implicitZeroSliceChart_center_mem_source
#check @ArithCoh.Archimedean.implicitZeroSliceChart_center_mem_target

#print axioms ArithCoh.Archimedean.ImplicitZeroSlice
#print axioms ArithCoh.Archimedean.implicitZeroSlice_coordinates
#print axioms ArithCoh.Archimedean.implicitZeroSliceInverse
#print axioms ArithCoh.Archimedean.implicitZeroSliceInverse_val
#print axioms ArithCoh.Archimedean.implicitZeroSliceInverse_of_notMem
#print axioms ArithCoh.Archimedean.implicitZeroSliceChart
#print axioms ArithCoh.Archimedean.implicitZeroSliceChart_source
#print axioms ArithCoh.Archimedean.implicitZeroSliceChart_target
#print axioms ArithCoh.Archimedean.implicitZeroSliceChart_mem_source
#print axioms ArithCoh.Archimedean.implicitZeroSliceChart_mem_target
#print axioms ArithCoh.Archimedean.implicitZeroSliceChart_apply
#print axioms ArithCoh.Archimedean.implicitZeroSliceChart_symm_apply_val
#print axioms ArithCoh.Archimedean.implicitZeroSliceChart_left_inv
#print axioms ArithCoh.Archimedean.implicitZeroSliceChart_right_inv
#print axioms ArithCoh.Archimedean.implicitZeroSliceChart_open_source
#print axioms ArithCoh.Archimedean.implicitZeroSliceChart_open_target
#print axioms ArithCoh.Archimedean.implicitZeroSliceChart_center_mem_source
#print axioms ArithCoh.Archimedean.implicitZeroSliceChart_center_mem_target
