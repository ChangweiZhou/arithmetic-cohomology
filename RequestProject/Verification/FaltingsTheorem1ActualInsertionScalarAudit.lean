import RequestProject.Faltings.Calculus.Theorem1ActualInsertionScalarDefect

/-!
Focused original geometric determinant-insertion base-change and exact
coordinate-norm scalar audit. Both original H1/torsion and the graded
crossing sign are retained by the imported DRR map.
No full Faltings isometry or GAGA metric bridge is asserted.
Requires pinned Lean toolchain and Mathlib cache before acceptance.
-/

#check ArithCoh.DRR.Divisor.arithmeticInsertion
#check ArithCoh.DRR.InsertionMaps.extensionInsertion_square

#print axioms ArithCoh.Faltings.Calculus.arithmeticInsertion_fieldExtension
#print axioms ArithCoh.Faltings.Calculus.arithmeticInsertion_fieldExtension_tmul
#print axioms ArithCoh.Faltings.Calculus.actualInsertion_coordinate_norm_defect
#print axioms ArithCoh.Faltings.Calculus.actualInsertion_gradedSign_norm
