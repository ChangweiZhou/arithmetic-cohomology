import RequestProject.Deligne.VirtualObjects

/-! Axiom audit for Deligne D2b: locally constant degrees and signs, determinant functors
(Deligne 4.3) abstractly, and the universal Picard category `V(Vect)` with `det` factoring
through it. -/

open ArithCoh.Deligne ArithCoh.Deligne.VObj CategoryTheory

#print axioms sgn_add
#print axioms sgn_congr
#print axioms sgn_const
#print axioms sgn_mul_self
#print axioms sgn_sq
#print axioms GrLine.isPicard
#print axioms GrLine.epsilon
#print axioms lemma_4_8
#print axioms detData
#print axioms genData
#print axioms isPicardV
#print axioms lift
#print axioms liftMapAux_sound
#print axioms lift_unique
#print axioms detV
#print axioms detV_obj_gen
