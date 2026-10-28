import RequestProject.Deligne.Lemma48

/-! Axiom audit for Deligne D2 (§4): graded lines as a commutative Picard category with the
Koszul rule, `det` as a determinant functor (4.3(a)–(d), 4.3.1, 4.9), and Lemma 4.8. -/

open ArithCoh.Deligne ArithCoh.Deligne.GrLine CategoryTheory

#print axioms GrLine.isPicard
#print axioms GrLine.epsilon
#print axioms GrLine.koz_mul_koz
#print axioms detGrMap_refl
#print axioms detGrMap_trans
#print axioms detGrMap_neg
#print axioms sigma_natural
#print axioms sigma_assoc
#print axioms sigma_comm
#print axioms sigma_right
#print axioms sigma_left
#print axioms GrLine.tensorμ_apply
#print axioms lemma_4_8
