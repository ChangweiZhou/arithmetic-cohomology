import FaltingsLambdaMetricWord

/-! # Audit for M5f (Λ lane): word independence (T1-W) and insertion at any word (T1-iii)

Axiom check of every public result of rr/FaltingsLambdaWordCore.lean,
rr/FaltingsLambdaDetFunctor.lean, rr/FaltingsLambdaWordMoves.lean,
rr/FaltingsLambdaWordIndependence.lean and rr/FaltingsLambdaMetricWord.lean. Expected:
`[propext, Classical.choice, Quot.sound]` only (no `sorryAx`, no new axiom). The two isolated
inputs `FaltingsLambdaHorizontalSwap` and `FaltingsLambdaHorizontalLiftNatural` are Props
(definitions), and appear only as hypotheses.
-/

-- generic word combinatorics
#print axioms ArithCoh.Faltings.LambdaWord.WordMoveSystem.IsMove.preserves
#print axioms ArithCoh.Faltings.LambdaWord.WordMoveSystem.exists_move_keepWord
#print axioms ArithCoh.Faltings.LambdaWord.WordMoveSystem.exists_move_perm
#print axioms ArithCoh.Faltings.LambdaWord.WordMoveSystem.exists_zigzag
#print axioms ArithCoh.Faltings.LambdaWord.WordMoveSystem.word_independent
-- determinant functoriality
#print axioms ArithCoh.Faltings.LambdaWord.faltingsLambdaDet_trans
#print axioms ArithCoh.Faltings.LambdaWord.faltingsLambdaDet_refl
#print axioms ArithCoh.Faltings.LambdaWord.faltingsLambdaDet_symm
-- the moves
#print axioms ArithCoh.Faltings.RiemannRochConstruction.faltingsLambdaWordSystem
#print axioms ArithCoh.Faltings.RiemannRochConstruction.faltingsLambdaWordDet_trans_apply
-- word independence
#print axioms ArithCoh.Faltings.RiemannRochConstruction.faltingsLambdaWordDrop_det
#print axioms ArithCoh.Faltings.RiemannRochConstruction.faltingsLambdaWord_drop_isometry
#print axioms ArithCoh.Faltings.RiemannRochConstruction.FaltingsLambdaMetric.move_isometry
#print axioms ArithCoh.Faltings.RiemannRochConstruction.FaltingsLambdaMetric.word_independent
#print axioms ArithCoh.Faltings.RiemannRochConstruction.FaltingsLambdaMetric.N_word_independent
-- the refined interface, T1-iii, the instance
#print axioms ArithCoh.Faltings.RiemannRochConstruction.FaltingsLambdaMetric.toWord
#print axioms ArithCoh.Faltings.RiemannRochConstruction.FaltingsLambdaMetricWord.insert_horizontal
#print axioms ArithCoh.Faltings.RiemannRochConstruction.FaltingsLambdaMetricWord.insert_vertical
#print axioms ArithCoh.Faltings.RiemannRochConstruction.faltingsLambdaFoldMetricWord
