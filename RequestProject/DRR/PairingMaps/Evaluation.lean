module

public import RequestProject.DRR.PairingMaps.EvaluationCore

public import RequestProject.DRR.InsertionMaps.Tensor

/-!
# Actual cross-effect cancellation of insertion lines

For an actual insertion `i : A ⊗ C ≃ B`, evaluation constructs
`A ⊗ Bᵛ ≃ Cᵛ`. For a second insertion `j : D ⊗ F ≃ E`,
evaluation constructs `Dᵛ ⊗ E ≃ F`. Their tensor product is the
negative-divisor cross-effect map. No Picard equality or chosen generator
is used. These are ordinary line maps. Graded signs inside the supplied
insertions are retained. Compatibility of these ordinary tensor symmetries
with the complete graded determinant functor remains a separate obligation.
-/

