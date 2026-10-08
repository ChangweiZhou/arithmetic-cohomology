import RequestProject.Parshin.PrymTripodGreen.GreenSolver
import RequestProject.Parshin.PrymTripodGreen.SpectralSums

/-! Diagonals and edge resistances of the actual full tripod Green kernel. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.PrymTripodGreen
open PrymCoverDiagnostics

theorem vertexCharacter_center (k g : TripodDeck) :
    vertexCharacter k (Sum.inl g) = tripodCharacter k g := rfl

theorem vertexCharacter_tail (k : TripodDeck) (i : Fin 3) (t : Fin 4 × Fin 4) :
    vertexCharacter k (Sum.inr (i,t)) =
      if tripodCoordinate k i = 0 then tripodCharacter k (tailLift i t 0) else 0 := by
  change (∑ h : Fin 4, tripodCharacter k (tailLift i t h)) / 4 = _
  rw [tripodCharacter_tail_sum]
  split_ifs <;> ring

theorem vertexCharacter_incident (k g : TripodDeck) (i : Fin 3) :
    vertexCharacter k (Sum.inr (i,tailProjection i g)) =
      if tripodCoordinate k i = 0 then tripodCharacter k g else 0 :=
  character_coordinate_average k i g

theorem greenKernel_center_diagonal (ell : Fin 3 → ℝ) (g : TripodDeck) :
    greenKernel ell (Sum.inl g) (Sum.inl g) = spectralTotal ell / 64 := by
  unfold greenKernel spectralTotal
  simp only [vertexCharacter_center, tailDiagonal, add_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_assoc, ← pow_two, tripodCharacter_sq, mul_one]

theorem greenKernel_tail_diagonal (ell : Fin 3 → ℝ) (i : Fin 3)
    (t : Fin 4 × Fin 4) :
    greenKernel ell (Sum.inr (i,t)) (Sum.inr (i,t)) =
      spectralTail ell i / 64 + ell i / 4 := by
  unfold greenKernel spectralTail
  simp only [vertexCharacter_tail, tailDiagonal, if_true]
  congr 2
  apply Finset.sum_congr rfl
  intro k _
  split_ifs
  · rw [mul_assoc, ← pow_two, tripodCharacter_sq, mul_one]
  · ring

theorem greenKernel_incident (ell : Fin 3 → ℝ) (g : TripodDeck) (i : Fin 3) :
    greenKernel ell (Sum.inl g) (Sum.inr (i,tailProjection i g)) =
      spectralTail ell i / 64 := by
  unfold greenKernel spectralTail
  simp only [vertexCharacter_center, vertexCharacter_incident, tailDiagonal, add_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  split_ifs
  · rw [mul_assoc, ← pow_two, tripodCharacter_sq, mul_one]
  · ring

def edgeResistance (ell : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  (16 * ell i + spectralTotal ell - spectralTail ell i) / 64

/-- Every edge endpoint resistance is derived from the solved fullgraph
Poisson system, including its tail charge. -/
theorem tripodResistance_edge (ell : Fin 3 → ℝ) (g : TripodDeck) (i : Fin 3) :
    tripodResistance ell (Sum.inl g) (Sum.inr (i,tailProjection i g)) =
      edgeResistance ell i := by
  unfold tripodResistance edgeResistance
  rw [greenKernel_center_diagonal, greenKernel_tail_diagonal, greenKernel_incident]
  ring

theorem edgeResistance_zero_closed (ell : Fin 3 → ℝ) (hell : ∀ i, 0 < ell i) :
    edgeResistance ell 0 = tripodEdgeResistanceExpression (ell 0) (ell 1) (ell 2) := by
  have ht := spectralTail_zero_add_eq_tripodFa ell hell
  unfold edgeResistance tripodEdgeResistanceExpression
  rw [spectralTotal_eq_tripodF0 ell hell]
  linarith

theorem edgeResistance_one_closed (ell : Fin 3 → ℝ) (hell : ∀ i, 0 < ell i) :
    edgeResistance ell 1 = tripodEdgeResistanceExpression (ell 1) (ell 0) (ell 2) := by
  have ht := spectralTail_one_add_eq_tripodFa ell hell
  unfold edgeResistance tripodEdgeResistanceExpression
  rw [spectralTotal_eq_tripodF0 ell hell]
  have hs : tripodF0 (ell 0) (ell 1) (ell 2) = tripodF0 (ell 1) (ell 0) (ell 2) := by
    unfold tripodF0
    ring
  rw [hs]
  linarith

theorem edgeResistance_two_closed (ell : Fin 3 → ℝ) (hell : ∀ i, 0 < ell i) :
    edgeResistance ell 2 = tripodEdgeResistanceExpression (ell 2) (ell 0) (ell 1) := by
  have ht := spectralTail_two_add_eq_tripodFa ell hell
  unfold edgeResistance tripodEdgeResistanceExpression
  rw [spectralTotal_eq_tripodF0 ell hell]
  have hs : tripodF0 (ell 0) (ell 1) (ell 2) = tripodF0 (ell 2) (ell 0) (ell 1) := by
    unfold tripodF0
    ring
  rw [hs]
  linarith

end ArithCoh.Parshin.PrymTripodGreen
