import RequestProject.Parshin.PrymTripodGreen.Resistance
import RequestProject.Parshin.PrymTripodGreen.Parseval
import RequestProject.Parshin.PrymTripodGreen.EdgeIntegral

/-! Resistance-gradient sum of the actual 112-vertex network.
Tau is expressed by the standard edge interpolation formula using the
solved endpoint resistances, rather than a prescribed closed value. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.PrymTripodGreen
open PrymCoverDiagnostics

def gradientConstant (ell : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  16 * ell i + spectralTail ell i - spectralTotal ell

def gradientCoefficient (ell : Fin 3 → ℝ) (i : Fin 3) (y k : TripodDeck) : ℝ :=
  (if k = 0 then gradientConstant ell i else 0) +
    2 * (if tripodCoordinate k i = 0 then 0 else
      reciprocalWeight ell k * tripodCharacter k y)

theorem resistance_gradient_expansion (ell : Fin 3 → ℝ) (i : Fin 3)
    (y g : TripodDeck) :
    tripodResistance ell (Sum.inr (i,tailProjection i g)) (Sum.inl y) -
      tripodResistance ell (Sum.inl g) (Sum.inl y) =
        (∑ k : TripodDeck, gradientCoefficient ell i y k * tripodCharacter k g) / 64 := by
  have hsum : (∑ k : TripodDeck, gradientCoefficient ell i y k * tripodCharacter k g) =
      gradientConstant ell i + 2 * (∑ k : TripodDeck,
        if tripodCoordinate k i = 0 then 0 else
          reciprocalWeight ell k * tripodCharacter k g * tripodCharacter k y) := by
    unfold gradientCoefficient
    simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, tripodCharacter_zero, mul_one]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    split_ifs <;> ring
  rw [hsum]
  unfold tripodResistance
  rw [greenKernel_tail_diagonal, greenKernel_center_diagonal, greenKernel_center_diagonal]
  have hx : greenKernel ell (Sum.inl g) (Sum.inl y) -
      greenKernel ell (Sum.inr (i,tailProjection i g)) (Sum.inl y) =
      (∑ k : TripodDeck, if tripodCoordinate k i = 0 then 0 else
        reciprocalWeight ell k * tripodCharacter k g * tripodCharacter k y) / 64 := by
    unfold greenKernel
    simp only [vertexCharacter_center, vertexCharacter_incident, tailDiagonal, add_zero]
    rw [← sub_div, ← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    split_ifs <;> ring
  unfold gradientConstant
  linarith [hx]

theorem gradientCoefficient_square_sum (ell : Fin 3 → ℝ) (i : Fin 3)
    (y : TripodDeck) :
    (∑ k : TripodDeck, (gradientCoefficient ell i y k)^2) =
      (gradientConstant ell i)^2 + 4 * (∑ k : TripodDeck,
        if tripodCoordinate k i = 0 then 0 else (reciprocalWeight ell k)^2) := by
  have ht (k : TripodDeck) : (gradientCoefficient ell i y k)^2 =
      (if k = 0 then (gradientConstant ell i)^2 else 0) +
        4 * (if tripodCoordinate k i = 0 then 0 else (reciprocalWeight ell k)^2) := by
    by_cases hk : k = 0
    · subst k
      simp [gradientCoefficient, tripodCoordinate]
    · unfold gradientCoefficient
      by_cases hi : tripodCoordinate k i = 0
      · simp only [if_neg hk, if_pos hi, zero_add]
        ring
      · simp only [if_neg hk, if_neg hi, zero_add, mul_pow, tripodCharacter_sq]
        ring
  simp_rw [ht]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  simp

theorem resistance_gradient_square_sum (ell : Fin 3 → ℝ) (i : Fin 3)
    (y : TripodDeck) :
    (∑ g : TripodDeck,
      (tripodResistance ell (Sum.inr (i,tailProjection i g)) (Sum.inl y) -
        tripodResistance ell (Sum.inl g) (Sum.inl y))^2 / ell i) =
      ((gradientConstant ell i)^2 + 4 * (∑ k : TripodDeck,
        if tripodCoordinate k i = 0 then 0 else (reciprocalWeight ell k)^2)) /
          (64 * ell i) := by
  simp_rw [resistance_gradient_expansion, div_pow, div_div]
  rw [← Finset.sum_div, tripod_parseval, gradientCoefficient_square_sum]
  ring

def tripodTau (ell : Fin 3 → ℝ) (y : TripodDeck) : ℝ :=
  (1/4) * ∑ e : TripodEdge,
    ((tripodResistance ell (tripodSource e) (Sum.inl y) -
      tripodResistance ell (tripodTarget e) (Sum.inl y))^2 / ell e.1 +
      ell e.1 / 3 *
        (1 - tripodResistance ell (tripodSource e) (tripodTarget e) / ell e.1)^2)

def tripodTauIntegral (ell : Fin 3 → ℝ) (y : TripodDeck) : ℝ :=
  (1/4) * ∑ e : TripodEdge,
    ∫ x : ℝ in 0..ell e.1,
      (deriv (edgeResistanceInterpolation
        (tripodResistance ell (tripodSource e) (Sum.inl y))
        (tripodResistance ell (tripodTarget e) (Sum.inl y))
        (ell e.1) (tripodResistance ell (tripodSource e) (tripodTarget e))) x)^2

/-- The edge formula integrates an actual polynomial derivative with the
proved network endpoint resistances. Continuous resistance interpolation
and admissible-measure realization remain separate geometric foundations. -/
theorem tripodTauIntegral_eq (ell : Fin 3 → ℝ) (hell : ∀ i, 0 < ell i)
    (y : TripodDeck) : tripodTauIntegral ell y = tripodTau ell y := by
  unfold tripodTauIntegral tripodTau
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  rw [edgeResistanceInterpolation_deriv_energy _ _ _ _ (hell e.1)]
  ring

theorem tripodTau_spectral (ell : Fin 3 → ℝ) (hell : ∀ i, 0 < ell i)
    (y : TripodDeck) :
    tripodTau ell y =
      (∑ i : Fin 3, (gradientConstant ell i)^2 / ell i) / 256 +
        spectralTotal ell / 64 +
        (16/3) * (∑ i : Fin 3, (ell i - edgeResistance ell i)^2 / ell i) := by
  have hgradEdge (i : Fin 3) :
      (∑ g : TripodDeck,
        (tripodResistance ell (Sum.inl g) (Sum.inl y) -
          tripodResistance ell (Sum.inr (i,tailProjection i g)) (Sum.inl y))^2 / ell i) =
      ((gradientConstant ell i)^2 + 4 * (∑ k : TripodDeck,
        if tripodCoordinate k i = 0 then 0 else (reciprocalWeight ell k)^2)) /
          (64 * ell i) := by
    calc
      _ = ∑ g : TripodDeck,
          (tripodResistance ell (Sum.inr (i,tailProjection i g)) (Sum.inl y) -
            tripodResistance ell (Sum.inl g) (Sum.inl y))^2 / ell i := by
        apply Finset.sum_congr rfl
        intro g _
        ring
      _ = _ := resistance_gradient_square_sum ell i y
  unfold tripodTau
  rw [Fintype.sum_prod_type]
  simp only [tripodSource, tripodTarget, Finset.sum_add_distrib]
  simp_rw [hgradEdge, tripodResistance_edge]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, nsmul_eq_mul]
  norm_num only
  have hterm (i : Fin 3) :
      ell i / 3 * (1 - edgeResistance ell i / ell i)^2 =
        (ell i - edgeResistance ell i)^2 / (3 * ell i) := by
    field_simp [(hell i).ne']
  simp_rw [hterm]
  have hgrad := spectral_gradient_sum ell hell
  have hsplit : (∑ i : Fin 3,
      ((gradientConstant ell i)^2 + 4 * (∑ k : TripodDeck,
        if tripodCoordinate k i = 0 then 0 else (reciprocalWeight ell k)^2)) /
          (64 * ell i)) =
      (∑ i : Fin 3, (gradientConstant ell i)^2 / ell i) / 64 +
        spectralTotal ell / 16 := by
    calc
      _ = (∑ i : Fin 3, (gradientConstant ell i)^2 / ell i) / 64 +
          (∑ i : Fin 3, (∑ k : TripodDeck,
            if tripodCoordinate k i = 0 then 0 else (reciprocalWeight ell k)^2) /
              ell i) / 16 := by
        rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by rw [hgrad]
  rw [hsplit]
  have hsecond : (∑ i : Fin 3, (64:ℝ) *
      ((ell i - edgeResistance ell i)^2 / (3 * ell i))) =
      (64/3) * ∑ i : Fin 3, (ell i - edgeResistance ell i)^2 / ell i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hsecond]
  ring

theorem gradientConstant_zero_closed (ell : Fin 3 → ℝ) (hell : ∀ i, 0 < ell i) :
    gradientConstant ell 0 = ell 0 + tripodFa (ell 0) (ell 1) (ell 2) -
      tripodF0 (ell 0) (ell 1) (ell 2) := by
  have h := spectralTail_zero_add_eq_tripodFa ell hell
  unfold gradientConstant
  rw [spectralTotal_eq_tripodF0 ell hell]
  linarith

theorem gradientConstant_one_closed (ell : Fin 3 → ℝ) (hell : ∀ i, 0 < ell i) :
    gradientConstant ell 1 = ell 1 + tripodFa (ell 1) (ell 0) (ell 2) -
      tripodF0 (ell 0) (ell 1) (ell 2) := by
  have h := spectralTail_one_add_eq_tripodFa ell hell
  unfold gradientConstant
  rw [spectralTotal_eq_tripodF0 ell hell]
  linarith

theorem gradientConstant_two_closed (ell : Fin 3 → ℝ) (hell : ∀ i, 0 < ell i) :
    gradientConstant ell 2 = ell 2 + tripodFa (ell 2) (ell 0) (ell 1) -
      tripodF0 (ell 0) (ell 1) (ell 2) := by
  have h := spectralTail_two_add_eq_tripodFa ell hell
  unfold gradientConstant
  rw [spectralTotal_eq_tripodF0 ell hell]
  linarith

/-- The former closed rational formula is now derived from all actual
network endpoint resistances and Walsh Parseval, for every positive length
vector and every central reference vertex. -/
theorem tripodTau_eq_closed (ell : Fin 3 → ℝ) (hell : ∀ i, 0 < ell i)
    (y : TripodDeck) : tripodTau ell y = tripodClosedTau (ell 0) (ell 1) (ell 2) := by
  rw [tripodTau_spectral ell hell y]
  simp only [Fin.sum_univ_three]
  rw [gradientConstant_zero_closed ell hell, gradientConstant_one_closed ell hell,
    gradientConstant_two_closed ell hell, spectralTotal_eq_tripodF0 ell hell,
    edgeResistance_zero_closed ell hell, edgeResistance_one_closed ell hell,
    edgeResistance_two_closed ell hell]
  unfold tripodClosedTau
  ring

end ArithCoh.Parshin.PrymTripodGreen
