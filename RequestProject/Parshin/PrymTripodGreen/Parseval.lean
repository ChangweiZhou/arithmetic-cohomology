module
public import RequestProject.Parshin.PrymTripodGreen.FourierBasis

/-! Exact Parseval on the actual 64-center basis. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
@[expose] public section
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.PrymTripodGreen
open PrymCoverDiagnostics

theorem character_synthesis_coefficient (a : TripodDeck → ℝ) (k : TripodDeck) :
    ∑ g : TripodDeck, tripodCharacter k g *
      (∑ j : TripodDeck, a j * tripodCharacter j g) = 64 * a k := by
  calc
    _ = ∑ j : TripodDeck, a j *
        (∑ g : TripodDeck, tripodCharacter k g * tripodCharacter j g) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro g _
      ring
    _ = _ := by
      simp_rw [tripodCharacter_orthogonality]
      simp [mul_ite]
      ring

theorem tripod_parseval (a : TripodDeck → ℝ) :
    (∑ g : TripodDeck, (∑ k : TripodDeck, a k * tripodCharacter k g)^2) =
      64 * ∑ k : TripodDeck, (a k)^2 := by
  calc
    _ = ∑ k : TripodDeck, a k *
        (∑ g : TripodDeck, tripodCharacter k g *
          (∑ j : TripodDeck, a j * tripodCharacter j g)) := by
      simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro g _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by
      simp_rw [character_synthesis_coefficient]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring

end ArithCoh.Parshin.PrymTripodGreen
