module
public import RequestProject.Parshin.PrymTripodGreen.FourierBasis
public import RequestProject.Parshin.PrymTripodGreen.KronReduction

/-! The conductance spectrum of the actual Kron-reduced tripod. All
eigenvalues are derived from coordinate averaging, not supplied as data. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
@[expose] public section
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.PrymTripodGreen
open PrymCoverDiagnostics

def tripodEigenvalue (ell : Fin 3 → ℝ) (k : TripodDeck) : ℝ :=
  ∑ i : Fin 3, if tripodCoordinate k i = 0 then 0 else 1 / ell i

def reciprocalWeight (ell : Fin 3 → ℝ) (k : TripodDeck) : ℝ :=
  if k = 0 then 0 else 1 / tripodEigenvalue ell k

theorem tripodEigenvalue_zero (ell : Fin 3 → ℝ) : tripodEigenvalue ell 0 = 0 := by
  simp [tripodEigenvalue, tripodCoordinate]

theorem tripodEigenvalue_pos (ell : Fin 3 → ℝ) (hell : ∀ i, 0 < ell i)
    (k : TripodDeck) (hk : k ≠ 0) : 0 < tripodEigenvalue ell k := by
  have he : ∃ i : Fin 3, tripodCoordinate k i ≠ 0 := by
    by_contra hn
    push_neg at hn
    apply hk
    have h0 := hn 0
    have h1 := hn 1
    have h2 := hn 2
    simp only [tripodCoordinate] at h0 h1 h2
    exact Prod.ext h0 (Prod.ext h1 h2)
  obtain ⟨i, hi⟩ := he
  apply Finset.sum_pos'
  · intro j _
    split_ifs
    · exact le_rfl
    · exact (one_div_pos.mpr (hell j)).le
  · exact ⟨i, Finset.mem_univ _, by rw [if_neg hi]; exact one_div_pos.mpr (hell i)⟩

theorem reciprocalWeight_mul_eigenvalue (ell : Fin 3 → ℝ)
    (hell : ∀ i, 0 < ell i) (k : TripodDeck) :
    reciprocalWeight ell k * tripodEigenvalue ell k = if k = 0 then 0 else 1 := by
  by_cases hk : k = 0
  · simp [reciprocalWeight, hk]
  · simp [reciprocalWeight, hk, ne_of_gt (tripodEigenvalue_pos ell hell k hk)]

theorem character_coordinate_average (k : TripodDeck) (i : Fin 3) (g : TripodDeck) :
    coordinateAverage (tripodCharacter k) i g =
      if tripodCoordinate k i = 0 then tripodCharacter k g else 0 := by
  unfold coordinateAverage tailAverage
  rw [tripodCharacter_tailProjection_sum]
  split_ifs <;> ring

theorem reduced_character_eigenvector (ell : Fin 3 → ℝ) (k g : TripodDeck) :
    reducedLaplacian ell (tripodCharacter k) g =
      tripodEigenvalue ell k * tripodCharacter k g := by
  unfold reducedLaplacian tripodEigenvalue
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [character_coordinate_average]
  split_ifs <;> ring

end ArithCoh.Parshin.PrymTripodGreen
