import RequestProject.Parshin.PrymTripodGreen.Resistance

/-! The canonical-weighted resistance sum on the actual full tripod
network. This proves the network theta formula; it does not identify a
curve degeneration or define an admissible measure. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open scoped BigOperators

namespace ArithCoh.Parshin.PrymTripodGreen
open PrymCoverDiagnostics

def actualtripodTheta (ell : Fin 3 → ℝ) : ℝ :=
  ∑ v : TripodVertex, ∑ w : TripodVertex,
    (tripodCanonicalWeight v : ℝ) * (tripodCanonicalWeight w : ℝ) *
      tripodResistance ell v w

theorem tripodCanonicalWeight_sum_real :
    (∑ v : TripodVertex, (tripodCanonicalWeight v : ℝ)) = 256 := by
  norm_num [Fintype.sum_sum_type, Fintype.sum_prod_type, tripodCanonicalWeight]

/-- The transpose of harmonic extension sends the canonical weights to
the constant center charge four. -/
theorem canonicalCharacter_sum (k : TripodDeck) :
    (∑ v : TripodVertex, vertexCharacter k v * (tripodCanonicalWeight v : ℝ)) =
      if k = 0 then 256 else 0 := by
  unfold vertexCharacter
  rw [← dual_reducedCharge]
  have hm (g : TripodDeck) :
      reducedCharge (fun v => (tripodCanonicalWeight v : ℝ)) g = 4 := by
    norm_num [reducedCharge, tripodCanonicalWeight, Fin.sum_univ_three]
  simp_rw [hm]
  rw [← Finset.sum_mul, tripodCharacter_sum]
  split_ifs <;> norm_num

/-- The weighted Green row has only the explicit tail diagonal response;
all nonconstant Fourier modes cancel against canonical weights. -/
theorem canonicalGreenRow (ell : Fin 3 → ℝ) (v : TripodVertex) :
    (∑ w : TripodVertex,
      greenKernel ell v w * (tripodCanonicalWeight w : ℝ)) =
      tailResponse ell (fun w => (tripodCanonicalWeight w : ℝ)) v := by
  rw [greenKernel_mul_charge, chargeResponse_expansion]
  have hz (k : TripodDeck) : reciprocalWeight ell k / 64 *
      (∑ w : TripodVertex, vertexCharacter k w * (tripodCanonicalWeight w : ℝ)) = 0 := by
    rw [canonicalCharacter_sum]
    by_cases hk : k = 0 <;> simp [hk, reciprocalWeight]
  simp_rw [hz, zero_mul]
  simp

theorem canonicalGreen_double_sum (ell : Fin 3 → ℝ) :
    (∑ v : TripodVertex, ∑ w : TripodVertex,
      (tripodCanonicalWeight v : ℝ) * (tripodCanonicalWeight w : ℝ) *
        greenKernel ell v w) = 64 * ∑ i : Fin 3, ell i := by
  have hr (v : TripodVertex) :
      (∑ w : TripodVertex,
        (tripodCanonicalWeight v : ℝ) * (tripodCanonicalWeight w : ℝ) *
          greenKernel ell v w) =
      (tripodCanonicalWeight v : ℝ) *
        tailResponse ell (fun w => (tripodCanonicalWeight w : ℝ)) v := by
    calc
      _ = (tripodCanonicalWeight v : ℝ) *
          (∑ w : TripodVertex,
            greenKernel ell v w * (tripodCanonicalWeight w : ℝ)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro w _
        ring
      _ = _ := by rw [canonicalGreenRow]
  simp_rw [hr]
  simp [Fintype.sum_sum_type, Fintype.sum_prod_type, tripodCanonicalWeight,
    tailResponse, Finset.mul_sum]
  ring

theorem canonicalGreen_diagonal_sum (ell : Fin 3 → ℝ) :
    (∑ v : TripodVertex,
      (tripodCanonicalWeight v : ℝ) * greenKernel ell v v) =
      spectralTotal ell + (∑ i : Fin 3, spectralTail ell i) +
        16 * ∑ i : Fin 3, ell i := by
  simp [Fintype.sum_sum_type, Fintype.sum_prod_type, tripodCanonicalWeight,
    greenKernel_center_diagonal, greenKernel_tail_diagonal, TripodDeck,
    Fin.sum_univ_three]
  ring

/-- Expansion of the resistance definition, using its actual Green kernel. -/
theorem actualtripodTheta_spectral (ell : Fin 3 → ℝ) :
    actualtripodTheta ell =
      8064 * (∑ i : Fin 3, ell i) +
        512 * (spectralTotal ell + ∑ i : Fin 3, spectralTail ell i) := by
  have he (v w : TripodVertex) :
      (tripodCanonicalWeight v : ℝ) * (tripodCanonicalWeight w : ℝ) *
        tripodResistance ell v w =
      ((tripodCanonicalWeight v : ℝ) * greenKernel ell v v) *
        (tripodCanonicalWeight w : ℝ) +
      (tripodCanonicalWeight v : ℝ) *
        ((tripodCanonicalWeight w : ℝ) * greenKernel ell w w) -
      2 * ((tripodCanonicalWeight v : ℝ) * (tripodCanonicalWeight w : ℝ) *
        greenKernel ell v w) := by
    unfold tripodResistance
    ring
  have hscale :
      (∑ v : TripodVertex, ∑ w : TripodVertex,
        2 * ((tripodCanonicalWeight v : ℝ) * (tripodCanonicalWeight w : ℝ) *
          greenKernel ell v w)) =
      2 * ∑ v : TripodVertex, ∑ w : TripodVertex,
        (tripodCanonicalWeight v : ℝ) * (tripodCanonicalWeight w : ℝ) *
          greenKernel ell v w := by
    simp only [Finset.mul_sum]
  unfold actualtripodTheta
  simp_rw [he, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [← Finset.sum_mul_sum, ← Finset.sum_mul_sum, hscale,
    tripodCanonicalWeight_sum_real, canonicalGreen_diagonal_sum,
    canonicalGreen_double_sum]
  ring

theorem actualtripodTheta_eq_closed (ell : Fin 3 → ℝ) (hell : ∀ i, 0 < ell i) :
    actualtripodTheta ell = tripodClosedTheta (ell 0) (ell 1) (ell 2) := by
  have h0 := spectralTail_zero_add_eq_tripodFa ell hell
  have h1 := spectralTail_one_add_eq_tripodFa ell hell
  have h2 := spectralTail_two_add_eq_tripodFa ell hell
  rw [actualtripodTheta_spectral, spectralTotal_eq_tripodF0 ell hell]
  unfold tripodClosedTheta
  norm_num [Fin.sum_univ_three]
  linarith

end ArithCoh.Parshin.PrymTripodGreen
