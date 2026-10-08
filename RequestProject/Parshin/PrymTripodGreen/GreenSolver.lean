import RequestProject.Parshin.PrymTripodGreen.Conductance
import RequestProject.Parshin.PrymCommonCover.GraphEnergy

/-! An actual Poisson producer for all vertices of the tripod network.
The Fourier inverse fixes the center mean. No solved Poisson equation,
resistance table, or numerical invariant is an input. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.PrymTripodGreen
open PrymCoverDiagnostics PrymCommonCover Envelope

def fourierCoefficient (b : TripodDeck → ℝ) (k : TripodDeck) : ℝ :=
  ∑ g : TripodDeck, tripodCharacter k g * b g

theorem fourier_reconstruction (b : TripodDeck → ℝ) (g : TripodDeck) :
    ∑ k : TripodDeck, fourierCoefficient b k * tripodCharacter k g = 64 * b g := by
  calc
    _ = ∑ h : TripodDeck, b h * (∑ k : TripodDeck,
        tripodCharacter k g * tripodCharacter k h) := by
      simp only [fourierCoefficient, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro h _
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = _ := by
      simp_rw [tripodCharacter_completeness]
      simp [mul_ite]
      ring

def centerResponse (ell : Fin 3 → ℝ) (b : TripodDeck → ℝ) (g : TripodDeck) : ℝ :=
  ∑ k : TripodDeck, (reciprocalWeight ell k * fourierCoefficient b k / 64) *
    tripodCharacter k g

theorem centerResponse_poisson (ell : Fin 3 → ℝ) (hell : ∀ i, 0 < ell i)
    (b : TripodDeck → ℝ) (hb : ∑ g, b g = 0) (g : TripodDeck) :
    reducedLaplacian ell (centerResponse ell b) g = b g := by
  unfold centerResponse
  rw [reducedLaplacian_weighted]
  simp_rw [reduced_character_eigenvector]
  have hterm (k : TripodDeck) :
      reciprocalWeight ell k * fourierCoefficient b k / 64 *
        (tripodEigenvalue ell k * tripodCharacter k g) =
      fourierCoefficient b k * tripodCharacter k g / 64 := by
    by_cases hk : k = 0
    · subst k
      simp [fourierCoefficient, tripodCharacter_zero, hb]
    · have he := reciprocalWeight_mul_eigenvalue ell hell k
      rw [if_neg hk] at he
      calc
        _ = (reciprocalWeight ell k * tripodEigenvalue ell k) *
            (fourierCoefficient b k * tripodCharacter k g / 64) := by ring
        _ = _ := by rw [he, one_mul]
  simp_rw [hterm]
  rw [← Finset.sum_div, fourier_reconstruction]
  ring

def chargeResponse (ell : Fin 3 → ℝ) (b : TripodVertex → ℝ) : TripodVertex → ℝ :=
  chargedTailLift ell (centerResponse ell (reducedCharge b)) b

theorem chargeResponse_poisson (ell : Fin 3 → ℝ) (hell : ∀ i, 0 < ell i)
    (b : TripodVertex → ℝ) (hb : ∑ v, b v = 0) :
    tripodLaplacian ell (chargeResponse ell b) = b := by
  apply chargedTailLift_poisson ell (fun i => (hell i).ne')
  intro g
  apply centerResponse_poisson ell hell
  rw [sum_reducedCharge, hb]

def pairPotential (ell : Fin 3 → ℝ) (p q : TripodVertex) : TripodVertex → ℝ :=
  chargeResponse ell (fun v => vertexCharge p v - vertexCharge q v)

theorem pairPotential_poisson (ell : Fin 3 → ℝ) (hell : ∀ i, 0 < ell i)
    (p q v : TripodVertex) :
    tripodLaplacian ell (pairPotential ell p q) v =
      vertexCharge p v - vertexCharge q v := by
  have hb : (∑ w : TripodVertex, (vertexCharge p w - vertexCharge q w)) = 0 := by
    simp [vertexCharge, Finset.sum_sub_distrib]
  exact congrFun (chargeResponse_poisson ell hell _ hb) v

def tripodUnitPoisson (ell : Fin 3 → ℝ) (hell : ∀ i, 0 < ell i) :
    UnitPoissonSystem tripodSource tripodTarget (tripodLengths ell) where
  potential := pairPotential ell
  poisson := pairPotential_poisson ell hell

def vertexCharacter (k : TripodDeck) : TripodVertex → ℝ :=
  harmonicTailLift (tripodCharacter k)

def tailDiagonal (ell : Fin 3 → ℝ) : TripodVertex → TripodVertex → ℝ
  | Sum.inr (i,t), Sum.inr (j,s) => if (i,t) = (j,s) then ell i / 4 else 0
  | _, _ => 0

/-- A symmetric Green kernel fixing the center mean. This is not the
orthogonal pseudoinverse in the full 112-vertex counting metric. -/
def greenKernel (ell : Fin 3 → ℝ) (v w : TripodVertex) : ℝ :=
  (∑ k : TripodDeck, reciprocalWeight ell k * vertexCharacter k v *
    vertexCharacter k w) / 64 + tailDiagonal ell v w

theorem tailDiagonal_symmetric (ell : Fin 3 → ℝ) (v w : TripodVertex) :
    tailDiagonal ell v w = tailDiagonal ell w v := by
  cases v with
  | inl g => cases w <;> rfl
  | inr t =>
    cases w with
    | inl g => rfl
    | inr s =>
      by_cases ht : t = s
      · subst s; rfl
      · simp [tailDiagonal, ht, Ne.symm ht]

theorem greenKernel_symmetric (ell : Fin 3 → ℝ) (v w : TripodVertex) :
    greenKernel ell v w = greenKernel ell w v := by
  unfold greenKernel
  rw [tailDiagonal_symmetric ell v w]
  congr 2
  apply Finset.sum_congr rfl
  intro k _
  ring

def tailResponse (ell : Fin 3 → ℝ) (b : TripodVertex → ℝ) : TripodVertex → ℝ
  | Sum.inl _ => 0
  | Sum.inr (i,t) => ell i / 4 * b (Sum.inr (i,t))

theorem chargeResponse_expansion (ell : Fin 3 → ℝ) (b : TripodVertex → ℝ)
    (v : TripodVertex) :
    chargeResponse ell b v =
      (∑ k : TripodDeck, (reciprocalWeight ell k / 64 *
        (∑ w : TripodVertex, vertexCharacter k w * b w)) * vertexCharacter k v) +
      tailResponse ell b v := by
  have hc (k : TripodDeck) : fourierCoefficient (reducedCharge b) k =
      ∑ w : TripodVertex, vertexCharacter k w * b w :=
    dual_reducedCharge (tripodCharacter k) b
  have hh := harmonicTailLift_weighted
    (fun k => reciprocalWeight ell k * fourierCoefficient (reducedCharge b) k / 64)
    tripodCharacter
  cases v with
  | inl g =>
      simp only [chargeResponse, chargedTailLift, centerResponse, tailResponse,
        vertexCharacter, harmonicTailLift, hc, add_zero]
      apply Finset.sum_congr rfl
      intro k _
      ring
  | inr t =>
      change tailAverage (centerResponse ell (reducedCharge b)) t.1 t.2 + _ = _
      have he := congrFun hh (Sum.inr t)
      change tailAverage (centerResponse ell (reducedCharge b)) t.1 t.2 = _ at he
      rw [he]
      simp only [tailResponse, hc]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      change _ * harmonicTailLift (tripodCharacter k) (Sum.inr t) = _
      simp only [vertexCharacter]
      ring

theorem greenKernel_mul_charge (ell : Fin 3 → ℝ) (b : TripodVertex → ℝ)
    (v : TripodVertex) :
    ∑ w : TripodVertex, greenKernel ell v w * b w = chargeResponse ell b v := by
  rw [chargeResponse_expansion]
  have ht : (∑ w : TripodVertex, tailDiagonal ell v w * b w) = tailResponse ell b v := by
    cases v with
    | inl g => simp [tailDiagonal, tailResponse]
    | inr t =>
      simp [Fintype.sum_sum_type, tailDiagonal, tailResponse, ← Prod.ext_iff]
  unfold greenKernel
  simp only [add_mul, Finset.sum_add_distrib]
  rw [ht]
  congr 1
  simp only [Finset.sum_div, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro w _
  ring

theorem pairPotential_green (ell : Fin 3 → ℝ) (p q v : TripodVertex) :
    pairPotential ell p q v = greenKernel ell v p - greenKernel ell v q := by
  rw [pairPotential, ← greenKernel_mul_charge]
  simp [vertexCharge, mul_sub, Finset.sum_sub_distrib, mul_ite]

def tripodResistance (ell : Fin 3 → ℝ) (p q : TripodVertex) : ℝ :=
  greenKernel ell p p + greenKernel ell q q - 2 * greenKernel ell p q

/-- The displayed kernel expression is the actual least-energy unit-current
resistance for every ordered pair of the full 112-vertex network. -/
theorem tripodResistance_eq_actual (ell : Fin 3 → ℝ) (hell : ∀ i, 0 < ell i)
    (p q : TripodVertex) :
    (tripodUnitPoisson ell hell).resistance p q = tripodResistance ell p q := by
  rw [UnitPoissonSystem.resistance_eq_voltage_difference
    (hℓ := fun e : TripodEdge => hell e.1)]
  change pairPotential ell p q p - pairPotential ell p q q = _
  rw [pairPotential_green, pairPotential_green, greenKernel_symmetric ell q p]
  unfold tripodResistance
  ring

theorem tripodResistance_nonneg (ell : Fin 3 → ℝ) (hell : ∀ i, 0 < ell i)
    (p q : TripodVertex) : 0 ≤ tripodResistance ell p q := by
  rw [← tripodResistance_eq_actual ell hell p q]
  exact (tripodUnitPoisson ell hell).resistance_nonnegative
    (fun e : TripodEdge => hell e.1) p q

end ArithCoh.Parshin.PrymTripodGreen
