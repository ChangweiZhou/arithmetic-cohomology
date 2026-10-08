module

public import RequestProject.Parshin.PrymCoverDiagnostics.TripodNetwork

/-! Elimination of the tail vertices in the actual finite tripod network.
The reduced operator and charges are constructed from its incidence maps;
no Poisson solution, resistance, or final graph invariant is assumed. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
@[expose] public section
noncomputable section
open scoped BigOperators

namespace ArithCoh.Parshin.PrymTripodGreen
open PrymCoverDiagnostics

/-- Summation over an actual projection fibre has four lifts. -/
theorem sum_projection_fibre (i : Fin 3) (t : Fin 4 × Fin 4)
    (f : TripodDeck → ℝ) :
    (∑ g : TripodDeck, if tailProjection i g = t then f g else 0) =
      ∑ h : Fin 4, f (tailLift i t h) := by
  rcases t with ⟨x, y⟩
  fin_cases i
  · simp [tailProjection, tailLift, Fintype.sum_prod_type]
  · simp [tailProjection, tailLift, Fintype.sum_prod_type, ite_and, eq_comm]
  · simp [tailProjection, tailLift, Fintype.sum_prod_type, ite_and, eq_comm]
    rw [Finset.sum_comm]
    simp

/-- The actual incidence Laplacian at a center vertex. -/
theorem tripodLaplacian_center (ell : Fin 3 → ℝ) (u : TripodVertex → ℝ)
    (g : TripodDeck) :
    tripodLaplacian ell u (Sum.inl g) =
      ∑ i : Fin 3, (u (Sum.inl g) - u (Sum.inr (i, tailProjection i g))) / ell i := by
  simp [tripodLaplacian, Envelope.laplacian, divergence, Envelope.current,
    Envelope.gradient, tripodSource, tripodTarget, tripodLengths,
    Fintype.sum_prod_type, eq_comm]

/-- The actual incidence Laplacian at a tail vertex. -/
theorem tripodLaplacian_tail (ell : Fin 3 → ℝ) (u : TripodVertex → ℝ)
    (i : Fin 3) (t : Fin 4 × Fin 4) :
    tripodLaplacian ell u (Sum.inr (i, t)) =
      (4 * u (Sum.inr (i, t)) - ∑ h : Fin 4, u (Sum.inl (tailLift i t h))) / ell i := by
  have hsum : tripodLaplacian ell u (Sum.inr (i, t)) =
      ∑ g : TripodDeck, if tailProjection i g = t then
        (u (Sum.inr (i, t)) - u (Sum.inl g)) / ell i else 0 := by
    unfold tripodLaplacian Envelope.laplacian divergence
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro g _
    simp [Envelope.current, Envelope.gradient, tripodSource, tripodTarget,
      tripodLengths, ite_and]
    split_ifs with h
    · rw [h]; ring
    · simp
  rw [hsum, sum_projection_fibre]
  rw [← Finset.sum_div, Finset.sum_sub_distrib]
  simp only [Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]

/-- Average over the four centers neighboring the given tail. -/
def tailAverage (f : TripodDeck → ℝ) (i : Fin 3) (t : Fin 4 × Fin 4) : ℝ :=
  (∑ h : Fin 4, f (tailLift i t h)) / 4

/-- Average over the coordinate erased by `tailProjection`. -/
def coordinateAverage (f : TripodDeck → ℝ) (i : Fin 3) (g : TripodDeck) : ℝ :=
  tailAverage f i (tailProjection i g)

/-- Kron-reduced center Laplacian of the actual network. -/
def reducedLaplacian (ell : Fin 3 → ℝ) (f : TripodDeck → ℝ) (g : TripodDeck) : ℝ :=
  ∑ i : Fin 3, (f g - coordinateAverage f i g) / ell i

/-- Actual potential extending center data harmonically to every tail. -/
def harmonicTailLift (f : TripodDeck → ℝ) : TripodVertex → ℝ
  | Sum.inl g => f g
  | Sum.inr (i, t) => tailAverage f i t

theorem harmonicTailLift_center (ell : Fin 3 → ℝ) (f : TripodDeck → ℝ)
    (g : TripodDeck) :
    tripodLaplacian ell (harmonicTailLift f) (Sum.inl g) = reducedLaplacian ell f g := by
  rw [tripodLaplacian_center]
  rfl

theorem harmonicTailLift_tail (ell : Fin 3 → ℝ) (f : TripodDeck → ℝ)
    (i : Fin 3) (t : Fin 4 × Fin 4) :
    tripodLaplacian ell (harmonicTailLift f) (Sum.inr (i, t)) = 0 := by
  rw [tripodLaplacian_tail]
  simp only [harmonicTailLift, tailAverage]
  ring

/-- Center charge after eliminating each tail equation. -/
def reducedCharge (b : TripodVertex → ℝ) (g : TripodDeck) : ℝ :=
  b (Sum.inl g) + (∑ i : Fin 3, b (Sum.inr (i, tailProjection i g))) / 4

theorem sum_projection_pullback (i : Fin 3) (f : (Fin 4 × Fin 4) → ℝ) :
    (∑ g : TripodDeck, f (tailProjection i g)) = 4 * ∑ t : Fin 4 × Fin 4, f t := by
  fin_cases i <;>
    simp [tailProjection, Fintype.sum_prod_type, ← Finset.mul_sum, nsmul_eq_mul]

/-- Kron elimination preserves the total charge of the actual network. -/
theorem sum_reducedCharge (b : TripodVertex → ℝ) :
    (∑ g : TripodDeck, reducedCharge b g) = ∑ v : TripodVertex, b v := by
  have hs : (∑ i : Fin 3, ∑ g : TripodDeck,
      b (Sum.inr (i, tailProjection i g))) = 4 * ∑ t : TripodTail, b (Sum.inr t) := by
    calc
      _ = ∑ i : Fin 3, 4 * ∑ t : Fin 4 × Fin 4, b (Sum.inr (i, t)) := by
        apply Finset.sum_congr rfl
        intro i _
        exact sum_projection_pullback i (fun t => b (Sum.inr (i, t)))
      _ = _ := by simp only [Finset.mul_sum, Fintype.sum_prod_type]
  unfold reducedCharge
  rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_comm]
  rw [hs]
  simp only [Fintype.sum_sum_type]
  ring

theorem coordinateAverage_weighted {I : Type*} [Fintype I]
    (weight : I → ℝ) (f : I → TripodDeck → ℝ) (i : Fin 3) (g : TripodDeck) :
    coordinateAverage (fun g => ∑ k, weight k * f k g) i g =
      ∑ k, weight k * coordinateAverage (f k) i g := by
  unfold coordinateAverage tailAverage
  rw [Finset.sum_comm, Finset.sum_div]
  simp_rw [← Finset.mul_sum, mul_div_assoc]

theorem harmonicTailLift_weighted {I : Type*} [Fintype I]
    (weight : I → ℝ) (f : I → TripodDeck → ℝ) :
    harmonicTailLift (fun g => ∑ k, weight k * f k g) =
      fun v => ∑ k, weight k * harmonicTailLift (f k) v := by
  funext v
  cases v with
  | inl g => rfl
  | inr t =>
      simp only [harmonicTailLift, tailAverage]
      rw [Finset.sum_comm, Finset.sum_div]
      simp_rw [← Finset.mul_sum, mul_div_assoc]

/-- Transpose summation along the actual four-element projection fibres. -/
theorem sum_projection_pairing (i : Fin 3) (f : TripodDeck → ℝ)
    (b : (Fin 4 × Fin 4) → ℝ) :
    (∑ g : TripodDeck, f g * b (tailProjection i g)) =
      ∑ t : Fin 4 × Fin 4, (∑ h : Fin 4, f (tailLift i t h)) * b t := by
  calc
    _ = ∑ g : TripodDeck, ∑ t : Fin 4 × Fin 4,
        if tailProjection i g = t then f g * b t else 0 := by simp
    _ = ∑ t : Fin 4 × Fin 4, ∑ g : TripodDeck,
        if tailProjection i g = t then f g * b t else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro t _
      rw [← sum_projection_fibre, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro g _
      split_ifs <;> simp

/-- Reduced charges are the transpose of actual harmonic extension. -/
theorem dual_reducedCharge (f : TripodDeck → ℝ) (b : TripodVertex → ℝ) :
    (∑ g : TripodDeck, f g * reducedCharge b g) =
      ∑ v : TripodVertex, harmonicTailLift f v * b v := by
  have hpair : (∑ g : TripodDeck,
      f g * ((∑ i : Fin 3, b (Sum.inr (i, tailProjection i g))) / 4)) =
      ∑ i : Fin 3, ∑ t : Fin 4 × Fin 4, tailAverage f i t * b (Sum.inr (i, t)) := by
    simp_rw [← mul_div_assoc, Finset.mul_sum]
    rw [← Finset.sum_div, Finset.sum_comm]
    have hp : (∑ i : Fin 3, ∑ g : TripodDeck,
        f g * b (Sum.inr (i, tailProjection i g))) =
        ∑ i : Fin 3, ∑ t : Fin 4 × Fin 4,
          (∑ h : Fin 4, f (tailLift i t h)) * b (Sum.inr (i, t)) := by
      apply Finset.sum_congr rfl
      intro i _
      exact sum_projection_pairing i f (fun t => b (Sum.inr (i, t)))
    rw [hp]
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro t _
    unfold tailAverage
    ring
  simp only [reducedCharge, mul_add, Finset.sum_add_distrib]
  rw [hpair]
  simp only [Fintype.sum_sum_type, harmonicTailLift, Fintype.sum_prod_type]

/-- The reduced operator acts linearly on every finite weighted family. -/
theorem reducedLaplacian_weighted {I : Type*} [Fintype I]
    (ell : Fin 3 → ℝ) (weight : I → ℝ) (f : I → TripodDeck → ℝ) (g : TripodDeck) :
    reducedLaplacian ell (fun g => ∑ k, weight k * f k g) g =
      ∑ k, weight k * reducedLaplacian ell (f k) g := by
  unfold reducedLaplacian
  simp_rw [coordinateAverage_weighted, ← Finset.sum_sub_distrib, Finset.sum_div]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Tail potential adds the exact response to its prescribed charge. -/
def chargedTailLift (ell : Fin 3 → ℝ) (f : TripodDeck → ℝ)
    (b : TripodVertex → ℝ) : TripodVertex → ℝ
  | Sum.inl g => f g
  | Sum.inr (i, t) => tailAverage f i t + ell i / 4 * b (Sum.inr (i, t))

theorem chargedTailLift_tail (ell : Fin 3 → ℝ) (hell : ∀ i, ell i ≠ 0)
    (f : TripodDeck → ℝ) (b : TripodVertex → ℝ) (i : Fin 3) (t : Fin 4 × Fin 4) :
    tripodLaplacian ell (chargedTailLift ell f b) (Sum.inr (i, t)) = b (Sum.inr (i, t)) := by
  rw [tripodLaplacian_tail]
  simp only [chargedTailLift, tailAverage]
  field_simp [hell i]
  ring

theorem chargedTailLift_center (ell : Fin 3 → ℝ) (hell : ∀ i, ell i ≠ 0)
    (f : TripodDeck → ℝ) (b : TripodVertex → ℝ) (g : TripodDeck) :
    tripodLaplacian ell (chargedTailLift ell f b) (Sum.inl g) =
      reducedLaplacian ell f g -
        (∑ i : Fin 3, b (Sum.inr (i, tailProjection i g))) / 4 := by
  rw [tripodLaplacian_center]
  simp only [chargedTailLift, reducedLaplacian, coordinateAverage]
  rw [Finset.sum_div, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  field_simp [hell i]
  ring

/-- A solution of the reduced equation produces a solution of the actual
112-vertex Poisson equation, including arbitrary tail charges. -/
theorem chargedTailLift_poisson (ell : Fin 3 → ℝ) (hell : ∀ i, ell i ≠ 0)
    (f : TripodDeck → ℝ) (b : TripodVertex → ℝ)
    (hf : ∀ g, reducedLaplacian ell f g = reducedCharge b g) :
    tripodLaplacian ell (chargedTailLift ell f b) = b := by
  funext v
  cases v with
  | inl g => rw [chargedTailLift_center ell hell, hf, reducedCharge]; ring
  | inr t => exact chargedTailLift_tail ell hell f b t.1 t.2

end ArithCoh.Parshin.PrymTripodGreen
