module
public import RequestProject.Parshin.PrymCoverDiagnostics.TripodNetwork

set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped BigOperators

namespace ArithCoh.Parshin.PrymTripodGreen

open PrymCoverDiagnostics

/-- The actual integer Walsh matrix on one four-element coordinate. -/
def walsh4Int : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, 1, 1, 1; 1, -1, 1, -1; 1, 1, -1, -1; 1, -1, -1, 1]

/-- Its real-valued rows, with row zero the trivial character. -/
def walsh4 (k h : Fin 4) : ℝ := (walsh4Int k h : ℝ)

theorem walsh4Int_orthogonality : ∀ k h : Fin 4,
    (∑ g : Fin 4, walsh4Int k g * walsh4Int h g) = if k = h then 4 else 0 := by
  decide +kernel

theorem walsh4Int_symmetric : ∀ k h : Fin 4, walsh4Int k h = walsh4Int h k := by
  decide +kernel

theorem walsh4Int_zero : ∀ h : Fin 4, walsh4Int 0 h = 1 := by
  decide +kernel

theorem walsh4Int_sum : ∀ k : Fin 4,
    (∑ h : Fin 4, walsh4Int k h) = if k = 0 then 4 else 0 := by
  decide +kernel

theorem walsh4Int_sq : ∀ k h : Fin 4, walsh4Int k h ^ 2 = 1 := by
  decide +kernel

theorem walsh4_orthogonality (k h : Fin 4) :
    (∑ g : Fin 4, walsh4 k g * walsh4 h g) = if k = h then 4 else 0 := by
  have he := walsh4Int_orthogonality k h
  change (∑ g : Fin 4, (walsh4Int k g : ℝ) * (walsh4Int h g : ℝ)) = _
  exact_mod_cast he

theorem walsh4_symmetric (k h : Fin 4) : walsh4 k h = walsh4 h k := by
  exact congrArg (fun z : ℤ => (z : ℝ)) (walsh4Int_symmetric k h)

@[simp] theorem walsh4_zero (h : Fin 4) : walsh4 0 h = 1 := by
  change (walsh4Int 0 h : ℝ) = 1
  rw [walsh4Int_zero]
  norm_num

@[simp] theorem walsh4_at_zero (k : Fin 4) : walsh4 k 0 = 1 := by
  rw [walsh4_symmetric, walsh4_zero]

theorem walsh4_sum (k : Fin 4) :
    (∑ h : Fin 4, walsh4 k h) = if k = 0 then 4 else 0 := by
  have he := walsh4Int_sum k
  change (∑ h : Fin 4, (walsh4Int k h : ℝ)) = _
  exact_mod_cast he

@[simp] theorem walsh4_sq (k h : Fin 4) : walsh4 k h ^ 2 = 1 := by
  have he := walsh4Int_sq k h
  change (walsh4Int k h : ℝ) ^ 2 = 1
  exact_mod_cast he

/-- Tensor Walsh character on the actual 64-element tripod deck. -/
def tripodCharacter (k g : TripodDeck) : ℝ :=
  walsh4 k.1 g.1 * walsh4 k.2.1 g.2.1 * walsh4 k.2.2 g.2.2

/-- The character coordinate varied by the i-th tail fiber. -/
def tripodCoordinate (k : TripodDeck) (i : Fin 3) : Fin 4 :=
  if i = 0 then k.1 else if i = 1 then k.2.1 else k.2.2

theorem tripod_sum_tensor (f₀ f₁ f₂ : Fin 4 → ℝ) :
    (∑ g : TripodDeck, f₀ g.1 * f₁ g.2.1 * f₂ g.2.2) =
      (∑ h : Fin 4, f₀ h) * (∑ h : Fin 4, f₁ h) * (∑ h : Fin 4, f₂ h) := by
  simp only [Fintype.sum_prod_type]
  rw [Fintype.sum_mul_sum f₀ f₁,
    Finset.sum_mul Finset.univ (fun a : Fin 4 => ∑ b : Fin 4, f₀ a * f₁ b)
      (∑ c : Fin 4, f₂ c)]
  apply Finset.sum_congr rfl
  intro a _
  exact (Fintype.sum_mul_sum (fun b : Fin 4 => f₀ a * f₁ b) f₂).symm

theorem tripodCharacter_symmetric (k g : TripodDeck) :
    tripodCharacter k g = tripodCharacter g k := by
  unfold tripodCharacter
  rw [walsh4_symmetric k.1 g.1, walsh4_symmetric k.2.1 g.2.1,
    walsh4_symmetric k.2.2 g.2.2]

/-- Orthogonality is proved by tensoring the three computed four-row matrices. -/
theorem tripodCharacter_orthogonality (k h : TripodDeck) :
    (∑ g : TripodDeck, tripodCharacter k g * tripodCharacter h g) =
      if k = h then 64 else 0 := by
  have he : ∀ g : TripodDeck, tripodCharacter k g * tripodCharacter h g =
      (walsh4 k.1 g.1 * walsh4 h.1 g.1) *
      (walsh4 k.2.1 g.2.1 * walsh4 h.2.1 g.2.1) *
      (walsh4 k.2.2 g.2.2 * walsh4 h.2.2 g.2.2) := by
    intro g
    unfold tripodCharacter
    ring
  simp_rw [he]
  rw [tripod_sum_tensor (fun u => walsh4 k.1 u * walsh4 h.1 u)
    (fun u => walsh4 k.2.1 u * walsh4 h.2.1 u)
    (fun u => walsh4 k.2.2 u * walsh4 h.2.2 u),
    walsh4_orthogonality, walsh4_orthogonality,
    walsh4_orthogonality]
  by_cases h₀ : k.1 = h.1 <;> by_cases h₁ : k.2.1 = h.2.1 <;>
    by_cases h₂ : k.2.2 = h.2.2 <;> norm_num [h₀, h₁, h₂, Prod.ext_iff]

/-- The column completeness identity uses the actual symmetric Walsh matrix. -/
theorem tripodCharacter_completeness (g h : TripodDeck) :
    (∑ k : TripodDeck, tripodCharacter k g * tripodCharacter k h) =
      if g = h then 64 else 0 := by
  calc
    _ = ∑ k : TripodDeck, tripodCharacter g k * tripodCharacter h k := by
      apply Finset.sum_congr rfl
      intro k _
      rw [tripodCharacter_symmetric k g, tripodCharacter_symmetric k h]
    _ = _ := tripodCharacter_orthogonality g h

@[simp] theorem tripodCharacter_zero (g : TripodDeck) : tripodCharacter 0 g = 1 := by
  simp [tripodCharacter]

@[simp] theorem tripodCharacter_at_zero (k : TripodDeck) : tripodCharacter k 0 = 1 := by
  rw [tripodCharacter_symmetric, tripodCharacter_zero]

@[simp] theorem tripodCharacter_sq (k g : TripodDeck) : tripodCharacter k g ^ 2 = 1 := by
  simp [tripodCharacter, mul_pow]

theorem tripodCharacter_sum (k : TripodDeck) :
    (∑ g : TripodDeck, tripodCharacter k g) = if k = 0 then 64 else 0 := by
  simpa only [tripodCharacter_zero, mul_one] using tripodCharacter_orthogonality k 0

theorem tripodCharacter_sum_of_ne_zero (k : TripodDeck) (hk : k ≠ 0) :
    (∑ g : TripodDeck, tripodCharacter k g) = 0 := by
  rw [tripodCharacter_sum, if_neg hk]

/-- Summing an actual tail fiber kills exactly the modes nontrivial in its
varying coordinate. The surviving expression uses the zero lift. -/
theorem tripodCharacter_tail_sum (k : TripodDeck) (i : Fin 3) (t : Fin 4 × Fin 4) :
    (∑ h : Fin 4, tripodCharacter k (tailLift i t h)) =
      if tripodCoordinate k i = 0 then 4 * tripodCharacter k (tailLift i t 0) else 0 := by
  fin_cases i <;>
    simp [tripodCoordinate, tailLift, tripodCharacter, ← Finset.sum_mul,
      ← Finset.mul_sum, walsh4_sum, ite_mul, mul_ite] <;> split_ifs <;> ring

/-- A character trivial in the varied coordinate is constant along the
actual fiber through g. -/
theorem tripodCharacter_tailProjection_eq (k : TripodDeck) (i : Fin 3)
    (g : TripodDeck) (h : Fin 4) (hk : tripodCoordinate k i = 0) :
    tripodCharacter k (tailLift i (tailProjection i g) h) = tripodCharacter k g := by
  fin_cases i <;> simp [tripodCoordinate] at hk <;>
    simp [tailLift, tailProjection, tripodCharacter, hk]

/-- The projected-tail form is directly usable by the reduced Laplacian. -/
theorem tripodCharacter_tailProjection_sum (k : TripodDeck) (i : Fin 3)
    (g : TripodDeck) :
    (∑ h : Fin 4, tripodCharacter k (tailLift i (tailProjection i g) h)) =
      if tripodCoordinate k i = 0 then 4 * tripodCharacter k g else 0 := by
  rw [tripodCharacter_tail_sum]
  split_ifs with hk
  · rw [tripodCharacter_tailProjection_eq k i g 0 hk]
  · rfl

end ArithCoh.Parshin.PrymTripodGreen
