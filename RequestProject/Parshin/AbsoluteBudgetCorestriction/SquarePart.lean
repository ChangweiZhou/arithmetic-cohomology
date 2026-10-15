import RequestProject.Parshin.AbsoluteBudgetCorestriction.AbsoluteBudget
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
namespace ArithCoh.Parshin.AbsoluteBudgetCorestriction.SquarePart
variable {ι : Type*}

def evenHalf (s : Finset ι) (e : ι → ℕ) (w : ι → ℝ) : ℝ :=
  ∑ p ∈ s, (e p/2:ℕ)*w p
def oddMass (s : Finset ι) (e : ι → ℕ) (w : ι → ℝ) : ℝ :=
  ∑ p ∈ s, (e p%2:ℕ)*w p

theorem exponent_ledger (s : Finset ι) (e : ι → ℕ) (w : ι → ℝ) :
    (∑ p ∈ s, (e p:ℝ)*w p)=2*evenHalf s e w+oddMass s e w := by
  unfold evenHalf oddMass
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  have hh : (e p:ℝ)=2*(e p/2:ℕ)+(e p%2:ℕ) := by
    exact_mod_cast (show e p=2*(e p/2)+e p%2 by omega)
  rw [hh]; ring

theorem squarepart_nonneg (s : Finset ι) (e : ι → ℕ) (w : ι → ℝ)
    (hw : ∀ p ∈ s, 0 ≤ w p) : 0 ≤ evenHalf s e w :=
  Finset.sum_nonneg (fun p hp => mul_nonneg (Nat.cast_nonneg _) (hw p hp))

/-- The outside-S size estimate and disjoint-support inclusion give the odd
contact lower bound. No upper bound on the extracted square part is assumed. -/
theorem odd_contact_lower (s : Finset ι) (e : ι → ℕ) (w : ι → ℝ)
    (H O2 C : ℝ) (hsize : 18*H-C ≤ ∑ p ∈ s, (e p:ℝ)*w p)
    (hincluded : oddMass s e w ≤ O2) :
    18*H-2*evenHalf s e w-C ≤ O2 := by
  rw [exponent_ledger] at hsize
  linarith

theorem necessary_even_fraction (H A2 C3 E : ℝ)
    (hnecessary : (65/9)*H+8*C3-E ≤ A2) :
    (65/81)*(18*H)+16*C3-2*E ≤ 2*A2 := by linarith
end ArithCoh.Parshin.AbsoluteBudgetCorestriction.SquarePart
