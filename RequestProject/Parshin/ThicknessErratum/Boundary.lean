import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

namespace ArithCoh.Parshin.ThicknessErratum

/-- Edges index geometric stable nodes. Residue normalization is in the weights. -/
noncomputable def D_thick {E : Type*} [Fintype E] (m : E → ℕ) (w : E → ℝ) : ℝ :=
  ∑ e, (m e:ℝ)*w e
noncomputable def R_contracted {E : Type*} [Fintype E] (w : E → ℝ) : ℝ := ∑ e, w e

/-- Combinatorial nodes of a subdivided edge, not an asserted geometric resolution. -/
abbrev ResolutionNodes {E : Type*} (m : E → ℕ) := Σ e, Fin (m e)

theorem resolution_card {E : Type*} [Fintype E] (m : E → ℕ) :
    Fintype.card (ResolutionNodes m) = ∑ e, m e := by
  simp [ResolutionNodes, Fintype.card_sigma]

theorem boundary_gap {E : Type*} [Fintype E] (m : E → ℕ) (w : E → ℝ) :
    D_thick m w-R_contracted w = ∑ e, ((m e:ℝ)-1)*w e := by
  unfold D_thick R_contracted
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _; ring

theorem reduced_le_thick {E : Type*} [Fintype E] (m : E → ℕ) (w : E → ℝ)
    (hm : ∀ e, 1 ≤ m e) (hw : ∀ e, 0 ≤ w e) : R_contracted w ≤ D_thick m w := by
  have hp : 0 ≤ D_thick m w-R_contracted w := by
    rw [boundary_gap]
    apply Finset.sum_nonneg
    intro e _
    apply mul_nonneg
    · have := hm e; exact sub_nonneg.mpr (by exact_mod_cast this)
    · exact hw e
  linarith

theorem base_change_thickness {E : Type*} [Fintype E]
    (m : E → ℕ) (w : E → ℝ) (ramification : ℕ) :
    D_thick (fun e => ramification*m e) w = (ramification:ℝ)*D_thick m w := by
  unfold D_thick
  simp_rw [Nat.cast_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro e _; ring

/-- Changing the target cannot be hidden in a local determinant index. -/
theorem target_change (W D R delta coefficient : ℝ) :
    W-coefficient*(R+delta) = W-coefficient*(D+delta)+coefficient*(D-R) := by ring

/-- The correction in Parshin (4) has the same outer factor 3 as c2. -/
theorem orbifold_factor {E : Type*} [Fintype E] (m : E → ℝ) (c2 : ℝ) :
    3*(c2-∑ e, (m e-1/m e)) = 3*c2-∑ e, 3*(m e-1/m e) := by
  rw [← Finset.mul_sum]; ring

theorem orbifold_two : 3*((2:ℝ)-1/2)=9/2 := by norm_num

end ArithCoh.Parshin.ThicknessErratum
