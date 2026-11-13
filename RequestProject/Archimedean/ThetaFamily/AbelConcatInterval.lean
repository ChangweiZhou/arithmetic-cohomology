module

public import Mathlib.Topology.Path

/-!
# The literal two halves of path concatenation

The two interval embeddings use the existing unit-interval multiplication and
symmetry. Closed-half path evaluation is valid at the common seam as well.
These formulas are the receiving maps for appending actual Abel subdivisions.
-/

@[expose] public noncomputable section

open Set

namespace ArithCoh.Archimedean.ThetaFamily

def abelIntervalHalf : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
def abelLeftHalf (t : unitInterval) : unitInterval := abelIntervalHalf * t
def abelRightHalf (t : unitInterval) : unitInterval :=
  unitInterval.symm (abelLeftHalf (unitInterval.symm t))

@[simp] theorem abelLeftHalf_coe (t : unitInterval) :
    (abelLeftHalf t : ℝ) = (t : ℝ) / 2 := by
  change (1 / 2 : ℝ) * t = t / 2
  ring

@[simp] theorem abelRightHalf_coe (t : unitInterval) :
    (abelRightHalf t : ℝ) = ((t : ℝ) + 1) / 2 := by
  change 1 - (1 / 2 : ℝ) * (1 - t) = (t + 1) / 2
  ring

theorem abelLeftHalf_monotone : Monotone abelLeftHalf := by
  intro a b h
  exact mul_le_mul_left' h abelIntervalHalf

theorem abelRightHalf_monotone : Monotone abelRightHalf := by
  intro a b h
  apply unitInterval.symm_le_symm.mpr
  exact abelLeftHalf_monotone (unitInterval.symm_le_symm.mpr h)

@[simp] theorem abelLeftHalf_zero : abelLeftHalf 0 = 0 := by
  simp only [abelLeftHalf, mul_zero]

@[simp] theorem abelRightHalf_one : abelRightHalf 1 = 1 := by
  simp only [abelRightHalf, unitInterval.symm_one, abelLeftHalf_zero, unitInterval.symm_zero]

theorem abelHalf_seam : abelLeftHalf 1 = abelRightHalf 0 := by
  apply Subtype.ext
  simp only [abelLeftHalf_coe, abelRightHalf_coe, Set.Icc.coe_one, Set.Icc.coe_zero]
  norm_num

theorem abelLeftHalf_le_rightHalf (a b : unitInterval) : abelLeftHalf a ≤ abelRightHalf b := by
  change (abelLeftHalf a : ℝ) ≤ (abelRightHalf b : ℝ)
  rw [abelLeftHalf_coe, abelRightHalf_coe]
  linarith [a.property.2, b.property.1]

/-- The first half of a concatenated path evaluates to the original first path. -/
theorem path_trans_abelLeftHalf {X : Type*} [TopologicalSpace X] {p q r : X}
    (γ : Path p q) (δ : Path q r) (t : unitInterval) :
    (γ.trans δ) (abelLeftHalf t) = γ t := by
  have ht : (abelLeftHalf t : ℝ) ≤ 1 / 2 := by
    rw [abelLeftHalf_coe]
    linarith [t.property.2]
  calc
    (γ.trans δ) (abelLeftHalf t) = (γ.trans δ).extend (abelLeftHalf t) :=
      ((γ.trans δ).extend_extends' _).symm
    _ = γ.extend (2 * (abelLeftHalf t : ℝ)) := γ.extend_trans_of_le_half δ ht
    _ = γ.extend (t : ℝ) := by rw [abelLeftHalf_coe]; congr 1; ring
    _ = γ t := γ.extend_extends' t

/-- The second closed half also evaluates correctly at the common seam. -/
theorem path_trans_abelRightHalf {X : Type*} [TopologicalSpace X] {p q r : X}
    (γ : Path p q) (δ : Path q r) (t : unitInterval) :
    (γ.trans δ) (abelRightHalf t) = δ t := by
  have ht : 1 / 2 ≤ (abelRightHalf t : ℝ) := by
    rw [abelRightHalf_coe]
    linarith [t.property.1]
  calc
    (γ.trans δ) (abelRightHalf t) = (γ.trans δ).extend (abelRightHalf t) :=
      ((γ.trans δ).extend_extends' _).symm
    _ = δ.extend (2 * (abelRightHalf t : ℝ) - 1) := γ.extend_trans_of_half_le δ ht
    _ = δ.extend (t : ℝ) := by rw [abelRightHalf_coe]; congr 1; ring
    _ = δ t := δ.extend_extends' t

/-- Every point between two first-half breakpoints has its actual original parameter. -/
theorem exists_abelLeftHalf_preimage {a b u : unitInterval}
    (hu : u ∈ Icc (abelLeftHalf a) (abelLeftHalf b)) :
    ∃ t ∈ Icc a b, abelLeftHalf t = u := by
  have ha := a.property.1
  have hb := b.property.2
  have h₀ : 0 ≤ (u : ℝ) := u.property.1
  have h₁ : (u : ℝ) ≤ 1 / 2 := by
    have h : (u : ℝ) ≤ (b : ℝ) / 2 := by simpa only [abelLeftHalf_coe] using (show (u : ℝ) ≤ (abelLeftHalf b : ℝ) from hu.2)
    linarith
  let t : unitInterval := ⟨2 * (u : ℝ), (unitInterval.mul_pos_mem_iff zero_lt_two).mpr ⟨h₀, h₁⟩⟩
  refine ⟨t, ⟨?_, ?_⟩, ?_⟩
  · change (a : ℝ) ≤ 2 * (u : ℝ)
    have h : (a : ℝ) / 2 ≤ (u : ℝ) := by simpa only [abelLeftHalf_coe] using (show (abelLeftHalf a : ℝ) ≤ (u : ℝ) from hu.1)
    linarith
  · change 2 * (u : ℝ) ≤ (b : ℝ)
    have h : (u : ℝ) ≤ (b : ℝ) / 2 := by simpa only [abelLeftHalf_coe] using (show (u : ℝ) ≤ (abelLeftHalf b : ℝ) from hu.2)
    linarith
  · apply Subtype.ext
    rw [abelLeftHalf_coe]
    change (2 * (u : ℝ)) / 2 = (u : ℝ)
    ring

/-- The corresponding original parameter on the second closed half. -/
theorem exists_abelRightHalf_preimage {a b u : unitInterval}
    (hu : u ∈ Icc (abelRightHalf a) (abelRightHalf b)) :
    ∃ t ∈ Icc a b, abelRightHalf t = u := by
  have ha := a.property.1
  have h₀ : 1 / 2 ≤ (u : ℝ) := by
    have h : ((a : ℝ) + 1) / 2 ≤ (u : ℝ) := by simpa only [abelRightHalf_coe] using (show (abelRightHalf a : ℝ) ≤ (u : ℝ) from hu.1)
    linarith
  let t : unitInterval := ⟨2 * (u : ℝ) - 1,
    unitInterval.two_mul_sub_one_mem_iff.mpr ⟨h₀, u.property.2⟩⟩
  refine ⟨t, ⟨?_, ?_⟩, ?_⟩
  · change (a : ℝ) ≤ 2 * (u : ℝ) - 1
    have h : ((a : ℝ) + 1) / 2 ≤ (u : ℝ) := by simpa only [abelRightHalf_coe] using (show (abelRightHalf a : ℝ) ≤ (u : ℝ) from hu.1)
    linarith
  · change 2 * (u : ℝ) - 1 ≤ (b : ℝ)
    have h : (u : ℝ) ≤ ((b : ℝ) + 1) / 2 := by simpa only [abelRightHalf_coe] using (show (u : ℝ) ≤ (abelRightHalf b : ℝ) from hu.2)
    linarith
  · apply Subtype.ext
    rw [abelRightHalf_coe]
    change ((2 * (u : ℝ) - 1) + 1) / 2 = (u : ℝ)
    ring

end ArithCoh.Archimedean.ThetaFamily
