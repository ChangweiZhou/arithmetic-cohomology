module

public import RequestProject.Theta.SpinRefine.SubdivideIndex
public import Mathlib.Data.Real.Archimedean

/-!
# Which piece a parameter lies in

For `s ∈ [0, 1]`, `mIdx n s = min ⌊(n+1) s⌋ n` is a piece containing `s`, and
`tIdx n s = (n+1) s − mIdx n s ∈ [0, 1]` is the local parameter: `aff n (mIdx n s) (tIdx n s) = s`.
`mIdx_of_mem`: if `s` lies in piece `m`, then `mIdx n s = m`, or `s` is the right end point of
piece `m < n` and `mIdx n s = m + 1`, `tIdx n s = 0`. Used to glue functions given on the pieces.
-/

@[expose] public noncomputable section

open Set

namespace ArithCoh.Theta.SpinRefine.Subdivide

variable {n : ℕ}

variable (n) in
/-- The piece of the parameter `s`. -/
def mIdx (s : ℝ) : Fin (n + 1) :=
  ⟨min ⌊((n + 1 : ℕ) : ℝ) * s⌋₊ n, Nat.lt_succ_of_le (min_le_right _ _)⟩

variable (n) in
/-- The local parameter of `s` in its piece. -/
def tIdx (s : ℝ) : ℝ := ((n + 1 : ℕ) : ℝ) * s - ((mIdx n s : ℕ) : ℝ)

theorem aff_tIdx (s : ℝ) : aff n (mIdx n s) (tIdx n s) = s := by
  unfold aff tIdx; field_simp [N_pos.ne']; ring

theorem tIdx_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : tIdx n s ∈ Icc (0 : ℝ) 1 := by
  have h0 : 0 ≤ ((n + 1 : ℕ) : ℝ) * s := mul_nonneg N_pos.le hs.1
  have h1 : ((n + 1 : ℕ) : ℝ) * s ≤ (n : ℝ) + 1 := by
    have := mul_le_mul_of_nonneg_left hs.2 (N_pos (n := n)).le; push_cast at this ⊢; linarith
  have hf := Nat.floor_le h0
  have hf' := Nat.lt_floor_add_one (((n + 1 : ℕ) : ℝ) * s)
  unfold tIdx mIdx
  rcases le_total ⌊((n + 1 : ℕ) : ℝ) * s⌋₊ n with h | h
  · simp only [min_eq_left h]
    exact ⟨by linarith, by linarith⟩
  · simp only [min_eq_right h]
    have : (n : ℝ) ≤ ⌊((n + 1 : ℕ) : ℝ) * s⌋₊ := by exact_mod_cast h
    exact ⟨by linarith, by linarith⟩

theorem mem_piece_mIdx {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    s ∈ Icc (((mIdx n s : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) ((((mIdx n s : ℕ) : ℝ) + 1) / ((n + 1 : ℕ) : ℝ)) := by
  have h := aff_mem_Icc (n := n) (m := (mIdx n s : ℕ)) (tIdx_mem (n := n) hs)
  rwa [aff_tIdx] at h

theorem tIdx_of_eq {s : ℝ} {m : Fin (n + 1)} (h : mIdx n s = m) :
    tIdx n s = ((n + 1 : ℕ) : ℝ) * s - ((m : ℕ) : ℝ) := by
  unfold tIdx; rw [h]

theorem mIdx_of_mem {m : Fin (n + 1)} {s : ℝ}
    (hs : s ∈ Icc (((m : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) ((((m : ℕ) : ℝ) + 1) / ((n + 1 : ℕ) : ℝ))) :
    mIdx n s = m ∨ ((m : ℕ) < n ∧ (mIdx n s : ℕ) = (m : ℕ) + 1 ∧ tIdx n s = 0) := by
  have hl : ((m : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * s := by
    have := (div_le_iff₀ N_pos).mp hs.1; linarith
  have hu : ((n + 1 : ℕ) : ℝ) * s ≤ ((m : ℕ) : ℝ) + 1 := by
    have := (le_div_iff₀ N_pos).mp hs.2; linarith
  have hmn : (m : ℕ) ≤ n := Nat.lt_succ_iff.mp m.2
  rcases hu.lt_or_eq with hlt | heq
  · left
    have hfl : ⌊((n + 1 : ℕ) : ℝ) * s⌋₊ = m :=
      (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg _) hl)).mpr ⟨hl, hlt⟩
    exact Fin.ext (by simp only [mIdx, hfl, min_eq_left hmn])
  · have hfl : ⌊((n + 1 : ℕ) : ℝ) * s⌋₊ = (m : ℕ) + 1 := by
      rw [heq]; exact_mod_cast Nat.floor_natCast ((m : ℕ) + 1)
    rcases hmn.lt_or_eq with hlt | hmeq
    · right
      have hmi : (mIdx n s : ℕ) = (m : ℕ) + 1 := by
        simp only [mIdx, hfl, min_eq_left (Nat.succ_le_of_lt hlt)]
      refine ⟨hlt, hmi, ?_⟩
      unfold tIdx; rw [hmi, heq]; push_cast; ring
    · left
      exact Fin.ext (by simp only [mIdx, hfl, hmeq, min_eq_right (Nat.le_succ n)])

theorem mIdx_one : (mIdx n 1 : ℕ) = n := by
  simp only [mIdx, mul_one, Nat.floor_natCast]; omega

theorem tIdx_one : tIdx n 1 = 1 := by
  unfold tIdx; rw [mIdx_one]; push_cast; ring

theorem mIdx_zero : mIdx n 0 = 0 := Fin.ext (by simp [mIdx])

theorem tIdx_zero : tIdx n 0 = 0 := by
  unfold tIdx; rw [mIdx_zero]; simp

end ArithCoh.Theta.SpinRefine.Subdivide
