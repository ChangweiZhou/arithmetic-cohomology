module

public import RequestProject.Archimedean.ThetaFamily.AbelConcatInterval

/-!
# The actual appended breakpoint sequence

The common seam is identified by the original endpoint equations. Non-strict
monotonicity and repeated breakpoints are preserved, without a positive-length
assumption on either sequence.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.ThetaFamily

def abelConcatTimes (t s : ℕ → unitInterval) (n : ℕ) (k : ℕ) : unitInterval :=
  if k < n then abelLeftHalf (t k) else abelRightHalf (s (k - n))

theorem abelConcatTimes_left (t s : ℕ → unitInterval) (n : ℕ)
    (htn : t n = 1) (hs0 : s 0 = 0) {k : ℕ} (hk : k ≤ n) :
    abelConcatTimes t s n k = abelLeftHalf (t k) := by
  by_cases h : k < n
  · exact if_pos h
  · have he : k = n := Nat.le_antisymm hk (Nat.le_of_not_gt h)
    subst k
    simp only [abelConcatTimes, lt_self_iff_false, if_false, Nat.sub_self, hs0, htn]
    exact abelHalf_seam.symm

theorem abelConcatTimes_right (t s : ℕ → unitInterval) (n k : ℕ) :
    abelConcatTimes t s n (n + k) = abelRightHalf (s k) := by
  simp only [abelConcatTimes, Nat.not_lt.mpr (Nat.le_add_right n k), if_false,
    Nat.add_sub_cancel_left]

theorem abelConcatTimes_monotone (t s : ℕ → unitInterval) (n : ℕ)
    (ht : Monotone t) (hs : Monotone s) : Monotone (abelConcatTimes t s n) := by
  intro i j hij
  by_cases hj : j < n
  · have hi : i < n := lt_of_le_of_lt hij hj
    simp only [abelConcatTimes, if_pos hi, if_pos hj]
    exact abelLeftHalf_monotone (ht hij)
  · by_cases hi : i < n
    · simp only [abelConcatTimes, if_pos hi, if_neg hj]
      exact abelLeftHalf_le_rightHalf _ _
    · simp only [abelConcatTimes, if_neg hi, if_neg hj]
      exact abelRightHalf_monotone (hs (Nat.sub_le_sub_right hij n))

theorem abelConcatTimes_first (t s : ℕ → unitInterval) (n : ℕ)
    (ht0 : t 0 = 0) (htn : t n = 1) (hs0 : s 0 = 0) :
    abelConcatTimes t s n 0 = 0 := by
  rw [abelConcatTimes_left t s n htn hs0 (Nat.zero_le n), ht0, abelLeftHalf_zero]

theorem abelConcatTimes_last (t s : ℕ → unitInterval) (n m : ℕ)
    (hsm : s m = 1) : abelConcatTimes t s n (n + m) = 1 := by
  rw [abelConcatTimes_right, hsm, abelRightHalf_one]

end ArithCoh.Archimedean.ThetaFamily
