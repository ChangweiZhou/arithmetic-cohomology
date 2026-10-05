module

public import RequestProject.SerreLambda.CommonTwistResolution
public import RequestProject.PNSerreDuality.S3BPolyData

/-! The genuine common finite-twist resolution in the original Laurent columns.
No replacement resolution or comparison square is postulated. Its matrices
are the accepted coordinates of the constructed sheaf differentials. -/

@[expose] public section
noncomputable section
set_option synthInstance.maxHeartbeats 400000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Finset
open ArithCoh.Projective ArithCoh.Laurent ArithCoh.TwistGeneration ArithCoh.PNSerre

namespace ArithCoh.SerreLambda

variable (R : Type) [CommRing R] (N : ℕ) [IsNoetherianRing R]
  (F G : (space R N).Modules) [F.IsFinitePresentation] [G.IsFinitePresentation]
  (f : F ⟶ G)

/-- The actual chosen presentation already used in the common sheaf resolution. -/
abbrev commonTwistPresentation (n : ℕ) :=
  (commonTwistStage R N F G f n).presentation

/-- The rank of the common finite-twist term in column `j` (zero for `j > 0`). -/
def commonTwistRank (j : ℤ) : ℕ := if j ≤ 0 then (commonTwistPresentation R N F G f (-j).toNat).rank else 0

/-- The twist of the common finite-twist term in column `j`. -/
def commonTwistDeg (j : ℤ) : ℤ := -((commonTwistPresentation R N F G f (-j).toNat).degree : ℤ)

/-- The matrix of the common finite-twist differential from column `j - 1` to column `j`. -/
def commonTwistMat (j : ℤ) (l l' : ℕ) : L (Fin (N + 1)) R :=
  if h : j ≤ 0 ∧ l < (commonTwistPresentation R N F G f (-j).toNat).rank ∧
      l' < (commonTwistPresentation R N F G f ((-j).toNat + 1)).rank then
    twistSumMat R N (commonTwistDifferential R N F G f (-j).toNat) ⟨l, h.2.1⟩ ⟨l', h.2.2⟩
  else 0

/-- Transport of an entry along an equality of resolution indices. -/
lemma twistSumMat_commonTwist_congr {k k' : ℕ} (h : k' = k) (l l' : ℕ)
    (hl : l < (commonTwistPresentation R N F G f k').rank)
    (hl' : l' < (commonTwistPresentation R N F G f (k' + 1)).rank) :
    twistSumMat R N (commonTwistDifferential R N F G f k') ⟨l, hl⟩ ⟨l', hl'⟩ =
      twistSumMat R N (commonTwistDifferential R N F G f k) ⟨l, h ▸ hl⟩ ⟨l', h ▸ hl'⟩ := by
  subst h
  rfl

lemma commonTwistMat_nat (k : ℕ) {j : ℤ} (hj : j = -k) (l l' : ℕ)
    (hl : l < (commonTwistPresentation R N F G f k).rank)
    (hl' : l' < (commonTwistPresentation R N F G f (k + 1)).rank) :
    commonTwistMat R N F G f j l l' = twistSumMat R N (commonTwistDifferential R N F G f k) ⟨l, hl⟩ ⟨l', hl'⟩ := by
  have hk : (-j).toNat = k := by omega
  unfold commonTwistMat
  rw [dif_pos ⟨by omega, hk ▸ hl, hk ▸ hl'⟩]
  exact twistSumMat_commonTwist_congr R N F G f hk l l' _ _

lemma commonTwistRank_nat (k : ℕ) {j : ℤ} (hj : j = -k) :
    commonTwistRank R N F G f j = (commonTwistPresentation R N F G f k).rank := by
  unfold commonTwistRank
  rw [if_pos (by omega), show (-j).toNat = k by omega]

lemma commonTwistDeg_nat (k : ℕ) {j : ℤ} (hj : j = -k) :
    commonTwistDeg R N F G f j = -((commonTwistPresentation R N F G f k).degree : ℤ) := by
  unfold commonTwistDeg
  rw [show (-j).toNat = k by omega]

/-- **The common finite-twist resolution as a polynomial complex** (columns `j ≤ 0`, column `-k` is `E_k`). -/
def commonTwistPolyData (hN : 0 < N) : PolyData R N where
  deg := commonTwistDeg R N F G f
  rank := commonTwistRank R N F G f
  mat := commonTwistMat R N F G f
  mat_poly j l l' α hα := by
    unfold commonTwistMat at hα
    split_ifs at hα with h
    · obtain ⟨h1, h2⟩ := twistSumMat_poly hN (commonTwistDifferential R N F G f (-j).toNat)
        ⟨l, h.2.1⟩ ⟨l', h.2.2⟩ α hα
      refine ⟨h1, ?_⟩
      rw [h2, commonTwistDeg_nat R N F G f (-j).toNat (by omega),
        commonTwistDeg_nat R N F G f ((-j).toNat + 1) (by omega)]
    · simp at hα
  mat_mul j l l'' hl hl'' := by
    by_cases hj : j ≤ 0
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = -k := ⟨(-j).toNat, by omega⟩
      have e1 : (-(k : ℤ) - 1) = -((k + 1 : ℕ) : ℤ) := by push_cast; ring
      have e2 : (-(k : ℤ) - 1 - 1) = -((k + 2 : ℕ) : ℤ) := by push_cast; ring
      rw [commonTwistRank_nat R N F G f k rfl] at hl
      rw [e2, commonTwistRank_nat R N F G f (k + 2) rfl] at hl''
      rw [e1, commonTwistRank_nat R N F G f (k + 1) rfl]
      rw [← Fin.sum_univ_eq_sum_range (fun l' => toLaurentAlg (commonTwistMat R N F G f (-(k : ℤ)) l l') *
        toLaurentAlg (commonTwistMat R N F G f (-((k + 1 : ℕ) : ℤ)) l' l''))]
      have := twistSumMat_mul_eq_zero (commonTwistDifferential R N F G f (k + 1))
        (commonTwistDifferential R N F G f k) (commonTwistDifferential_comp R N F G f k) ⟨l, hl⟩ ⟨l'', hl''⟩
      rw [← this]
      refine sum_congr rfl fun a' _ => ?_
      rw [commonTwistMat_nat R N F G f k rfl l a' hl a'.2, commonTwistMat_nat R N F G f (k + 1) rfl a' l'' a'.2 hl'']
    · exfalso
      unfold commonTwistRank at hl
      rw [if_neg hj] at hl
      exact Nat.not_lt_zero _ hl

end ArithCoh.SerreLambda
