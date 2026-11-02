module

public import RequestProject.PNSerreDuality.TwistSumLaurent
public import RequestProject.PNSerreDuality.S3BTwoTermCech

/-!
# The S3B resolution as a polynomial complex

The actual S3B resolution `⋯ → E₂ → E₁ → E₀ → F` of a finitely presented sheaf on `ℙᴺ_R` is a
complex of finite twist sums. Placing `E_k` in column `-k` and taking the polynomial matrices of the
actual S3B differentials (Gate C) gives a `PolyData` (`s3bPolyData`), with all columns `j ≤ 0`
(the resolution is not truncated). Consecutive matrices multiply to zero because consecutive S3B
differentials compose to zero (`s3bTwistDifferential_comp`).
-/

@[expose] public section
noncomputable section
set_option synthInstance.maxHeartbeats 400000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Finset
open ArithCoh.Projective ArithCoh.Laurent ArithCoh.TwistGeneration

namespace ArithCoh.PNSerre

variable (R : Type) [CommRing R] (N : ℕ) [IsNoetherianRing R]
  (F : (space R N).Modules) [F.IsFinitePresentation]

/-- **Consecutive S3B differentials compose to zero.** -/
@[reassoc (attr := simp)] theorem s3bTwistDifferential_comp (k : ℕ) :
    s3bTwistDifferential R N F (k + 1) ≫ s3bTwistDifferential R N F k = 0 := by
  conv_lhs => rw [show s3bTwistDifferential R N F k = resolutionπ R N F (k + 1) ≫
    eqToHom (resolutionKernel_succ R N F k) ≫ kernel.ι (resolutionπ R N F k) from rfl]
  rw [← Category.assoc, s3bTwistDifferential_comp_presentation, zero_comp]

/-- The rank of the S3B term in column `j` (zero for `j > 0`). -/
def s3bRank (j : ℤ) : ℕ := if j ≤ 0 then (resolutionPresentation R N F (-j).toNat).rank else 0

/-- The twist of the S3B term in column `j`. -/
def s3bDeg (j : ℤ) : ℤ := -((resolutionPresentation R N F (-j).toNat).degree : ℤ)

/-- The matrix of the S3B differential from column `j - 1` to column `j`. -/
def s3bMat (j : ℤ) (l l' : ℕ) : L (Fin (N + 1)) R :=
  if h : j ≤ 0 ∧ l < (resolutionPresentation R N F (-j).toNat).rank ∧
      l' < (resolutionPresentation R N F ((-j).toNat + 1)).rank then
    twistSumMat R N (s3bTwistDifferential R N F (-j).toNat) ⟨l, h.2.1⟩ ⟨l', h.2.2⟩
  else 0

/-- Transport of an entry along an equality of resolution indices. -/
lemma twistSumMat_s3b_congr {k k' : ℕ} (h : k' = k) (l l' : ℕ)
    (hl : l < (resolutionPresentation R N F k').rank)
    (hl' : l' < (resolutionPresentation R N F (k' + 1)).rank) :
    twistSumMat R N (s3bTwistDifferential R N F k') ⟨l, hl⟩ ⟨l', hl'⟩ =
      twistSumMat R N (s3bTwistDifferential R N F k) ⟨l, h ▸ hl⟩ ⟨l', h ▸ hl'⟩ := by
  subst h
  rfl

lemma s3bMat_nat (k : ℕ) {j : ℤ} (hj : j = -k) (l l' : ℕ)
    (hl : l < (resolutionPresentation R N F k).rank)
    (hl' : l' < (resolutionPresentation R N F (k + 1)).rank) :
    s3bMat R N F j l l' = twistSumMat R N (s3bTwistDifferential R N F k) ⟨l, hl⟩ ⟨l', hl'⟩ := by
  have hk : (-j).toNat = k := by omega
  unfold s3bMat
  rw [dif_pos ⟨by omega, hk ▸ hl, hk ▸ hl'⟩]
  exact twistSumMat_s3b_congr R N F hk l l' _ _

lemma s3bRank_nat (k : ℕ) {j : ℤ} (hj : j = -k) :
    s3bRank R N F j = (resolutionPresentation R N F k).rank := by
  unfold s3bRank
  rw [if_pos (by omega), show (-j).toNat = k by omega]

lemma s3bDeg_nat (k : ℕ) {j : ℤ} (hj : j = -k) :
    s3bDeg R N F j = -((resolutionPresentation R N F k).degree : ℤ) := by
  unfold s3bDeg
  rw [show (-j).toNat = k by omega]

/-- **The S3B resolution as a polynomial complex** (columns `j ≤ 0`, column `-k` is `E_k`). -/
def s3bPolyData (hN : 0 < N) : PolyData R N where
  deg := s3bDeg R N F
  rank := s3bRank R N F
  mat := s3bMat R N F
  mat_poly j l l' α hα := by
    unfold s3bMat at hα
    split_ifs at hα with h
    · obtain ⟨h1, h2⟩ := twistSumMat_poly hN (s3bTwistDifferential R N F (-j).toNat)
        ⟨l, h.2.1⟩ ⟨l', h.2.2⟩ α hα
      refine ⟨h1, ?_⟩
      rw [h2, s3bDeg_nat R N F (-j).toNat (by omega),
        s3bDeg_nat R N F ((-j).toNat + 1) (by omega)]
    · simp at hα
  mat_mul j l l'' hl hl'' := by
    by_cases hj : j ≤ 0
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = -k := ⟨(-j).toNat, by omega⟩
      have e1 : (-(k : ℤ) - 1) = -((k + 1 : ℕ) : ℤ) := by push_cast; ring
      have e2 : (-(k : ℤ) - 1 - 1) = -((k + 2 : ℕ) : ℤ) := by push_cast; ring
      rw [s3bRank_nat R N F k rfl] at hl
      rw [e2, s3bRank_nat R N F (k + 2) rfl] at hl''
      rw [e1, s3bRank_nat R N F (k + 1) rfl]
      rw [← Fin.sum_univ_eq_sum_range (fun l' => toLaurentAlg (s3bMat R N F (-(k : ℤ)) l l') *
        toLaurentAlg (s3bMat R N F (-((k + 1 : ℕ) : ℤ)) l' l''))]
      have := twistSumMat_mul_eq_zero (s3bTwistDifferential R N F (k + 1))
        (s3bTwistDifferential R N F k) (s3bTwistDifferential_comp R N F k) ⟨l, hl⟩ ⟨l'', hl''⟩
      rw [← this]
      refine sum_congr rfl fun a' _ => ?_
      rw [s3bMat_nat R N F k rfl l a' hl a'.2, s3bMat_nat R N F (k + 1) rfl a' l'' a'.2 hl'']
    · exfalso
      unfold s3bRank at hl
      rw [if_neg hj] at hl
      exact Nat.not_lt_zero _ hl

end ArithCoh.PNSerre
