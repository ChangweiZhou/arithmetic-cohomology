module

public import RequestProject.SerreLambda.CommonTwistPolyData
public import RequestProject.SerreLambda.TwistSumMatrixComposition
public import RequestProject.SerreLambda.PolyTotalMorphism

/-! The two actual common-resolution comparisons in polynomial coordinates.
The only intermediate factory hypothesis is a strict square of genuine
sheaf differentials; the exported left/right maps discharge it with the
squares forced by the common pullback construction. -/

@[expose] public section
noncomputable section
set_option synthInstance.maxHeartbeats 400000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Finset
open ArithCoh.Projective ArithCoh.Laurent ArithCoh.TwistGeneration ArithCoh.PNSerre

namespace ArithCoh.SerreLambda

variable (R : Type) [CommRing R] (N : ℕ) [IsNoetherianRing R]
  (F G : (space R N).Modules) [F.IsFinitePresentation] [G.IsFinitePresentation]
  (f : F ⟶ G)

section ToS3B
variable (H : (space R N).Modules) [H.IsFinitePresentation]
  (c : ∀ n, commonTwistTerm R N F G f n ⟶ resolutionTerm R N H n)

/-- The coordinate matrix of the actual same-column sheaf map. -/
def commonTwistComparisonMat (j : ℤ) (b a : ℕ) : L (Fin (N + 1)) R :=
  if h : j ≤ 0 ∧ b < (resolutionPresentation R N H (-j).toNat).rank ∧
      a < (commonTwistPresentation R N F G f (-j).toNat).rank then
    twistSumMat R N (c (-j).toNat) ⟨b, h.2.1⟩ ⟨a, h.2.2⟩
  else 0

lemma twistSumMat_commonTwistComparison_congr {k k' : ℕ} (h : k' = k) (b a : ℕ)
    (hb : b < (resolutionPresentation R N H k').rank)
    (ha : a < (commonTwistPresentation R N F G f k').rank) :
    twistSumMat R N (c k') ⟨b, hb⟩ ⟨a, ha⟩ =
      twistSumMat R N (c k) ⟨b, h ▸ hb⟩ ⟨a, h ▸ ha⟩ := by
  subst h
  rfl

lemma commonTwistComparisonMat_nat (k : ℕ) {j : ℤ} (hj : j = -k) (b a : ℕ)
    (hb : b < (resolutionPresentation R N H k).rank)
    (ha : a < (commonTwistPresentation R N F G f k).rank) :
    commonTwistComparisonMat R N F G f H c j b a =
      twistSumMat R N (c k) ⟨b, hb⟩ ⟨a, ha⟩ := by
  have hk : (-j).toNat = k := by omega
  unfold commonTwistComparisonMat
  rw [dif_pos ⟨by omega, hk ▸ hb, hk ▸ ha⟩]
  exact twistSumMat_commonTwistComparison_congr R N F G f H c hk b a _ _

/-- Turn a strict sheaf comparison into its actual polynomial comparison.
This requires no map between preselected global twist resolutions and no
projectivity assertion about the twist sheaves. -/
def commonTwistPolyHomToS3B (hN : 0 < N)
    (hc : ∀ n, commonTwistDifferential R N F G f n ≫ c n =
      c (n + 1) ≫ s3bTwistDifferential R N H n) :
    PolyDataHom (commonTwistPolyData R N F G f hN) (s3bPolyData R N H hN) where
  mat := commonTwistComparisonMat R N F G f H c
  poly j b a α hα := by
    unfold commonTwistComparisonMat at hα
    split_ifs at hα with h
    · obtain ⟨hp, hd⟩ := twistSumMat_poly hN (c (-j).toNat)
        ⟨b, h.2.1⟩ ⟨a, h.2.2⟩ α hα
      refine ⟨hp, ?_⟩
      change ∑ i, α i = s3bDeg R N H j - commonTwistDeg R N F G f j
      rw [hd, s3bDeg_nat R N H (-j).toNat (by omega),
        commonTwistDeg_nat R N F G f (-j).toNat (by omega)]
    · simp at hα
  comm j b a hb ha := by
    change b < s3bRank R N H j at hb
    change a < commonTwistRank R N F G f (j - 1) at ha
    change (∑ t ∈ range (commonTwistRank R N F G f j),
        toLaurentAlg (commonTwistComparisonMat R N F G f H c j b t) *
          toLaurentAlg (commonTwistMat R N F G f j t a)) =
      ∑ t ∈ range (s3bRank R N H (j - 1)),
        toLaurentAlg (s3bMat R N H j b t) *
          toLaurentAlg (commonTwistComparisonMat R N F G f H c (j - 1) t a)
    by_cases hj : j ≤ 0
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = -k := ⟨(-j).toNat, by omega⟩
      have e1 : -(k : ℤ) - 1 = -((k + 1 : ℕ) : ℤ) := by omega
      rw [s3bRank_nat R N H k rfl] at hb
      rw [e1, commonTwistRank_nat R N F G f (k + 1) rfl] at ha
      rw [e1, commonTwistRank_nat R N F G f k rfl,
        s3bRank_nat R N H (k + 1) rfl]
      rw [← Fin.sum_univ_eq_sum_range (fun t =>
        toLaurentAlg (commonTwistComparisonMat R N F G f H c (-(k : ℤ)) b t) *
          toLaurentAlg (commonTwistMat R N F G f (-(k : ℤ)) t a))]
      rw [← Fin.sum_univ_eq_sum_range (fun t =>
        toLaurentAlg (s3bMat R N H (-(k : ℤ)) b t) *
          toLaurentAlg (commonTwistComparisonMat R N F G f H c
            (-((k + 1 : ℕ) : ℤ)) t a))]
      calc
        _ = ∑ t : Fin (commonTwistPresentation R N F G f k).rank,
            toLaurentAlg (twistSumMat R N (c k) ⟨b, hb⟩ t) *
              toLaurentAlg (twistSumMat R N
                (commonTwistDifferential R N F G f k) t ⟨a, ha⟩) := by
          apply sum_congr rfl
          intro t _
          rw [commonTwistComparisonMat_nat R N F G f H c k rfl b t hb t.2,
            commonTwistMat_nat R N F G f k rfl t a t.2 ha]
        _ = ∑ t : Fin (resolutionPresentation R N H (k + 1)).rank,
            toLaurentAlg (twistSumMat R N (s3bTwistDifferential R N H k) ⟨b, hb⟩ t) *
              toLaurentAlg (twistSumMat R N (c (k + 1)) t ⟨a, ha⟩) :=
          twistSumMat_square (commonTwistDifferential R N F G f k) (c k)
            (c (k + 1)) (s3bTwistDifferential R N H k) (hc k) ⟨b, hb⟩ ⟨a, ha⟩
        _ = _ := by
          apply sum_congr rfl
          intro t _
          rw [s3bMat_nat R N H k rfl b t hb t.2,
            commonTwistComparisonMat_nat R N F G f H c (k + 1) rfl t a t.2 ha]
    · exfalso
      unfold s3bRank at hb
      rw [if_neg hj] at hb
      exact Nat.not_lt_zero _ hb

end ToS3B

/-- The literal common-to-left comparison, derived from the first pullback. -/
def commonTwistPolyLeft (hN : 0 < N) :
    PolyDataHom (commonTwistPolyData R N F G f hN) (s3bPolyData R N F hN) :=
  commonTwistPolyHomToS3B R N F G f F
    (fun n => (commonTwistStage R N F G f n).leftTermMap) hN
    (commonTwist_left_chain R N F G f)

/-- The literal common-to-right comparison, carrying the original morphism f. -/
def commonTwistPolyRight (hN : 0 < N) :
    PolyDataHom (commonTwistPolyData R N F G f hN) (s3bPolyData R N G hN) :=
  commonTwistPolyHomToS3B R N F G f G
    (fun n => (commonTwistStage R N F G f n).rightTermMap) hN
    (commonTwist_right_chain R N F G f)

/-- Totalization retains the original S3B signs and all nonpositive columns. -/
def commonTwistTotalCech (hN : 0 < N) :=
  (totT R N (commonTwistPolyData R N F G f hN)
    (allSlots (commonTwistPolyData R N F G f hN))
    (allSlots_ok (commonTwistPolyData R N F G f hN))).complex

end ArithCoh.SerreLambda
