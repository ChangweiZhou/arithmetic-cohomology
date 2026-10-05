module

public import RequestProject.SerreLambda.PolyTotalTraceNaturality
public import RequestProject.SerreLambda.P1SerreTargetComparison
public import RequestProject.SerreLambda.S3BSerreLocalMap

/-! The actual P¹ S3B augmentation as a polynomial chain map to one twist.
The chain equation is proved from the original augmentation, and strict total
trace naturality is then obtained from the original all-column pairing.
No intended trace square or determinant map is supplied as a premise. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Finset NumberField
open ArithCoh.Projective ArithCoh.RelativeCanonical ArithCoh.PNSerre
open ArithCoh.Laurent ArithCoh.TwistGeneration

namespace ArithCoh.SerreLambda

section OneColumn
variable (R : Type) [CommRing R]

/-- The literal one-column polynomial complex for `O(n)` on P¹. -/
def p1OneColumnPolyData (n : ℤ) : PolyData R 1 where
  deg _ := n
  rank j := if j = 0 then 1 else 0
  mat _ _ _ := 0
  mat_poly _ _ _ _ h := by simp at h
  mat_mul _ _ _ _ _ := by simp

end OneColumn

section Augmentation
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (F : (space R 1).Modules) [F.IsFinitePresentation]
  (n : ℤ) (e : F ⟶ PNTwist R 1 n)

/-- The original S3B augmentation, followed by the specified genuine
source-sheaf map and the actual singleton coproduct injection. -/
def p1S3BAugmentationToOne : resolutionTerm R 1 F 0 ⟶
    twistSum R 1 (fun _ : Fin 1 => n) :=
  resolutionπ R 1 F 0 ≫ e ≫ twistSumι R 1 (fun _ : Fin 1 => n) 0

theorem p1S3BAugmentationToOne_closed :
    s3bTwistDifferential R 1 F 0 ≫ p1S3BAugmentationToOne R F n e = 0 := by
  rw [p1S3BAugmentationToOne, ← Category.assoc, ← Category.assoc,
    s3bTwistDifferential_comp_presentation, zero_comp, zero_comp]

/-- Only column zero is nonzero; its entries are the actual polynomial
coordinates of the genuine augmentation map. -/
def p1S3BAugmentationMatrix (j : ℤ) (b a : ℕ) : L (Fin 2) R :=
  if h : j = 0 ∧ b < 1 ∧ a < (resolutionPresentation R 1 F 0).rank then
    twistSumMat R 1 (p1S3BAugmentationToOne R F n e) ⟨b, h.2.1⟩ ⟨a, h.2.2⟩
  else 0

theorem p1S3BAugmentationMatrix_zero (b a : ℕ) (hb : b < 1)
    (ha : a < (resolutionPresentation R 1 F 0).rank) :
    p1S3BAugmentationMatrix R F n e 0 b a =
      twistSumMat R 1 (p1S3BAugmentationToOne R F n e) ⟨b, hb⟩ ⟨a, ha⟩ := by
  rw [p1S3BAugmentationMatrix, dif_pos ⟨rfl, hb, ha⟩]

/-- The actual S3B augmentation supplies every polynomial-chain-map field;
the only nontrivial chain equation is its original degree-minus-one boundary. -/
def p1S3BAugmentationPolyMap :
    PolyDataHom (s3bPolyData R 1 F (by decide)) (p1OneColumnPolyData R n) where
  mat := p1S3BAugmentationMatrix R F n e
  poly j b a α hα := by
    unfold p1S3BAugmentationMatrix at hα
    split_ifs at hα with h
    · obtain ⟨hj, hb, ha⟩ := h
      subst j
      obtain ⟨hp, hd⟩ := twistSumMat_poly (show 0 < 1 by decide)
        (p1S3BAugmentationToOne R F n e) ⟨b, hb⟩ ⟨a, ha⟩ α hα
      refine ⟨hp, ?_⟩
      change ∑ i, α i = n - s3bDeg R 1 F 0
      rw [s3bDeg_nat R 1 F 0 (by simp)]
      exact hd
    · simp at hα
  comm j b a hb ha := by
    classical
    change b < (if j = 0 then 1 else 0) at hb
    by_cases hj : j = 0
    · subst j
      rw [if_pos rfl] at hb
      change a < s3bRank R 1 F (-1) at ha
      rw [s3bRank_nat R 1 F 1 (by norm_num)] at ha
      change (∑ t ∈ range (s3bRank R 1 F 0),
        toLaurentAlg (p1S3BAugmentationMatrix R F n e 0 b t) *
          toLaurentAlg (s3bMat R 1 F 0 t a)) =
        ∑ t ∈ range (if (-1 : ℤ) = 0 then 1 else 0),
          toLaurentAlg (0 : L (Fin 2) R) *
            toLaurentAlg (p1S3BAugmentationMatrix R F n e (-1) t a)
      simp only [toLaurentAlg_zero, zero_mul, sum_const_zero]
      rw [s3bRank_nat R 1 F 0 (by simp)]
      rw [← Fin.sum_univ_eq_sum_range (fun t =>
        toLaurentAlg (p1S3BAugmentationMatrix R F n e 0 b t) *
          toLaurentAlg (s3bMat R 1 F 0 t a))]
      have hzero := twistSumMat_mul_eq_zero (s3bTwistDifferential R 1 F 0)
        (p1S3BAugmentationToOne R F n e) (p1S3BAugmentationToOne_closed R F n e)
        ⟨b, hb⟩ ⟨a, ha⟩
      rw [← hzero]
      apply sum_congr rfl
      intro t ht
      rw [p1S3BAugmentationMatrix_zero R F n e b t hb t.2,
        s3bMat_nat R 1 F 0 (by simp) t a t.2 ha]
    · simp only [if_neg hj] at hb
      exact False.elim (Nat.not_lt_zero _ hb)

/-- The original S3B total trace commutes strictly with the actual
augmentation matrix and its literal transpose, before passing to cohomology. -/
theorem p1S3BAugmentationTrace_naturality :
    (p1S3BAugmentationPolyMap R F n e).dualTotalMap ≫
        s3bTotalTraceMap R 1 F (by decide) =
      localTotTraceMap R 1 (p1OneColumnPolyData R n)
        (allSlots (p1OneColumnPolyData R n)) (allSlots_ok (p1OneColumnPolyData R n)) ≫
          dualCxMap (N := (1 : ℤ)) (p1S3BAugmentationPolyMap R F n e).primalTotalMap :=
  (p1S3BAugmentationPolyMap R F n e).localTotTraceMap_naturality

end Augmentation

section Arithmetic
variable (K : Type) [Field K] [NumberField K] (n : ℤ)

local instance :
    ((Scheme.Modules.pushforward (p1SerreLCICurve K).embedding).obj
      (PNTwist (𝓞 K) 1 n)).IsFinitePresentation :=
  s3bArithmeticSource_isFinitePresentation (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n)
    (pnTwist_locallyRankOne (𝓞 K) 1 n)

/-- For the actual P¹ arithmetic source, the only extra sheaf map is the
canonical identity-pushforward isomorphism. No comparison is an input. -/
def p1ArithmeticAugmentationPolyMap :=
  p1S3BAugmentationPolyMap (𝓞 K)
    ((Scheme.Modules.pushforward (p1SerreLCICurve K).embedding).obj (PNTwist (𝓞 K) 1 n))
    n ((Scheme.Modules.pushforwardId (space (𝓞 K) 1)).hom.app (PNTwist (𝓞 K) 1 n))

/-- The strict trace square for the actual identity-embedded arithmetic
projective line, with the actual all-column S3B resolution retained. -/
theorem p1ArithmeticAugmentationTrace_naturality :
    (p1ArithmeticAugmentationPolyMap K n).dualTotalMap ≫
        s3bTotalTraceMap (𝓞 K) 1
          ((Scheme.Modules.pushforward (p1SerreLCICurve K).embedding).obj
            (PNTwist (𝓞 K) 1 n)) (by decide) =
      localTotTraceMap (𝓞 K) 1 (p1OneColumnPolyData (𝓞 K) n)
        (allSlots (p1OneColumnPolyData (𝓞 K) n))
        (allSlots_ok (p1OneColumnPolyData (𝓞 K) n)) ≫
          dualCxMap (N := (1 : ℤ)) (p1ArithmeticAugmentationPolyMap K n).primalTotalMap :=
  (p1ArithmeticAugmentationPolyMap K n).localTotTraceMap_naturality

end Arithmetic

end ArithCoh.SerreLambda
