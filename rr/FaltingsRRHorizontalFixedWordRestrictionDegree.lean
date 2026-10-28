import FaltingsRRHorizontalNormTensorDegree
import FaltingsRRHorizontalPrimeRestrictionDegree
import FaltingsRRHorizontalUnitConstant
import FaltingsRRActualHorizontalHeadGram

/-! SOURCE ONLY / UNCOMPILED. Exact finite06 signed power/list readback.
The actual tensor point determinant and singleton restriction-degree owners
now both have source bodies. No degree/readback premise replaces either
application. The original list and intermediate head packets are retained;
Lean elaboration and kernel validation remain deferred. -/
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.SerreLambda ArithCoh.Archimedean
open ArithCoh.Faltings.Calculus ArithCoh.DRR.HorizontalIteration
open scoped Classical BigOperators
local macro "wordLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "wordDatum%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFiniteSignedPointGreenNorm
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "restrDeg%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualRestrictionDegree
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local notation "Prime" => (wordLines% actualRRPrime) C
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "hO" => locallyRankOne_unit C.X
local instance (w : InfinitePlace K) : TopologicalSpace (ComplexRationalPoint C w.embedding) :=
  complexRationalPointTopology C w.embedding
variable
  (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition C w.embedding hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity C w.embedding hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : ∀ w : InfinitePlace K, PreconnectedSpace (ComplexRationalPoint C w.embedding))
local notation "Q[" q "]" => (wordLines% actualRRPrimePositive) C hregular hdim q
local notation "I[" q "]" => (wordLines% actualRRPrimeNegative) C q
local notation "hQ[" q "]" => (wordLines% actualRRPrimePositive_locallyRankOne) C hregular hdim q
local notation "hI[" q "]" => (wordLines% actualRRPrimeNegative_locallyRankOne) C hregular hdim q
local notation "dQ[" q "]" => fun (w : InfinitePlace K) => (wordDatum% actualRRPrimePositivePointGreenDatum)
  C hregular hdim w.embedding hSmooth (P w) (A w) (hConnected w) q
local notation "dI[" q "]" => fun (w : InfinitePlace K) => (wordDatum% actualRRPrimeNegativePointGreenDatum)
  C hregular hdim w.embedding hSmooth (P w) (A w) (hConnected w) q
local notation "Pow[" q "," s "," n "]" => (wordLines% actualRRPrimePower) C hregular hdim q s n
local notation "hPow[" q "," s "," n "]" => (wordLines% actualRRPrimePower_locallyRankOne) C hregular hdim q s n
local notation "dPow[" q "," s "," n "]" => fun (w : InfinitePlace K) => (wordDatum% actualRRPrimePowerPointGreenDatum)
  C hregular hdim w.embedding hSmooth (P w) (A w) (hConnected w) q s n
local notation "Tail[" d "," ps "]" => (wordLines% actualRRFiniteSheafList) C hregular hdim d ps
local notation "hTail[" d "," ps "]" => (wordLines% actualRRFiniteSheafList_locallyRankOne) C hregular hdim d ps
local notation "dTail[" d "," ps "]" => fun (w : InfinitePlace K) => (wordDatum% actualRRFiniteSheafListPointGreenDatum)
  C hregular hdim w.embedding hSmooth (P w) (A w) (hConnected w) d ps

section AnyHorizontalRestriction
variable (E : RelEffCartierDivisor C.f) [IsIntegral E.D]

/-- Primitive positive degree is still the original independent restricted
canonical norm line with its computed point metric. It is not an I-value input. -/
def actualRRPrimitivePositiveRestrictionDegree (q : Prime) : ℝ :=
  actualRRDatumRestrictionDegree C E Q[q] hQ[q] dQ[q]

theorem actualRRPrimitiveNegativeRestrictionDegree (q : Prime) :
    actualRRDatumRestrictionDegree C E I[q] hI[q] dI[q] =
      -actualRRPrimitivePositiveRestrictionDegree C hregular hdim hSmooth P A hConnected E q := by
  have ht := actualRRDatumRestrictionDegree_tensor C E I[q] Q[q] hI[q] hQ[q] dI[q] dQ[q]
  have hi := actualRRDatumRestrictionDegree_iso C E (sheafTensor I[q] Q[q]) O
    (sheafTensor_locallyRankOne I[q] Q[q] hI[q] hQ[q]) hO
    ((wordLines% actualRRPrimeNegativePositiveIso) C hregular hdim q)
    (fun (w : InfinitePlace K) => (wordDatum% actualRRUnitPointGreenDatum) C w.embedding)
  have hd : (fun (w : InfinitePlace K) (t : ComplexRationalPoint C w.embedding) => (wordDatum% actualRRTensorPointGreenDatum)
      C w.embedding I[q] Q[q] hI[q] hQ[q] t (dI[q] w t) (dQ[q] w t)) =
    (fun (w : InfinitePlace K) => actualRRDatumPullback C
      ((wordLines% actualRRPrimeNegativePositiveIso) C hregular hdim q) w.embedding
      ((wordDatum% actualRRUnitPointGreenDatum) C w.embedding)) := by
    funext w t
    exact actualRRPrimeInverseDatum_evaluation C hregular hdim w.embedding hSmooth
      (P w) (A w) (hConnected w) q t
  rw [hd, hi, actualRRDatumRestrictionDegree_unit C E] at ht
  change _ = -actualRRDatumRestrictionDegree C E Q[q] hQ[q] dQ[q]
  linarith

/-- Natural-number powers telescope along the original literal tensor fold. -/
theorem actualRRPrimePowerRestrictionDegree (q : Prime) (positive : Bool) (n : ℕ) :
    actualRRDatumRestrictionDegree C E Pow[q,positive,n] hPow[q,positive,n] dPow[q,positive,n] =
      (if positive then (n : ℝ) else -(n : ℝ)) *
        actualRRPrimitivePositiveRestrictionDegree C hregular hdim hSmooth P A hConnected E q := by
  induction n with
  | zero =>
      rw [show (if positive then ((0 : ℕ) : ℝ) else -((0 : ℕ) : ℝ)) = 0 by
        cases positive <;> simp, zero_mul]
      exact actualRRDatumRestrictionDegree_unit C E
  | succ n ih =>
      cases positive with
      | false =>
          change actualRRDatumRestrictionDegree C E (sheafTensor I[q] Pow[q,false,n]) _
            (fun (w : InfinitePlace K) (t : ComplexRationalPoint C w.embedding) => (wordDatum% actualRRTensorPointGreenDatum) C w.embedding
              I[q] Pow[q,false,n] hI[q] hPow[q,false,n] t (dI[q] w t) (dPow[q,false,n] w t)) = _
          rw [actualRRDatumRestrictionDegree_tensor, actualRRPrimitiveNegativeRestrictionDegree,
            ih]
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_add, Nat.cast_one]
          ring
      | true =>
          change actualRRDatumRestrictionDegree C E (sheafTensor Q[q] Pow[q,true,n]) _
            (fun (w : InfinitePlace K) (t : ComplexRationalPoint C w.embedding) => (wordDatum% actualRRTensorPointGreenDatum) C w.embedding
              Q[q] Pow[q,true,n] hQ[q] hPow[q,true,n] t (dQ[q] w t) (dPow[q,true,n] w t)) = _
          rw [actualRRDatumRestrictionDegree_tensor, ih]
          change actualRRPrimitivePositiveRestrictionDegree C hregular hdim hSmooth P A hConnected E q
            + _ = _
          simp only [↓reduceIte, Nat.cast_add, Nat.cast_one]
          ring

theorem actualRRIntegerPrimeRestrictionDegree (q : Prime) (z : ℤ) :
    actualRRDatumRestrictionDegree C E
      ((wordLines% actualRRIntegerPrimeSheaf) C hregular hdim q z)
      ((wordLines% actualRRIntegerPrimeSheaf_locallyRankOne) C hregular hdim q z)
      (fun (w : InfinitePlace K) => (wordDatum% actualRRIntegerPrimePointGreenDatum)
        C hregular hdim w.embedding hSmooth (P w) (A w) (hConnected w) q z) =
    (z : ℝ) * actualRRPrimitivePositiveRestrictionDegree C hregular hdim hSmooth P A hConnected E q := by
  cases z with
  | ofNat n => exact actualRRPrimePowerRestrictionDegree C hregular hdim hSmooth P A hConnected E q true n
  | negSucc n => simpa only [Int.cast_negSucc, Nat.cast_add, Nat.cast_one] using
      actualRRPrimePowerRestrictionDegree C hregular hdim hSmooth P A hConnected E q false (n+1)

theorem actualRRFiniteWordRestrictionDegree (d : Prime →₀ ℤ) (ps : List Prime) :
    actualRRDatumRestrictionDegree C E Tail[d,ps] hTail[d,ps] dTail[d,ps] =
      (ps.map (fun q => (d q : ℝ) *
        actualRRPrimitivePositiveRestrictionDegree C hregular hdim hSmooth P A hConnected E q)).sum := by
  induction ps with
  | nil => exact actualRRDatumRestrictionDegree_unit C E
  | cons q ps ih =>
      change actualRRDatumRestrictionDegree C E
        (sheafTensor ((wordLines% actualRRIntegerPrimeSheaf) C hregular hdim q (d q)) Tail[d,ps]) _
        (fun (w : InfinitePlace K) (t : ComplexRationalPoint C w.embedding) => (wordDatum% actualRRTensorPointGreenDatum) C w.embedding _ _ _ _ t
          ((wordDatum% actualRRIntegerPrimePointGreenDatum)
            C hregular hdim w.embedding hSmooth (P w) (A w) (hConnected w) q (d q) t)
          (dTail[d,ps] w t)) = _
      rw [actualRRDatumRestrictionDegree_tensor, actualRRIntegerPrimeRestrictionDegree, ih]
      rfl
/-- The retained canonical restriction frame norm of O(D) at t = 0 is the
datum frame norm of the SAME finite-list point datum (entrywise readback). -/
theorem actualRRRestrictionCanonicalFrameNorm_eq_datum (w : InfinitePlace K)
    (D : (wordLines% actualRRDivisor) C) :
    actualRRRestrictionCanonicalFrameNorm C E w.embedding hregular hdim hSmooth (P w) (A w)
      (hConnected w) D 0 =
    actualRRDatumRestrictionFrameNorm C E ((wordLines% actualRRDivisorSheaf) C hregular hdim D)
      ((wordLines% actualRRDivisorSheaf_locallyRankOne) C hregular hdim D) w.embedding
      (dTail[D.1, D.1.support.toList] w) := by
  rw [actualRRRestrictionCanonicalFrameNorm_eq_det]
  unfold actualRRDatumRestrictionFrameNorm
  refine congrArg (fun M => ‖Matrix.det M‖) ?_
  funext i k
  rw [restrDeg% actualRRRestrictionCanonicalMetricMatrix_apply, actualRRSupportFrameMetricMatrix_apply,
    restrDeg% actualRRRestrictionCanonicalEvaluationMatrix.eq_1]
  rfl
end AnyHorizontalRestriction

section ActualIntersection
variable (p : ((wordLines% actualRRPrime) C)) (hp : (C.f p.1).asIdeal = ⊥)
local notation "E" => (wordLines% actualRRHorizontalCartier) C hregular hdim p hp
local instance : IsIntegral (E).D := (wordLines% actualRRPrimeClosure_isIntegral) C p
local notation "κ" => actualRRPrimeIntersectionKernel C hregular hdim hSmooth P A hConnected

/-- Singleton readback is attached to the primitive positive datum by the
TWO literal unit factors, not by inferring metric equality from Pic. -/
theorem actualRRPrimitivePositiveRestrictionDegree_eq_intersection (q : Prime) :
    actualRRPrimitivePositiveRestrictionDegree C hregular hdim hSmooth P A hConnected E q = κ p q := by
  let D := finitePrime Prime (InfinitePlace K) q
  have hsingle := actualRRHorizontalPrimeRestriction_degree_eq_intersection
    C hregular hdim hSmooth P A hConnected p hp q
  have hread : (actualRRMetrizedHorizontalRestriction
      C hregular hdim hSmooth P A hConnected D p hp).arakelovDegree =
      actualRRDatumRestrictionDegree C E
        ((wordLines% actualRRDivisorSheaf) C hregular hdim D)
        ((wordLines% actualRRDivisorSheaf_locallyRankOne) C hregular hdim D)
        (dTail[D.1,D.1.support.toList]) := by
    unfold actualRRMetrizedHorizontalRestriction MetrizedFractionalLine.arakelovDegree
      actualRRDatumRestrictionDegree
    dsimp only
    congr 1
    refine Finset.sum_congr rfl fun w _ => ?_
    unfold actualRRRestrictionNormLogScale
    rw [show D.2 w = 0 from rfl, actualRRRestrictionCanonicalFrameNorm_eq_datum C hregular hdim
      hSmooth P A hConnected E w D]
  rw [hread] at hsingle
  have hword := actualRRFiniteWordRestrictionDegree C hregular hdim hSmooth P A hConnected E
    D.1 D.1.support.toList
  have hcollapse : (D.1.support.toList.map (fun r => (D.1 r : ℝ) *
      actualRRPrimitivePositiveRestrictionDegree C hregular hdim hSmooth P A hConnected E r)).sum =
      actualRRPrimitivePositiveRestrictionDegree C hregular hdim hSmooth P A hConnected E q := by
    simp only [D, finitePrime, includeFinite, Finsupp.support_single_ne_zero _ one_ne_zero,
      Finset.toList_singleton, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Finsupp.single_eq_same, Int.cast_one, one_mul, add_zero]
  exact hcollapse.symm.trans (hword.symm.trans hsingle)

/-- Exact numerical degree of the SAME literal finite list. -/
theorem actualRRFiniteWordRestrictionDegree_eq_intersection (d : Prime →₀ ℤ) (ps : List Prime) :
    actualRRDatumRestrictionDegree C E Tail[d,ps] hTail[d,ps] dTail[d,ps] =
      (ps.map (fun q => (d q : ℝ) * κ p q)).sum := by
  rw [actualRRFiniteWordRestrictionDegree]
  simp_rw [actualRRPrimitivePositiveRestrictionDegree_eq_intersection C hregular hdim hSmooth P A hConnected p hp]

/-- Final head receiver used by the original signed horizontal chi telescope.
It retains the same finite06 packet; positive associator transport is exactly
the arithmetic iso already composed into HeadUpperGreenDatum. -/
theorem actualRRHorizontalHeadRestrictionLine_degree (positive : Bool)
    (d : Prime →₀ ℤ) (ps : List Prime) (k : ℕ) :
    (actualRRHorizontalHeadRestrictionLine C hregular hdim hSmooth P A hConnected
      p hp positive d ps k).arakelovDegree =
    (ps.map (fun q => (d q : ℝ) * κ p q)).sum +
      (if positive then (k+1 : ℝ) else -(k : ℝ)) * κ p p := by
  have hread : (actualRRHorizontalHeadRestrictionLine C hregular hdim hSmooth P A hConnected
      p hp positive d ps k).arakelovDegree =
    actualRRDatumRestrictionDegree C E
      (actualRRHorizontalHeadUpperLine C hregular hdim p positive d ps k)
      (actualRRHorizontalHeadUpperLine_rank C hregular hdim p positive d ps k)
      (fun (w : InfinitePlace K) => actualRRHorizontalHeadUpperGreenDatum C hregular hdim w.embedding
        hSmooth (P w) (A w) (hConnected w) p positive d ps k) := by
    unfold actualRRHorizontalHeadRestrictionLine MetrizedFractionalLine.arakelovDegree
      actualRRDatumRestrictionDegree
    dsimp only
    congr 1
    refine Finset.sum_congr rfl fun w _ => ?_
    have h := actualRRHorizontalHeadRestrictionFrameNorm_eq_det C hregular hdim w.embedding
      hSmooth (P w) (A w) (hConnected w) p hp positive d ps k
    dsimp only at h
    rw [h]
    rfl
  rw [hread]
  have htail := actualRRFiniteWordRestrictionDegree_eq_intersection C hregular hdim hSmooth
    P A hConnected p hp d ps
  have hpow (s : Bool) (n : ℕ) := actualRRPrimePowerRestrictionDegree C hregular hdim hSmooth
    P A hConnected E p s n
  simp_rw [actualRRPrimitivePositiveRestrictionDegree_eq_intersection C hregular hdim hSmooth P A hConnected p hp] at hpow
  cases positive with
  | false =>
      change actualRRDatumRestrictionDegree C E (sheafTensor Pow[p,false,k] Tail[d,ps]) _
        (fun (w : InfinitePlace K) (t : ComplexRationalPoint C w.embedding) => (wordDatum% actualRRTensorPointGreenDatum) C w.embedding _ _ _ _ t
          (dPow[p,false,k] w t) (dTail[d,ps] w t)) = _
      rw [actualRRDatumRestrictionDegree_tensor, htail, hpow false k]
      simp only [Bool.false_eq_true, ↓reduceIte]
      ring
  | true =>
      let J := tensorAssocLineIso Q[p] Pow[p,true,k] Tail[d,ps] hQ[p] hPow[p,true,k] hTail[d,ps]
      change actualRRDatumRestrictionDegree C E _ _
        (fun (w : InfinitePlace K) => actualRRDatumPullback C J.symm w.embedding
          ((wordDatum% actualRRPrimePowerTailPointGreenDatum) C hregular hdim w.embedding
            hSmooth (P w) (A w) (hConnected w) p true (k+1) d ps)) = _
      rw [actualRRDatumRestrictionDegree_iso C E _ _ _
        (sheafTensor_locallyRankOne _ _ hPow[p,true,k+1] hTail[d,ps])]
      change actualRRDatumRestrictionDegree C E (sheafTensor Pow[p,true,k+1] Tail[d,ps]) _
        (fun (w : InfinitePlace K) (t : ComplexRationalPoint C w.embedding) => (wordDatum% actualRRTensorPointGreenDatum) C w.embedding _ _ _ _ t
          (dPow[p,true,k+1] w t) (dTail[d,ps] w t)) = _
      rw [actualRRDatumRestrictionDegree_tensor, htail, hpow true (k+1)]
      simp only [↓reduceIte, Nat.cast_add, Nat.cast_one]
      ring
end ActualIntersection
end ArithCoh.Faltings.RiemannRochConstruction
