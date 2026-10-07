import RequestProject.Parshin.PrymDoubleConic.GlobalClosure
import RequestProject.Parshin.PrymProducerBridge

/-!
Individual RR inputs on the actual finite determinant producers give the
normalized packet error for the fixed-family calculation. The raw determinant
degree is divided by the positive arithmetic extension degree. No final packet
degree or desired upper bound is supplied as an input.
-/

set_option autoImplicit false
noncomputable section
open NumberField AlgebraicGeometry
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Parshin.PrymDoubleConic

variable {K : Type} [Field K] [NumberField K]
open PrymProducerBridge

theorem produced_normalized_packet_error
    (C : LCIProjectiveFlatRelativeCurve K)
    (eta : Fin 63 → C.X.Modules) (hEta : ∀ i, LocallyRankOne (eta i))
    (targetMetric : InfinitePlace K → ℝ)
    (rootMetric : Fin 63 → InfinitePlace K → ℝ)
    (vertical : Fin 63 → MetrizedFractionalLine K)
    (U errorTarget : MetrizedFractionalLine K)
    (errorRoots : Fin 63 → MetrizedFractionalLine K)
    (d W D L CW CD : ℝ) (hd : 0 < d)
    (hTarget : 12*(bicanonicalFractionalLine C targetMetric).degree =
      13*(d*W) + d*D + U.degree + errorTarget.degree)
    (hRoots : ∀ i, 12*(rootFractionalLine C (eta i) (hEta i) (rootMetric i)).degree =
      d*W + d*D + 6*(vertical i).degree + U.degree + (errorRoots i).degree)
    (hW : |W - 10*L| ≤ CW) (hD : |D - 26*L| ≤ CD) :
    |(prymCorrectedLine C eta hEta targetMetric rootMetric vertical U
      errorTarget errorRoots).degree/d + 3780*L| ≤ 441*CW + 315*CD := by
  apply normalized_corrected_degree_tail_error hd
    (prymCorrectedLine_RR_degree C eta hEta targetMetric rootMetric vertical U
      errorTarget errorRoots (d*W) (d*D) hTarget hRoots) hW hD

/-- The fractional corrected invariant uses both the tensor exponent756
and arithmetic field-degree normalization. -/
def normalizedCorrectedInvariant (packet : MetrizedFractionalLine K) (d : ℝ) : ℝ :=
  packet.degree / (756*d)

theorem produced_normalized_corrected_invariant_error
    (C : LCIProjectiveFlatRelativeCurve K)
    (eta : Fin 63 → C.X.Modules) (hEta : ∀ i, LocallyRankOne (eta i))
    (targetMetric : InfinitePlace K → ℝ)
    (rootMetric : Fin 63 → InfinitePlace K → ℝ)
    (vertical : Fin 63 → MetrizedFractionalLine K)
    (U errorTarget : MetrizedFractionalLine K)
    (errorRoots : Fin 63 → MetrizedFractionalLine K)
    (d W D L CW CD : ℝ) (hd : 0 < d)
    (hTarget : 12*(bicanonicalFractionalLine C targetMetric).degree =
      13*(d*W) + d*D + U.degree + errorTarget.degree)
    (hRoots : ∀ i, 12*(rootFractionalLine C (eta i) (hEta i) (rootMetric i)).degree =
      d*W + d*D + 6*(vertical i).degree + U.degree + (errorRoots i).degree)
    (hW : |W - 10*L| ≤ CW) (hD : |D - 26*L| ≤ CD) :
    |normalizedCorrectedInvariant (prymCorrectedLine C eta hEta targetMetric rootMetric
      vertical U errorTarget errorRoots) d + 5*L| ≤ (7*CW + 5*CD)/12 := by
  have hDegree := prymCorrectedLine_RR_degree C eta hEta targetMetric rootMetric
    vertical U errorTarget errorRoots (d*W) (d*D) hTarget hRoots
  have hIdentity : normalizedCorrectedInvariant
      (prymCorrectedLine C eta hEta targetMetric rootMetric
        vertical U errorTarget errorRoots) d = (7*W - 5*D)/12 := by
    unfold normalizedCorrectedInvariant
    rw [hDegree]
    field_simp [ne_of_gt hd]
    ring
  rw [hIdentity]
  exact corrected_packet_tail_error hW hD

/-- The actual S6 adjunction-line determinant, with its retained integral
lattice and supplied metric. Its identification with the Hodge H⁰ determinant
requires the geometric H¹ trace trivialization and determinant comparison. -/
def producedHodgeLine (C : LCIProjectiveFlatRelativeCurve K)
    (metric : InfinitePlace K → ℝ) : MetrizedFractionalLine K :=
  arithmeticLambdaFractionalLine C (omegaAdj C) (omegaAdj_locallyRankOne C) metric

/-- The standard comparison of a common actual determinant section supplies
its finite orders and infinity norm. The height estimate then follows from
fixed vertical coefficients and compactness, not a supplied height bound. -/
theorem produced_hodge_height_error
    {E V : Type*} [DecidableEq E] [AddCommGroup V] [PartialOrder V]
    [IsOrderedAddMonoid V] {M : FixedComparisonModel E V}
    {F : Type*} (n : ℕ) (hn : 12 ≤ n) (S : M.Specialization n F)
    (C : LCIProjectiveFlatRelativeCurve K) (metric : InfinitePlace K → ℝ)
    (sectionCoordinate : K) (hSection : sectionCoordinate ≠ 0)
    (norm : InfinityTail → ℝ) (CN : ℝ)
    (hNorm : ∀ r, |Real.log (norm r)| ≤ CN)
    (hFinite : (producedHodgeLine C metric).finiteSectionDegree sectionCoordinate /
      (S.degree : ℝ) = S.mass .hodge)
    (hInfinite : (producedHodgeLine C metric).infiniteSectionLogNorm sectionCoordinate /
      (S.degree : ℝ) = Real.log (norm (infinityParameter n hn))) :
    |(producedHodgeLine C metric).degree / (S.degree : ℝ) -
      3*Real.log (n : ℝ)| ≤ M.errorConstant .hodge + CN := by
  have hDegree : (producedHodgeLine C metric).degree / (S.degree : ℝ) =
      realizedHodgeHeight S norm hn := by
    rw [MetrizedFractionalLine.degree_eq_section _ hSection, sub_div, hFinite, hInfinite]
    rfl
  rw [hDegree]
  exact realizedHodgeHeight_error S hn norm CN hNorm

end ArithCoh.Parshin.PrymDoubleConic
