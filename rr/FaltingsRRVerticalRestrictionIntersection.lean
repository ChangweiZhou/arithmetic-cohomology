import FaltingsRRVerticalPrimeSectionCycle
import FaltingsRRVerticalNativeCycleCard
import FaltingsRROriginalMeetingLogCardReadback
import FaltingsRRActualIntersection

/-! SOURCE ONLY / UNCOMPILED. Exact native restriction degree → actual I04
application. Off the diagonal the original nonzero canonical section gives
the original finite cycle; its coordinate dimension, full-ring cardinality,
original surface-stalk lengths and I04 support are the existing producers.
The diagonal is the independently defined native self restriction. Vertical
Green terms vanish by the actual I04 definition. No numeric degree, index,
isometry, self-intersection, or local-length identity is a premise. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean
open ArithCoh.Faltings ArithCoh.Faltings.Calculus
open scoped Classical BigOperators
local macro "verticalIntersectionLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "verticalIntersectionDegree%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualVerticalGeometricDegree
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "verticalIntersectionCycle%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualNativeCycleAffine
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "verticalIntersectionMeeting%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualDistinctPrimeMeeting
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "verticalIntersectionRestriction%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualNativeDivisorDegree
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)

/-- Off-diagonal application to the actual I04 finite local-length sum.
All intermediate objects and scalar maps are the original ones. -/
theorem actualRRVerticalPrimeRestrictionDegree_finiteIntersection
    (p : ((verticalIntersectionLines% actualRRPrime) C)) (hp : (C.f p.1).asIdeal ≠ ⊥) (q : ((verticalIntersectionLines% actualRRPrime) C)) (hpq : p ≠ q) :
    (actualRRNativePrimeRestrictionDegree C p hp hregular hdim q : ℝ) *
      Real.log (Ideal.absNorm
        ((verticalIntersectionDegree% actualRRVerticalPlace) C p hp).asIdeal : ℝ) =
      actualRRDistinctPrimeFiniteIntersection C hdim p q hpq := by
  let v := (verticalIntersectionDegree% actualRRVerticalPlace) C p hp
  let hx := (verticalIntersectionDegree% actualRRVerticalPlace_image) C p hp
  let Z := (verticalIntersectionCycle% actualRRNativeVerticalPrimeCycle) C p hp q
  let a := (verticalIntersectionCycle% actualRRNativeVerticalPrimeCycleInclusion) C p hp q
  let W := (verticalIntersectionMeeting% actualRRPrimeMeeting) C p q
  letI : IsClosedImmersion a :=
    (verticalIntersectionCycle% actualRRNativeVerticalPrimeCycle_isClosedImmersion) C p hp q
  letI : IsAffine Z :=
    (verticalIntersectionCycle% actualRRNativeVerticalPrimeCycle_isAffine) C hdim p hp q hpq
  letI : IsAffine W := actualRRVerticalMeeting_isAffine C hdim p hp q hpq
  letI : Finite Γ(W, ⊤) := actualRRVerticalMeeting_sectionsFinite C hdim p hp q hpq
  have hdegree := actualRRNativePrimeRestrictionDegree_cycle C hregular hdim p hp q hpq
  have hdegreeR : (actualRRNativePrimeRestrictionDegree C p hp hregular hdim q : ℝ) =
      (originalVerticalComponent_affineCycle_degree C p v hx Z a : ℝ) := by
    exact_mod_cast hdegree
  rw [hdegreeR]
  exact (actualRRNativeVerticalCycle_degree_log_card C hdim p hp q hpq).trans
    (actualRRPrimeMeeting_log_card_eq_finiteIntersection C p q hdim hpq)

variable (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local instance (w : InfinitePlace K) : TopologicalSpace (ComplexRationalPoint C w.embedding) :=
  complexRationalPointTopology C w.embedding
variable
  (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : ∀ w : InfinitePlace K, PreconnectedSpace (ComplexRationalPoint C w.embedding))

/-- Complete prime receiver, including the actual native self restriction.
There is no free diagonal, and the Green term is literally zero for vertical p. -/
theorem actualRRVerticalPrimeRestrictionDegree_intersection
    (p : ((verticalIntersectionLines% actualRRPrime) C)) (hp : (C.f p.1).asIdeal ≠ ⊥) (q : ((verticalIntersectionLines% actualRRPrime) C)) :
    (actualRRNativePrimeRestrictionDegree C p hp hregular hdim q : ℝ) *
      Real.log (Ideal.absNorm
        ((verticalIntersectionDegree% actualRRVerticalPlace) C p hp).asIdeal : ℝ) =
      actualRRPrimeIntersectionKernel C hregular hdim hSmooth P A hConnected p q := by
  by_cases hpq : p = q
  · subst q
    simp only [actualRRPrimeIntersectionKernel, dif_pos rfl, dif_neg hp]
    exact (actualRRVerticalSelfRestrictionDegree_prime C p hp hregular hdim).symm
  · simp only [actualRRPrimeIntersectionKernel, dif_neg hpq,
      actualRRPrimeGreenIntersection, dif_neg hp, mul_zero,
      Finset.sum_const_zero, add_zero]
    exact actualRRVerticalPrimeRestrictionDegree_finiteIntersection C hregular hdim p hp q hpq

variable (p : ((verticalIntersectionLines% actualRRPrime) C)) (hp : (C.f p.1).asIdeal ≠ ⊥)

private theorem verticalPrimeDegree_weighted_list
    (d : ((verticalIntersectionLines% actualRRPrime) C) →₀ ℤ) (ps : List ((verticalIntersectionLines% actualRRPrime) C)) :
    (((ps.map (fun q => d q * actualRRNativePrimeRestrictionDegree
        C p hp hregular hdim q)).sum : ℤ) : ℝ) * (Real.log (Ideal.absNorm ((verticalIntersectionDegree% actualRRVerticalPlace) C p hp).asIdeal : ℝ)) =
      (ps.map (fun q => (d q : ℝ) * (actualRRPrimeIntersectionKernel C hregular hdim hSmooth P A hConnected p) q)).sum := by
  induction ps with
  | nil => simp only [List.map_nil, List.sum_nil, Int.cast_zero, zero_mul]
  | cons q qs ih =>
      simp only [List.map_cons, List.sum_cons, Int.cast_add, Int.cast_mul, add_mul]
      rw [ih, mul_assoc,
        actualRRVerticalPrimeRestrictionDegree_intersection
          C hregular hdim hSmooth P A hConnected p hp q]

/-- The literal repeated signed prime/list word, without support reordering.
This is the actual independent restriction degree used by the fixed norm fold. -/
theorem actualRRVerticalFiniteWordRestrictionDegree_intersection
    (d : ((verticalIntersectionLines% actualRRPrime) C) →₀ ℤ) (ps : List ((verticalIntersectionLines% actualRRPrime) C)) :
    (actualRRNativeRestrictionDegree C p hp
      ((verticalIntersectionLines% actualRRFiniteSheafList) C hregular hdim d ps)
      ((verticalIntersectionLines% actualRRFiniteSheafList_locallyRankOne)
        C hregular hdim d ps) : ℝ) * (Real.log (Ideal.absNorm ((verticalIntersectionDegree% actualRRVerticalPlace) C p hp).asIdeal : ℝ)) =
      (ps.map (fun q => (d q : ℝ) * (actualRRPrimeIntersectionKernel C hregular hdim hSmooth P A hConnected p) q)).sum := by
  rw [actualRRNativeFiniteWordRestrictionDegree]
  exact verticalPrimeDegree_weighted_list C hregular hdim hSmooth P A hConnected p hp d ps

/-- Exact canonical divisor-support presentation, also for the genuine omega
word. Its finite coefficients are the actual original support.toList word. -/
theorem actualRRVerticalDivisorRestrictionDegree_intersection
    (D : (verticalIntersectionLines% actualRRDivisor) C) :
    ((verticalIntersectionRestriction% actualRRNativeDivisorRestrictionDegree)
      C hregular hdim D p hp : ℝ) * (Real.log (Ideal.absNorm ((verticalIntersectionDegree% actualRRVerticalPlace) C p hp).asIdeal : ℝ)) =
      (D.1.support.toList.map (fun q => (D.1 q : ℝ) * (actualRRPrimeIntersectionKernel C hregular hdim hSmooth P A hConnected p) q)).sum := by
  rw [actualRRNativeDivisorRestrictionDegree_word]
  exact verticalPrimeDegree_weighted_list C hregular hdim hSmooth P A hConnected
    p hp D.1 D.1.support.toList

end ArithCoh.Faltings.RiemannRochConstruction
