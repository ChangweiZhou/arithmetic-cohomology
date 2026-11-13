import FaltingsRRHorizontalSectionMetricDeterminant
import FaltingsRRHorizontalSectionDeterminant
import RequestProject.Faltings.Calculus.ArakelovFractionalLineDegree

/-! SOURCE ONLY / UNCOMPILED. The SAME canonical arithmetic determinant
cancels between the finite lattice index and the actual point-frame metric.
The original restriction line is retained, including its unit denominator. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh ArithCoh.Archimedean
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.SerreLambda
open ArithCoh.Faltings.Calculus
open scoped Classical BigOperators TensorProduct nonZeroDivisors
local macro "sectionLogLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
local notation "Prime" => (sectionLogLines% actualRRPrime) C
local notation "One" => SheafOfModules.unit C.X.ringCatSheaf

section OnePlace
variable (p q : ((sectionLogLines% actualRRPrime) C)) (hp : (C.f p.1).asIdeal = ⊥) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local notation "E" => (sectionLogLines% actualRRHorizontalCartier) C hregular hdim p hp
local notation "Dq" => finitePrime Prime (InfinitePlace K) q
local instance : IsIntegral (E).D := (sectionLogLines% actualRRPrimeClosure_isIntegral) C p
attribute [local instance] coordinateAlgebra
local instance : Field (primeHorizontalGenericField C E) := primeHorizontalGenericField_field C E
local instance : FiniteDimensional K (primeHorizontalGenericField C E) := primeHorizontalGenericField_finite C E
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C E) := primeHorizontalGenericField_separable C E
local notation "J" => (letI : Algebra K ℂ := σ.toAlgebra
  primeHorizontalPointIndex K (primeHorizontalGenericField C E))
local instance : Fintype J := Fintype.ofFinite _
local instance : TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
variable (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))
local notation "a[" j "]" => actualRRFiniteSheafListPointNorm C hregular hdim σ hSmooth P A hConnected
  Dq.1 Dq.1.support.toList (primeHorizontalOriginalPoint C E σ j)
  (actualRRHorizontalPrimeSectionFibreVector C hregular hdim p q hp σ j)

/-- The literal finite sum of the computed section norms, in original support
order. This introduces no new metric or section normalization. -/
def actualRRHorizontalPrimeSectionFibreLogSum :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ℝ :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  ∑ j : J, Real.log a[j]

/-- The original numerator/unit log ratio, with its original arithmetic
section determinant still visible before the finite cancellation. -/
theorem actualRRHorizontalPrimeSection_logScale (hpq : p ≠ q) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    actualRRRestrictionNormLogScale C E σ hregular hdim hSmooth P A hConnected Dq 0 =
      actualRRHorizontalPrimeSectionFibreLogSum C hregular hdim p q hp σ hSmooth P A hConnected -
        Real.log ‖σ (actualRRHorizontalPrimeSectionDeterminant C hregular hdim p q hp hpq)‖ := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let QN := actualRRRestrictionCanonicalFrameNorm C E σ hregular hdim hSmooth P A hConnected Dq 0
  let QU := actualRRRestrictionUnitFrameNorm C E σ
  let d := actualRRHorizontalPrimeSectionDeterminant C hregular hdim p q hp hpq
  have h := actualRRHorizontalPrimeSection_metric_frame C hregular hdim p q hp hpq σ
    hSmooth P A hConnected
  change ‖σ d‖ * QN = QU * ∏ j : J, a[j] at h
  have hd : ‖σ d‖ ≠ 0 := norm_ne_zero_iff.mpr
    ((map_ne_zero σ).mpr (actualRRHorizontalPrimeSectionDeterminant_ne_zero C hregular hdim p q hp hpq))
  have hN : QN ≠ 0 := ne_of_gt (actualRRRestrictionCanonicalFrameNorm_pos
    C hregular hdim E σ hSmooth P A hConnected Dq)
  have hU : QU ≠ 0 := ne_of_gt (actualRRRestrictionUnitFrameNorm_pos C E σ)
  have hpall : (∏ j : J, a[j]) ≠ 0 := by
    have hh : QU * ∏ j : J, a[j] ≠ 0 := by
      rw [← h]
      exact mul_ne_zero hd hN
    exact (mul_ne_zero_iff.mp hh).2
  have ha (j : J) : a[j] ≠ 0 :=
    (Finset.prod_ne_zero_iff.mp hpall) j (Finset.mem_univ j)
  have hl := congrArg Real.log h
  rw [Real.log_mul hd hN, Real.log_mul hU hpall,
    Real.log_prod (fun j _ => ha j)] at hl
  change Real.log QN - Real.log QU = (∑ j : J, Real.log a[j]) - Real.log ‖σ d‖
  linarith only [hl]
end OnePlace

section AllPlaces
variable (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local instance (w : InfinitePlace K) : TopologicalSpace (ComplexRationalPoint C w.embedding) :=
  complexRationalPointTopology C w.embedding
variable
  (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition C w.embedding hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity C w.embedding hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : ∀ w : InfinitePlace K, PreconnectedSpace (ComplexRationalPoint C w.embedding))
  (p q : ((sectionLogLines% actualRRPrime) C)) (hp : (C.f p.1).asIdeal = ⊥) (hpq : p ≠ q)
local notation "E" => (sectionLogLines% actualRRHorizontalCartier) C hregular hdim p hp
local notation "Dq" => finitePrime Prime (InfinitePlace K) q
local notation "Nq" => (sectionLogLines% actualRRDivisorSheaf) C hregular hdim Dq
local notation "hNq" => (sectionLogLines% actualRRDivisorSheaf_locallyRankOne) C hregular hdim Dq
local instance : IsIntegral (E).D := (sectionLogLines% actualRRPrimeClosure_isIntegral) C p

/-- The actual finite/archimedean determinant cancellation on the original
restriction line. Only the actual section fibre Green evaluation remains
for the already-defined I04 off-diagonal kernel. -/
theorem actualRRHorizontalPrimeSection_restriction_degree :
    (actualRRMetrizedHorizontalRestriction C hregular hdim hSmooth P A hConnected Dq p hp).arakelovDegree =
      actualRRDistinctPrimeFiniteIntersection C hdim p q hpq -
        ∑ w : InfinitePlace K, (w.mult : ℝ) *
          actualRRHorizontalPrimeSectionFibreLogSum C hregular hdim p q hp w.embedding
            hSmooth (P w) (A w) (hConnected w) := by
  have hdeg : (actualRRMetrizedHorizontalRestriction C hregular hdim hSmooth P A hConnected
      Dq p hp).arakelovDegree =
      -Real.log (ActualBoundaryFlag.latticeNorm
        (originalSupportedNormLineCanonicalLattice C E Nq hNq)) -
      ∑ w : InfinitePlace K, (w.mult : ℝ) *
        actualRRRestrictionNormLogScale C E w.embedding hregular hdim hSmooth
          (P w) (A w) (hConnected w) Dq 0 := rfl
  have hf := actualRRHorizontalPrimeSection_finite_degree C hregular hdim p q hp hpq
  have hw : ∀ w : InfinitePlace K,
      actualRRRestrictionNormLogScale C E w.embedding hregular hdim hSmooth
          (P w) (A w) (hConnected w) Dq 0 =
        actualRRHorizontalPrimeSectionFibreLogSum C hregular hdim p q hp w.embedding
            hSmooth (P w) (A w) (hConnected w) -
          Real.log (w (actualRRHorizontalPrimeSectionDeterminant C hregular hdim p q hp hpq)) := by
    intro w
    rw [← InfinitePlace.norm_embedding_eq]
    exact actualRRHorizontalPrimeSection_logScale C hregular hdim p q hp w.embedding
      hSmooth (P w) (A w) (hConnected w) hpq
  have hs : (∑ w : InfinitePlace K, (w.mult : ℝ) *
        actualRRRestrictionNormLogScale C E w.embedding hregular hdim hSmooth
          (P w) (A w) (hConnected w) Dq 0) =
      (∑ w : InfinitePlace K, (w.mult : ℝ) *
          actualRRHorizontalPrimeSectionFibreLogSum C hregular hdim p q hp w.embedding
            hSmooth (P w) (A w) (hConnected w)) -
        ∑ w : InfinitePlace K, (w.mult : ℝ) *
          Real.log (w (actualRRHorizontalPrimeSectionDeterminant C hregular hdim p q hp hpq)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun w _ => by rw [hw w, mul_sub]
  rw [hdeg]
  linarith only [hf, hs]
end AllPlaces
end ArithCoh.Faltings.RiemannRochConstruction
