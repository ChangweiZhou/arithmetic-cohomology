import FaltingsRRHorizontalSectionGreen
import FaltingsRRHorizontalSectionLogCancellation

/-! SOURCE ONLY / UNCOMPILED. The literal horizontal restriction of the
original positive-prime word has its already-defined I04 degree. The
finite canonical section cokernel and the original point Green norms
are composed here, with the same arithmetic determinant cancelled once.
The diagonal is the existing actual self-restriction definition. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh ArithCoh.Archimedean
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.SerreLambda
open ArithCoh.Faltings.Calculus
open scoped Classical BigOperators TensorProduct nonZeroDivisors
local macro "primeRestrictionLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local notation "Prime" => (primeRestrictionLines% actualRRPrime) C
local notation "One" => SheafOfModules.unit C.X.ringCatSheaf
local instance (w : InfinitePlace K) : TopologicalSpace (ComplexRationalPoint C w.embedding) :=
  complexRationalPointTopology C w.embedding
variable
  (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition C w.embedding hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity C w.embedding hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : ∀ w : InfinitePlace K, PreconnectedSpace (ComplexRationalPoint C w.embedding))

/-- The SAME original singleton restriction line computes the original
prime intersection kernel, including its actual self-restriction branch.
No norm, determinant, cokernel, degree, or Green equality is a premise. -/
theorem actualRRHorizontalPrimeRestriction_degree_eq_intersection
    (p : Prime) (hp : (C.f p.1).asIdeal = ⊥) (q : Prime) :
    (actualRRMetrizedHorizontalRestriction C hregular hdim hSmooth P A hConnected
      (finitePrime Prime (InfinitePlace K) q) p hp).arakelovDegree =
      actualRRPrimeIntersectionKernel C hregular hdim hSmooth P A hConnected p q := by
  by_cases hpq : p = q
  · subst q
    simp only [actualRRPrimeIntersectionKernel, actualRRHorizontalSelfRestrictionDegree,
      dite_true]
    rw [dif_pos hp]
  · rw [actualRRHorizontalPrimeSection_restriction_degree
      C hregular hdim hSmooth P A hConnected p q hp hpq]
    have hplace (w : InfinitePlace K) :
        actualRRHorizontalPrimeSectionFibreLogSum C hregular hdim p q hp w.embedding
          hSmooth (P w) (A w) (hConnected w) =
          -actualRRPrimeGreenIntersection C hregular hdim hSmooth P A hConnected p q w := by
      exact actualRRHorizontalPrimeSection_log_norm_sum
        C hregular hdim hSmooth P A hConnected p q hp hpq w
    simp_rw [hplace, mul_neg]
    rw [Finset.sum_neg_distrib]
    simp only [actualRRPrimeIntersectionKernel, dif_neg hpq, sub_neg_eq_add]

end ArithCoh.Faltings.RiemannRochConstruction
