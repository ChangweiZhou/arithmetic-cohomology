import FaltingsZetaH0NegativeDegree
import FaltingsZetaDivisorSectionsReverse
import FaltingsZetaGenericCurveFactsReduction

/-! # Row Z15 on FRR's surface: closing statements

* `faltingsZetaZ15_genericCurveFacts`: `FaltingsZetaGenericCurveFacts` from `frrZetaFacts_of`, with the two
  remaining inputs, A06's all-`D` duality `hdual` for one `κ` and the product inequality `hmul`, as named
  hypotheses (`h0_unit` from `σ`, `hSmooth`, `hGI`; `h⁰(D) = 0` for `deg D < 0` proved).
* `faltingsZetaZ15_h0_eq_zero_of_degree_neg`: (ii) `deg D < 0 ⇒ h⁰(D) = 0`, unconditional.
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry NumberField
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.Faltings.Calculus ArithCoh.Faltings.RiemannRochConstruction

namespace ArithCoh.Faltings.Zeta
variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)

/-- `FaltingsZetaGenericCurveFacts` with exactly two remaining inputs `hdual`, `hmul`. -/
theorem faltingsZetaZ15_genericCurveFacts (σ : K →+* ℂ)
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (hGI : GeometricallyIrreducible (genericFibreMap C)) (κ : RR.Prime C →₀ ℤ)
    (hdual : ∀ d, faltingsZetaH1 C hregular hdim d = faltingsZetaH0 C hregular hdim (κ - d))
    (hmul : ∀ d, 0 < faltingsZetaH0 C hregular hdim d → 0 < faltingsZetaH0 C hregular hdim (κ - d) →
      faltingsZetaH0 C hregular hdim d + faltingsZetaH0 C hregular hdim (κ - d) ≤
        faltingsZetaH0 C hregular hdim κ + 1) :
    FaltingsZetaGenericCurveFacts C hregular hdim :=
  frrZetaFacts_of C hregular hdim σ hSmooth hGI κ hdual hmul

/-- (ii): `deg D < 0 ⇒ h⁰(D) = 0`, FRR's `faltingsZetaH0`. -/
theorem faltingsZetaZ15_h0_eq_zero_of_degree_neg (d : RR.Prime C →₀ ℤ)
    (hd : faltingsZetaDegree C hregular hdim d < 0) : faltingsZetaH0 C hregular hdim d = 0 :=
  faltingsZetaH0_eq_zero_of_degree_neg C hregular hdim d hd

end ArithCoh.Faltings.Zeta

#print axioms ArithCoh.Faltings.Zeta.faltingsZetaZ15_genericCurveFacts
#print axioms ArithCoh.Faltings.Zeta.faltingsZetaZ15_h0_eq_zero_of_degree_neg
#print axioms ArithCoh.Faltings.Zeta.frrZetaFacts_of
#print axioms ArithCoh.Faltings.Zeta.faltingsZetaH0_eq_zero_of_degree_neg
#print axioms ArithCoh.Faltings.Zeta.frrZ_divisorSheaf_H0Equiv
#print axioms ArithCoh.Faltings.Zeta.frrZ_divisorSheaf_mul
#print axioms ArithCoh.Faltings.Zeta.frrZ_mem_L_iff
