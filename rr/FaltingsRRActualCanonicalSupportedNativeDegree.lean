import FaltingsRRActualCanonicalSupportedNativeComparison
import FaltingsRRActualResidueNativeArithmeticDegree

/-! Direct actual-canonical-metric consumer of the already checked native
Gram1798 and finite/arithmetic degree7d6. No new determinant algebra,Green
construction or endpoint comparison data is introduced. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.DRR.Divisor ArithCoh.Archimedean
open scoped TensorProduct BigOperators
namespace ArithCoh.Faltings.RiemannRochConstruction.CanonicalSupportedPointCore
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f) [IsIntegral E.D]
  (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
local instance canonicalDegreeTopology : TopologicalSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) :=
  complexRationalPointTopology C.toProjectiveFlatRelativeCurve σ
variable
  (P : ComplexFibreFiniteFramePartition C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ))
  (k : actualResidueFrameIndex C)
  (V : (ArithCoh.Projective.space (𝓞 K) C.dimension).affineOpens)
  (hV : C.embedding ⁻¹ᵁ V.1 ≤ actualResidueFrameOpen C E k)
  (hj : V.1 ≤ C.regularImmersion.U k.1)
  (ha : V.1 ≤ ArithCoh.Projective.standardOpen (𝓞 K) C.dimension k.2.1)
  [Nonempty ((E.ι ≫ C.embedding) ⁻¹ᵁ V.1)]

/-- Gram built from ACTUAL canonical tensor cores,with their produced
geometric charts and original Green factors,before taking any determinant. -/
def actualCanonicalSupportedNativeGram {n : ℕ}
    (e : Fin n ≃ actualHorizontalResidueSupportIndex C E σ)
    (v : Fin n → K ⊗[𝓞 K] actualHorizontalResidueH0 C E) : Matrix (Fin n) (Fin n) ℂ :=
  fun j l => ∑ a : Fin n,
    (actualCanonicalSupportedPointCore C E σ hSmooth k V hV hj ha (e a) P A hConnected).inner
      (actualHorizontalResidueH0PointGenericVector C E σ k V hV hj ha (e a) (v j))
      (actualHorizontalResidueH0PointGenericVector C E σ k V hV hj ha (e a) (v l))

/-- WHOLE matrix equality consumes the actual canonical tensor metric
identity at EVERY actual support point,with the SAME native references. -/
theorem actualCanonicalSupportedNativeGram_native {n : ℕ}
    (e : Fin n ≃ actualHorizontalResidueSupportIndex C E σ)
    (v : Fin n → K ⊗[𝓞 K] actualHorizontalResidueH0 C E) :
    actualCanonicalSupportedNativeGram C E σ hSmooth P A hConnected k V hV hj ha e v =
      actualHorizontalResidueNativePointGram C E σ hSmooth P A hConnected k V hV hj ha e v := by
  ext j l
  apply Finset.sum_congr rfl
  intro a _
  rw [actualCanonicalSupportedPointCore_native]

/-- The canonical metric Gram is the SAME phase-retaining MᴴM from native1798. -/
theorem actualCanonicalSupportedNativeGram_eq {n : ℕ}
    (e : Fin n ≃ actualHorizontalResidueSupportIndex C E σ)
    (v : Fin n → K ⊗[𝓞 K] actualHorizontalResidueH0 C E) :
    actualCanonicalSupportedNativeGram C E σ hSmooth P A hConnected k V hV hj ha e v =
      (actualHorizontalResidueNativeWeightedPointMatrix C E σ hSmooth P A hConnected k V hV hj ha e v).conjTranspose *
        actualHorizontalResidueNativeWeightedPointMatrix C E σ hSmooth P A hConnected k V hV hj ha e v := by
  rw [actualCanonicalSupportedNativeGram_native]
  exact actualHorizontalResidueNativePointGram_eq C E σ hSmooth P A hConnected k V hV hj ha e v

end ArithCoh.Faltings.RiemannRochConstruction.CanonicalSupportedPointCore
