import FaltingsRRActualCanonicalSupportedNativeDegree

/-! Consume actual7d6 with the constructed SAME-global-e/original-Green
tensor metrics at EVERY infinite place. Original native DB/DW bases and
product-formula scalar are unchanged. This is the finite-supported degree
input to horizontal Haar chi,not yet that cohomological increment. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.DRR.Divisor ArithCoh.Archimedean
namespace ArithCoh.Faltings.RiemannRochConstruction.CanonicalSupportedPointCore
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f) [IsIntegral E.D]
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
local instance canonicalArithmeticTopology (w : InfinitePlace K) :
    TopologicalSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve w.embedding) :=
  complexRationalPointTopology C.toProjectiveFlatRelativeCurve w.embedding
variable
  (P : ∀ w : InfinitePlace K,ComplexFibreFiniteFramePartition C.toProjectiveFlatRelativeCurve w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ∀ w : InfinitePlace K,ComplexFibreSmoothAreaDensity C.toProjectiveFlatRelativeCurve w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : ∀ w : InfinitePlace K,PreconnectedSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve w.embedding))
  (k : actualResidueFrameIndex C)
  (V : (ArithCoh.Projective.space (𝓞 K) C.dimension).affineOpens)
  (hV : C.embedding ⁻¹ᵁ V.1 ≤ actualResidueFrameOpen C E k)
  (hj : V.1 ≤ C.regularImmersion.U k.1)
  (ha : V.1 ≤ ArithCoh.Projective.standardOpen (𝓞 K) C.dimension k.2.1)
  [Nonempty ((E.ι ≫ C.embedding) ⁻¹ᵁ V.1)]

/-- Actual original finite DB/DW norms + actual canonical tensor metric
Gram determinants at ALL places equal precisely original other-support
Green interaction. No local metric/insertion/RR formula is a premise. -/
def actualCanonicalSupportedArithmeticDeterminantDegree := by
  have h := actualHorizontalNativeResidueArithmeticDeterminantDegree C E hSmooth P A hConnected k V hV hj ha
  simp_rw [← actualCanonicalSupportedNativeGram_native] at h
  exact h
end ArithCoh.Faltings.RiemannRochConstruction.CanonicalSupportedPointCore
