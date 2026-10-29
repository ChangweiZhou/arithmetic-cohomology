import FaltingsRRActualResidueSupportFramePoint

/-! Actual distinct original support points. Immediate metric consumer:
strict positivity of the product of OTHER original Green values in the
native omegaAdj(E)|E point norm,not an assumed ordered point list. -/
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.DRR.Divisor ArithCoh.Archimedean
open scoped TensorProduct
namespace ArithCoh.Faltings.RiemannRochConstruction
attribute [local instance] coordinateAlgebra
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f) [IsIntegral E.D]

/-- Distinct produced field components give genuinely distinct original
scheme points. Closed immersion cancellation and Spec faithfulness produce
this geometric fact from the actual original coordinate embeddings. -/
theorem actualHorizontalResidueSupportPoint_injective (σ : K →+* ℂ) :
    Function.Injective (actualHorizontalResidueSupportPoint C E σ) := by
  letI : Algebra K ℂ := σ.toAlgebra
  intro i j hij
  have hv : (actualHorizontalResidueSupportPoint C E σ i).val =
      (actualHorizontalResidueSupportPoint C E σ j).val := congrArg Subtype.val hij
  have hp : actualHorizontalResidueDivisorPoint C E σ i =
      actualHorizontalResidueDivisorPoint C E σ j := by
    apply (cancel_mono E.ι).mp
    rw [← actualHorizontalResidueDivisorPoint_arithmetic,← actualHorizontalResidueDivisorPoint_arithmetic,hv]
  have hs : Spec.map (CommRingCat.ofHom (actualHorizontalResidueSupportCoordinateMap C E σ i)) =
      Spec.map (CommRingCat.ofHom (actualHorizontalResidueSupportCoordinateMap C E σ j)) := by
    apply (cancel_mono E.D.isoSpec.inv).mp
    exact hp
  have he : actualHorizontalResidueSupportCoordinateMap C E σ i =
      actualHorizontalResidueSupportCoordinateMap C E σ j := by
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective hs)
  apply (actualHorizontalResidueSupportEmbedding_bijective C E σ).1
  ext b
  exact RingHom.congr_fun he b
end ArithCoh.Faltings.RiemannRochConstruction
