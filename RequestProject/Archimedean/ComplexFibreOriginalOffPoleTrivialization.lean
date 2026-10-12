import RequestProject.Archimedean.AlgebraicFibres
import RequestProject.RelativeCanonical.SectionCartierPointInclusionOffPole

/-! The canonical off-pole trivialization for the original arithmetic curve.
Its underlying linear map is the original ideal inclusion on the actual
complex point-pullback fibre. No frame or nonvanishing is an input. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
namespace ArithCoh.Archimedean
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (p q : ComplexRationalPoint C σ) (hne : q ≠ p)

include hSmooth hne in
/-- The literal original inclusion is bijective at every original point
other than the pole. Smoothness and separatedness are derived by base change. -/
theorem complexFibreOriginalOffPoleInclusion_bijective :
    Function.Bijective (cartierGeometricPointInclusion p.val.ker q.val) := by
  letI : IsProper (complexFibreMap C σ) := complexFibreMap_isProper C σ
  letI : SmoothOfRelativeDimension 1 (complexFibreMap C σ) :=
    complexFibreMap_smoothOfRelativeDimensionOne C σ hSmooth
  exact sectionCartierGeometricPointInclusion_bijective_of_ne
    (complexFibreMap C σ) p.val q.val p.property q.property
    (fun h => hne (Subtype.ext h))

/-- The original off-pole fibre coordinate, with no choice of a local equation. -/
def complexFibreOriginalOffPoleTrivialization :
    GeometricComplexPointFibre p.val.ker.toModules q.val ≃ₗ[ℂ] ℂ :=
  LinearEquiv.ofBijective (cartierGeometricPointInclusion p.val.ker q.val)
    (complexFibreOriginalOffPoleInclusion_bijective C σ hSmooth p q hne)

/-- The coordinate is exactly the original ideal inclusion, not a new map. -/
theorem complexFibreOriginalOffPoleTrivialization_toLinearMap :
    (complexFibreOriginalOffPoleTrivialization C σ hSmooth p q hne).toLinearMap =
      cartierGeometricPointInclusion p.val.ker q.val := rfl

end ArithCoh.Archimedean
