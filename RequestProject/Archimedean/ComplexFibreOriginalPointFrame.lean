import RequestProject.Archimedean.AlgebraicFibres
import RequestProject.RelativeCanonical.SectionCartierGeometricPointAt

/-! Original complex-fibre Cartier ideal frames, at arbitrary original points.
The scheme, kernel ideal and point pullback are those of the original
arithmetic curve. The regular equation and fibre basis are produced.
Source preparation only until checked.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
namespace ArithCoh.Archimedean

/-- On any prescribed affine neighborhood of an original complex point,
the ideal of an original pole has a produced regular Cartier frame.
The statement includes the fibre at the pole without evaluating the ideal
generator as a scalar zero. -/
theorem complexFibreOriginalPointFrame_exists
    {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (p q : ComplexRationalPoint C σ)
    (V : (complexFibre C σ).affineOpens) (hV : q.val default ∈ V.1) :
    ∃ (a : Γ(complexFibre C σ, V.1))
      (t : Γ(complexFibre C σ, (complexFibre C σ).basicOpen a)),
      t ∈ nonZeroDivisors Γ(complexFibre C σ, (complexFibre C σ).basicOpen a) ∧
      p.val.ker.ideal ((complexFibre C σ).affineBasicOpen a) = Ideal.span {t} ∧
      Set.range q.val ⊆ ((complexFibre C σ).basicOpen a : Set (complexFibre C σ)) ∧
      Nonempty (GeometricComplexPointFibre p.val.ker.toModules q.val ≃ₗ[ℂ] ℂ) := by
  letI : IsProper (complexFibreMap C σ) := complexFibreMap_isProper C σ
  letI : SmoothOfRelativeDimension 1 (complexFibreMap C σ) :=
    complexFibreMap_smoothOfRelativeDimensionOne C σ hSmooth
  exact sectionCartierGeometricPointFrame_exists_at (complexFibreMap C σ)
    p.val p.property q.val V hV

end ArithCoh.Archimedean
