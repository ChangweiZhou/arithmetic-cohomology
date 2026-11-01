import RequestProject.RelativeCanonical.CartierGeometricPointFrame
import RequestProject.Archimedean.SectionCartierEquationInChart

/-! The original smooth curve section produces its Cartier point frame.
This retains the literal ideal, equation, prescribed affine chart and actual
point-pullback carrier. Source preparation only until checked. -/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
namespace ArithCoh.RelativeCanonical

/-- The regular equation and point frame are outputs of the genuine
relative-dimension-one geometry, rather than supplied local-frame data. -/
theorem sectionCartierGeometricPointFrame_exists
    {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of ℂ))
    [IsSeparated f] [SmoothOfRelativeDimension 1 f]
    (p : Spec (CommRingCat.of ℂ) ⟶ X) (hp : p ≫ f = 𝟙 _)
    (V : X.affineOpens) (hV : p default ∈ V.1) :
    ∃ (a : Γ(X, V.1)) (t : Γ(X, X.basicOpen a)),
      t ∈ nonZeroDivisors Γ(X, X.basicOpen a) ∧
      p.ker.ideal (X.affineBasicOpen a) = Ideal.span {t} ∧
      Set.range p ⊆ (X.basicOpen a : Set X) ∧
      Nonempty (GeometricComplexPointFibre p.ker.toModules p ≃ₗ[ℂ] ℂ) := by
  obtain ⟨a, ha, t, ht, hI⟩ :=
    ArithCoh.Archimedean.section_cartier_equation_in_affine_chart f p hp default V hV
  have hpa : Set.range p ⊆ (X.basicOpen a : Set X) := by
    rintro _ ⟨x, rfl⟩
    simpa only [Subsingleton.elim x default] using ha
  exact ⟨a, t, ht, hI, hpa,
    ⟨cartierGeometricPointCoordinates p.ker (X.affineBasicOpen a) t ht hI p hpa⟩⟩

end ArithCoh.RelativeCanonical
