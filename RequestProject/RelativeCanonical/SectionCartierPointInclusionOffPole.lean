import RequestProject.RelativeCanonical.CartierPointInclusionOffSupport
import RequestProject.RelativeCanonical.GeometricComplexSectionSupport
import RequestProject.RelativeCanonical.SectionCartierGeometricPointAt

/-! Away from its original pole, the genuine Cartier-ideal inclusion is an
isomorphism on the original complex point fibre. All local equations, frames
and coefficient nonvanishing are outputs of the original geometry. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
namespace ArithCoh.RelativeCanonical

/-- The off-pole trivialization has no chosen-frame, equation or nonvanishing
premise. Its underlying scalar map is the actual ideal inclusion. -/
theorem sectionCartierGeometricPointInclusion_bijective_of_ne
    {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of ℂ))
    [IsSeparated f] [SmoothOfRelativeDimension 1 f]
    (p q : Spec (CommRingCat.of ℂ) ⟶ X)
    (hp : p ≫ f = 𝟙 _) (hq : q ≫ f = 𝟙 _) (hne : q ≠ p) :
    Function.Bijective (cartierGeometricPointInclusion p.ker q) := by
  obtain ⟨V, hV, hqV, _⟩ := exists_isAffineOpen_mem_and_subset
    (U := (⊤ : X.Opens)) (x := q default) (by simp)
  obtain ⟨a, t, ht, hI, hrange, _⟩ :=
    sectionCartierGeometricPointFrame_exists_at f p hp q ⟨V, hV⟩ hqV
  have haway : q default ∉ p.ker.support :=
    (geometricComplexSection_mem_kernel_support_iff f p q hp hq).not.mpr hne
  exact cartierGeometricPointInclusion_bijective_off_support p.ker
    (X.affineBasicOpen a) t ht hI q hrange haway

end ArithCoh.RelativeCanonical
