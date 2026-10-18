import RequestProject.RelativeCanonical.SectionCartierPointDualComparison
import RequestProject.RelativeCanonical.CartierCanonicalDualPoint

/-! The intrinsic point-dual comparison carries the original canonical
section of O(p) to the original ideal inclusion, at every actual point. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
namespace ArithCoh.RelativeCanonical
variable {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of ℂ))
  [IsSeparated f] [SmoothOfRelativeDimension 1 f]
  (p : Spec (CommRingCat.of ℂ) ⟶ X) (hp : p ≫ f = 𝟙 _)
  (q : Spec (CommRingCat.of ℂ) ⟶ X)

/-- No local equation, pairing identity, or section value is assumed. -/
theorem sectionCartierPointDualComparison_canonical :
    sectionCartierPointDualComparison f p hp q (cartierCanonicalDualPoint p.ker q) =
      cartierGeometricPointInclusion p.ker q := by
  obtain ⟨V, hV, hqV, _⟩ := exists_isAffineOpen_mem_and_subset
    (U := (⊤ : X.Opens)) (x := q default) (by simp)
  obtain ⟨a, t, ht, hI, hq, _⟩ :=
    sectionCartierGeometricPointFrame_exists_at f p hp q ⟨V, hV⟩ hqV
  rw [sectionCartierPointDualComparison_eq_chart f p hp q (X.affineBasicOpen a) t ht hI hq]
  exact cartierCanonicalDualPoint_comparison p.ker q (X.affineBasicOpen a) t ht hI hq

end ArithCoh.RelativeCanonical
