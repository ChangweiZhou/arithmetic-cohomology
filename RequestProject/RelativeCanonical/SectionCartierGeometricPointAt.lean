import RequestProject.RelativeCanonical.CartierGeometricPointFrame
import RequestProject.Reuse.AnthropicSectionCartier

/-! Original Cartier ideal fibres at arbitrary original complex points.
This includes the pole and its complement; the equation and frame are
produced on a principal refinement of the prescribed affine neighborhood.
Source preparation only until checked.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
namespace ArithCoh.RelativeCanonical

/-- No local equation or point-fibre basis is supplied. The regular Cartier
geometry of the original section produces both on the prescribed chart. -/
theorem sectionCartierGeometricPointFrame_exists_at
    {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of ℂ))
    [IsSeparated f] [SmoothOfRelativeDimension 1 f]
    (p : Spec (CommRingCat.of ℂ) ⟶ X) (hp : p ≫ f = 𝟙 _)
    (q : Spec (CommRingCat.of ℂ) ⟶ X)
    (V : X.affineOpens) (hV : q default ∈ V.1) :
    ∃ (a : Γ(X, V.1)) (t : Γ(X, X.basicOpen a)),
      t ∈ nonZeroDivisors Γ(X, X.basicOpen a) ∧
      p.ker.ideal (X.affineBasicOpen a) = Ideal.span {t} ∧
      Set.range q ⊆ (X.basicOpen a : Set X) ∧
      Nonempty (GeometricComplexPointFibre p.ker.toModules q ≃ₗ[ℂ] ℂ) := by
  obtain ⟨U, u, hu, t, ht, hI⟩ := section_local_equation f p hp (q default)
  obtain ⟨a, ha, hqa⟩ := V.2.exists_basicOpen_le ⟨q default, hu⟩ hV
  let ρ : Γ(X, X.basicOpen u) →+* Γ(X, X.basicOpen a) :=
    (X.presheaf.map (homOfLE ha).op).hom
  have hreg : ρ t ∈ nonZeroDivisors Γ(X, X.basicOpen a) :=
    VasiuICM.affineRestriction_mem_nonZeroDivisors (X.affineBasicOpen u)
      (X.affineBasicOpen a) ha ht
  have heq : p.ker.ideal (X.affineBasicOpen a) = Ideal.span {ρ t} := by
    calc
      _ = (p.ker.ideal (X.affineBasicOpen u)).map ρ :=
        (p.ker.map_ideal (U := X.affineBasicOpen a)
          (V := X.affineBasicOpen u) ha).symm
      _ = (Ideal.span {t}).map ρ := by rw [hI]
      _ = _ := by rw [Ideal.map_span, Set.image_singleton]; rfl
  have hq : Set.range q ⊆ (X.basicOpen a : Set X) := by
    rintro _ ⟨x, rfl⟩
    simpa only [Subsingleton.elim x default] using hqa
  exact ⟨a, ρ t, hreg, heq, hq,
    ⟨cartierGeometricPointCoordinates p.ker (X.affineBasicOpen a) (ρ t) hreg heq q hq⟩⟩

end ArithCoh.RelativeCanonical
