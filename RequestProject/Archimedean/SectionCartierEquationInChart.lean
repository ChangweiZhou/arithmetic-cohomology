import RequestProject.Reuse.AnthropicSectionCartier
import RequestProject.Vasiu.IdealSheafModuleFrames

/-! Produce a genuine Cartier equation on a principal refinement of a
prescribed original affine chart. This fixes the chart required by the
analytic simple-zero bridge instead of replacing that chart. -/

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace ArithCoh.Archimedean

/-- The equation of the actual section ideal can be produced inside the
prescribed affine coordinate chart, without a supplied local parameter. -/
theorem section_cartier_equation_in_affine_chart
    {X S : Scheme.{u}} (p : X ⟶ S) [IsSeparated p]
    [SmoothOfRelativeDimension 1 p] (e : S ⟶ X) (he : e ≫ p = 𝟙 S)
    (s : S) (V : X.affineOpens) (hs : e s ∈ V.1) :
    ∃ a : Γ(X, V.1), e s ∈ X.basicOpen a ∧
      ∃ t : Γ(X, X.basicOpen a),
        t ∈ nonZeroDivisors Γ(X, X.basicOpen a) ∧
        e.ker.ideal (X.affineBasicOpen a) = Ideal.span {t} := by
  obtain ⟨U, u, hu, t, ht, hI⟩ := section_local_equation p e he (e s)
  obtain ⟨a, ha, hsa⟩ := V.2.exists_basicOpen_le ⟨e s, hu⟩ hs
  let ρ : Γ(X, X.basicOpen u) →+* Γ(X, X.basicOpen a) :=
    (X.presheaf.map (homOfLE ha).op).hom
  refine ⟨a, hsa, ρ t,
    VasiuICM.affineRestriction_mem_nonZeroDivisors (X.affineBasicOpen u)
      (X.affineBasicOpen a) ha ht, ?_⟩
  calc
    e.ker.ideal (X.affineBasicOpen a) =
        (e.ker.ideal (X.affineBasicOpen u)).map ρ :=
      (e.ker.map_ideal (U := X.affineBasicOpen a)
        (V := X.affineBasicOpen u) ha).symm
    _ = (Ideal.span {t}).map ρ := by rw [hI]
    _ = Ideal.span {ρ t} := by
      rw [Ideal.map_span, Set.image_singleton]
      rfl

end ArithCoh.Archimedean
