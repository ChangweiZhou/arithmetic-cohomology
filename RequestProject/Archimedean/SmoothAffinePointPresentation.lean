module

public import RequestProject.Archimedean.SmoothAffinePresentation

/-!
# Actual points in smooth affine presentation neighborhoods

An over-ℂ rational point factors through an open containing its unique
underlying source point. Smooth relative dimension then supplies a finite
submersive presentation of the actual section algebra on a selected affine
open. The point factorization and scalar map are retained explicitly.

No analytic openness of this inclusion into global points is asserted.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace ArithCoh.Archimedean

variable {X : Scheme} (f : X ⟶ Spec (CommRingCat.of ℂ))

/-- A genuine over-base point factors through any open containing its image. -/
theorem exists_affineSchemePoint_of_mem (U : X.Opens)
    (p : Spec (CommRingCat.of ℂ) ⟶ X)
    (hp : p ≫ f = 𝟙 (Spec (CommRingCat.of ℂ))) (hx : p default ∈ U) :
    ∃ q : AffineSchemePoint f U, q.1 ≫ U.ι = p := by
  have hrange : Set.range p ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro y ⟨z, rfl⟩
    simpa only [Subsingleton.elim z default] using hx
  let q : Spec (CommRingCat.of ℂ) ⟶ U.toScheme :=
    IsOpenImmersion.lift U.ι p hrange
  have hq : q ≫ U.ι = p := IsOpenImmersion.lift_fac U.ι p hrange
  refine ⟨⟨q, ?_⟩, hq⟩
  rw [← Category.assoc, hq]
  exact hp

/-- The selected affine neighborhood has both the actual lifted point and a
finite submersive presentation of its actual scalar section algebra.
`P.dimension` is retained for the subsequent complementary-coordinate proof. -/
theorem exists_affineSchemePoint_submersivePresentation (n : ℕ)
    [SmoothOfRelativeDimension n f] (p : Spec (CommRingCat.of ℂ) ⟶ X)
    (hp : p ≫ f = 𝟙 (Spec (CommRingCat.of ℂ))) :
    ∃ (U : X.Opens) (_ : IsAffineOpen U) (q : AffineSchemePoint f U),
      q.1 ≫ U.ι = p ∧
      (letI := affineSectionAlgebra f U
       ∃ (ι ρ : Type) (_ : Finite ρ) (_ : Finite ι)
         (P : Algebra.SubmersivePresentation ℂ Γ(X, U) ι ρ), P.dimension = n) := by
  obtain ⟨U, hU, hx, hstandard⟩ :=
    exists_affineSection_standardSmoothOfRelativeDimension f n (p default)
  obtain ⟨q, hq⟩ := exists_affineSchemePoint_of_mem f U p hp hx
  refine ⟨U, hU, q, hq, ?_⟩
  letI := affineSectionAlgebra f U
  letI : Algebra.IsStandardSmoothOfRelativeDimension n ℂ Γ(X, U) := hstandard
  exact Algebra.IsStandardSmoothOfRelativeDimension.out (n := n) (R := ℂ) (S := Γ(X, U))

end ArithCoh.Archimedean
