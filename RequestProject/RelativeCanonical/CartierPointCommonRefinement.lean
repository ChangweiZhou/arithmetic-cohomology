import RequestProject.RelativeCanonical.CartierPointFrameRestriction
import RequestProject.RelativeCanonical.CartierGeometricPointFrameChange

/-! Any two original Cartier frames at a complex point admit a genuine
common affine refinement. Their point-fibre transition is the evaluation of
the unit between the restricted original equations. -/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
namespace ArithCoh.RelativeCanonical

/-- Affine neighborhoods of the literal complex point form a directed basis. -/
theorem geometricComplexPoint_common_affine {X : Scheme.{0}}
    (p : Spec (CommRingCat.of ℂ) ⟶ X) (U V : X.Opens)
    (hpU : Set.range p ⊆ (U : Set X)) (hpV : Set.range p ⊆ (V : Set X)) :
    ∃ W : X.affineOpens, W.1 ≤ U ∧ W.1 ≤ V ∧ Set.range p ⊆ (W.1 : Set X) := by
  obtain ⟨W, hW, hpW, hWU⟩ := exists_isAffineOpen_mem_and_subset
    (show p default ∈ U ⊓ V from ⟨hpU ⟨default, rfl⟩, hpV ⟨default, rfl⟩⟩)
  refine ⟨⟨W, hW⟩, (show W ≤ U ⊓ V from hWU).trans inf_le_left,
    (show W ≤ U ⊓ V from hWU).trans inf_le_right, ?_⟩
  rintro _ ⟨x, rfl⟩
  simpa only [Subsingleton.elim x default] using hpW

/-- The coefficient on the genuine original point fibre is computed on a
produced common affine neighborhood. No overlap or metric law is assumed. -/
theorem cartierGeometricPointCoordinates_common_refinement {X : Scheme.{0}}
    (I : X.IdealSheafData) (U V : X.affineOpens)
    (t₁ : Γ(X, U.1)) (t₂ : Γ(X, V.1))
    (ht₁ : t₁ ∈ nonZeroDivisors Γ(X, U.1))
    (ht₂ : t₂ ∈ nonZeroDivisors Γ(X, V.1))
    (h₁ : I.ideal U = Ideal.span {t₁}) (h₂ : I.ideal V = Ideal.span {t₂})
    (p : Spec (CommRingCat.of ℂ) ⟶ X)
    (hpU : Set.range p ⊆ (U.1 : Set X))
    (hpV : Set.range p ⊆ (V.1 : Set X)) :
    ∃ (W : X.affineOpens) (hWU : W.1 ≤ U.1) (hWV : W.1 ≤ V.1)
      (hpW : Set.range p ⊆ (W.1 : Set X)) (u : Γ(X, W.1)ˣ),
      X.presheaf.map (homOfLE hWV).op t₂ =
        (u : Γ(X, W.1)) * X.presheaf.map (homOfLE hWU).op t₁ ∧
      ∀ v : GeometricComplexPointFibre I.toModules p,
        cartierGeometricPointCoordinates I U t₁ ht₁ h₁ p hpU v =
          cartierPointEquationEvaluation W p hpW u *
            cartierGeometricPointCoordinates I V t₂ ht₂ h₂ p hpV v := by
  obtain ⟨W, hWU, hWV, hpW⟩ := geometricComplexPoint_common_affine p U.1 V.1 hpU hpV
  have htW₁ := VasiuICM.affineRestriction_mem_nonZeroDivisors U W hWU ht₁
  have htW₂ := VasiuICM.affineRestriction_mem_nonZeroDivisors V W hWV ht₂
  have hW₁ := cartierIdeal_restricted_equation I U W hWU t₁ h₁
  have hW₂ := cartierIdeal_restricted_equation I V W hWV t₂ h₂
  obtain ⟨u, hu⟩ := regularCartierEquations_unit_change htW₁ (hW₁.symm.trans hW₂)
  refine ⟨W, hWU, hWV, hpW, u, hu, ?_⟩
  intro v
  rw [cartierGeometricPointCoordinates_restrict I U W hWU t₁ h₁ ht₁ p hpW v,
    cartierGeometricPointCoordinates_restrict I V W hWV t₂ h₂ ht₂ p hpW v]
  exact cartierGeometricPointCoordinates_change I W _ _ htW₁ htW₂ hW₁ hW₂ p hpW u hu v

end ArithCoh.RelativeCanonical
