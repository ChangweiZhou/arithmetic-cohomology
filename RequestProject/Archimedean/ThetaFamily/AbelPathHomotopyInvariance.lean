module

public import RequestProject.Archimedean.ThetaFamily.AbelHomotopyStrip

/-!
# Homotopy invariance of the actual Abel path integral

A finite grid is constructed from the actual chart disk cover of the continuous
homotopy. Adjacent row integrals agree by the checked four-corner cancellation
and fixed boundary values. Finite induction reaches the original two paths.
No smoothness of paths or homotopies, concatenation formula, or period premise
is used.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set Metric
open ArithCoh.Curves

namespace ArithCoh.Archimedean.ThetaFamily

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance abelHomotopyInvariantPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- The actual Abel integral is invariant under every continuous
endpoint-fixed homotopy of the original paths. -/
theorem abelPathIntegral_eq_of_homotopy
    {p q : ComplexRationalPoint C σ} {γ₀ γ₁ : Path p q} (H : γ₀.Homotopy γ₁) :
    abelPathIntegral C σ hSmooth γ₀ = abelPathIntegral C σ hSmooth γ₁ := by
  obtain ⟨G⟩ := abelHomotopyGrid_nonempty C σ hSmooth H
  have hrow : ∀ n ≤ G.length,
      abelPathIntegral C σ hSmooth (H.eval (G.time n)) =
        abelPathIntegral C σ hSmooth (H.eval (G.time 0)) := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      have hlt : n < G.length := Nat.lt_of_succ_le hn
      exact (G.adjacent_rows ⟨n, hlt⟩).trans (ih hlt.le)
  have h := hrow G.length le_rfl
  simpa only [G.first, G.last, H.eval_zero, H.eval_one] using h.symm

/-- The actual homotopic-path relation therefore preserves the constructed integral. -/
theorem abelPathIntegral_eq_of_homotopic
    {p q : ComplexRationalPoint C σ} {γ₀ γ₁ : Path p q} (h : γ₀.Homotopic γ₁) :
    abelPathIntegral C σ hSmooth γ₀ = abelPathIntegral C σ hSmooth γ₁ := by
  obtain ⟨H⟩ := h
  exact abelPathIntegral_eq_of_homotopy C σ hSmooth H

end ArithCoh.Archimedean.ThetaFamily
