module

public import RequestProject.Faltings.Calculus.DetCohomologyDefs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Formal track — Theorem 1: uniqueness

**Proved:** any two systems satisfying i), ii), iii) differ by a common
positive scalar (the paper's "Furthermore" clause).
-/

noncomputable section

namespace ArithCoh.Faltings.Calculus.Formal

variable {X : ArithmeticSurface} {Div : Type} [AddCommGroup Div] [Module ℝ Div]
variable (S : ArakelovSetup X Div)

variable {dd : DetData Div}
variable (s₁ s₂ : DetSystem S dd)

/-- The cross-ratio `s₁/s₂` on canonical bundles is constant in `D`. -/
private theorem ratio_canonical (di : DivisorInduction dd) (D : Div) :
    s₁.detScale (MetrizedBundle.canonical D) * s₂.detScale (MetrizedBundle.canonical 0)
    = s₂.detScale (MetrizedBundle.canonical D)
      * s₁.detScale (MetrizedBundle.canonical 0) := by
  refine di.induction (fun D =>
    s₁.detScale (MetrizedBundle.canonical D) * s₂.detScale (MetrizedBundle.canonical 0)
    = s₂.detScale (MetrizedBundle.canonical D)
      * s₁.detScale (MetrizedBundle.canonical 0)) ?_ ?_ ?_ D
  · ring
  · intro D Q IH hQ
    have h1 := s₁.add_point (D + Q) Q hQ
    have h2 := s₂.add_point (D + Q) Q hQ
    have e : (D + Q) - Q = D := by simp
    rw [e] at h1 h2
    rw [h1, h2]
    linear_combination (dd.fibScale (D + Q) Q) * IH
  · intro D Q IH hQ
    have h1 := s₁.add_point D Q hQ
    have h2 := s₂.add_point D Q hQ
    have hf : dd.fibScale D Q ≠ 0 := ne_of_gt (dd.fibScale_pos D Q)
    have key : s₁.detScale (MetrizedBundle.canonical (D - Q)) * dd.fibScale D Q
        * s₂.detScale (MetrizedBundle.canonical 0)
        = s₂.detScale (MetrizedBundle.canonical (D - Q)) * dd.fibScale D Q
        * s₁.detScale (MetrizedBundle.canonical 0) := by
      linear_combination IH - s₂.detScale (MetrizedBundle.canonical 0) * h1
        + s₁.detScale (MetrizedBundle.canonical 0) * h2
    have key2 : (s₁.detScale (MetrizedBundle.canonical (D - Q))
        * s₂.detScale (MetrizedBundle.canonical 0)) * dd.fibScale D Q
        = (s₂.detScale (MetrizedBundle.canonical (D - Q))
        * s₁.detScale (MetrizedBundle.canonical 0)) * dd.fibScale D Q := by
      linear_combination key
    exact mul_right_cancel₀ hf key2

/-- Theorem 1, uniqueness clause (the paper's "Furthermore"): any two
    systems satisfying i), ii), iii) differ by a common positive scalar. -/
public theorem detSystem_unique (di : DivisorInduction dd) :
    ∃ c, 0 < c ∧ ∀ B, s₁.detScale B = c * s₂.detScale B := by
  refine ⟨s₁.detScale (MetrizedBundle.canonical 0)
    / s₂.detScale (MetrizedBundle.canonical 0),
    div_pos (s₁.pos _) (s₂.pos _), fun B => ?_⟩
  have hB1 : s₁.detScale B = Real.exp (S.eulerCharRR B.cls * B.shift)
      * s₁.detScale (MetrizedBundle.canonical B.cls) := by
    conv_lhs => rw [← MetrizedBundle.scale_canonical_eq B]
    exact s₁.scale_twist (MetrizedBundle.canonical B.cls) B.shift
  have hB2 : s₂.detScale B = Real.exp (S.eulerCharRR B.cls * B.shift)
      * s₂.detScale (MetrizedBundle.canonical B.cls) := by
    conv_lhs => rw [← MetrizedBundle.scale_canonical_eq B]
    exact s₂.scale_twist (MetrizedBundle.canonical B.cls) B.shift
  have hcB : s₁.detScale (MetrizedBundle.canonical B.cls)
      = (s₁.detScale (MetrizedBundle.canonical 0)
        / s₂.detScale (MetrizedBundle.canonical 0))
        * s₂.detScale (MetrizedBundle.canonical B.cls) := by
    rw [div_mul_eq_mul_div, eq_div_iff (ne_of_gt (s₂.pos _))]
    linear_combination ratio_canonical S s₁ s₂ di B.cls
  rw [hB1, hB2, hcB]; ring

end ArithCoh.Faltings.Calculus.Formal
