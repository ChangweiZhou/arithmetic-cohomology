module

public import RequestProject.Faltings.Calculus.AdmissibleMetrics
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Formal track — Theorem 1: definitions

For `ℒ̄` admissible, a metric on `χ(RΓ(X,ℒ))` with:
i) isometric isomorphisms induce isometries;
ii) scaling the metric by `a > 0` scales by `a^χ(ℒ)`, `χ(ℒ) = deg + 1 − g`;
iii) `χ(RΓ(𝒪(D))) ≅ χ(RΓ(𝒪(D−P))) ⊗ 𝒪(D)[P]` is an isometry.
Existence (theta functions, §4–§5) is the named analytic input.
-/

noncomputable section

namespace ArithCoh.Faltings.Calculus.Formal

variable {X : ArithmeticSurface} {Div : Type} [AddCommGroup Div] [Module ℝ Div]
variable (S : ArakelovSetup X Div)

/-- Point divisors, fibre metrics on `𝒪(D)[P]`, divisor induction principle. -/
public structure DetData (Div : Type) [AddCommGroup Div] where
  isPoint : Div → Prop
  fibScale : Div → Div → ℝ
  fibScale_pos : ∀ D P, 0 < fibScale D P

public structure DivisorInduction (dd : DetData Div) where
  induction : ∀ (P : Div → Prop), P 0 →
    (∀ D Q, P D → dd.isPoint Q → P (D + Q)) →
    (∀ D Q, P D → dd.isPoint Q → P (D - Q)) → ∀ D, P D

/-- A metric system on the `χ(RΓ)`'s satisfying Theorem 1 i), ii), iii). -/
public structure DetSystem (dd : DetData Div) where
  detScale : MetrizedBundle Div → ℝ
  pos : ∀ B, 0 < detScale B
  iso_inv : ∀ B₁ B₂, B₁.cls = B₂.cls → B₁.shift = B₂.shift →
    detScale B₁ = detScale B₂
  scale_twist : ∀ B t, detScale (B.scale t)
    = Real.exp (S.eulerCharRR B.cls * t) * detScale B
  add_point : ∀ D Q, dd.isPoint Q → detScale (MetrizedBundle.canonical D)
    = detScale (MetrizedBundle.canonical (D - Q)) * dd.fibScale D Q

/-- Faltings Theorem 1 (existence): the analytic construction via theta
    functions (§4–§5). Named hypothesis — the hard analysis. -/
public structure FaltingsTheorem1 (dd : DetData Div) where
  sys : DetSystem S dd

end ArithCoh.Faltings.Calculus.Formal
