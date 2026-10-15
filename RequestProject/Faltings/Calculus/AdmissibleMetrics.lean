module

public import RequestProject.Faltings.Calculus.MetrizedBundle
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith

/-!
# Formal track — admissible metrics

§3. A metric is **admissible** if its curvature is harmonic
(`c₁(ℒ̄) = deg(ℒ)·μ`). The canonical Green-function metric on `𝒪(D)` is
admissible — the hard analytic input (needs §3). Closure under scaling and
tensor product is formal.
-/

noncomputable section

namespace ArithCoh.Faltings.Calculus.Formal

variable {Div : Type} [AddCommGroup Div] [Module ℝ Div]

/-- Admissibility with the paper's closure properties.
    `adm_canonical` is the named analytic input from §3. -/
public structure AdmissibleTheory (Div : Type) [AddCommGroup Div] [Module ℝ Div] where
  adm : MetrizedBundle Div → Prop
  adm_canonical : ∀ D, adm (MetrizedBundle.canonical D)
  adm_scale : ∀ B t, adm B → adm (B.scale t)
  adm_tensor : ∀ B₁ B₂, adm B₁ → adm B₂ → adm (B₁.tensor B₂)

variable (A : AdmissibleTheory Div)

/-- Positive rescaling preserves admissibility (Theorem 1 ii needs this). -/
public theorem AdmissibleTheory.adm_scale_pos (B : MetrizedBundle Div) (a : ℝ)
    (hB : A.adm B) : A.adm (B.scale (Real.log a)) :=
  A.adm_scale B (Real.log a) hB

/-- The dual of an admissible bundle is admissible. -/
public theorem AdmissibleTheory.adm_dual (B : MetrizedBundle Div)
    (hB : A.adm B) : A.adm B.dual := by
  have hsc := A.adm_scale (MetrizedBundle.canonical (-B.cls)) (-B.shift)
    (A.adm_canonical (-B.cls))
  have heq : B.dual = (MetrizedBundle.canonical (-B.cls)).scale (-B.shift) := by
    ext <;> simp [MetrizedBundle.dual, MetrizedBundle.scale, MetrizedBundle.canonical]
  rw [heq]; exact hsc

end ArithCoh.Faltings.Calculus.Formal
