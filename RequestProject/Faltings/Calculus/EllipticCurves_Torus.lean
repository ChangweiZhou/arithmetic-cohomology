module

public import Mathlib.Topology.Basic
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Faltings "Calculus on Arithmetic Surfaces", §7: genus-1 torus data

`X = ℂ/(1,τ)`, `τ = a+ib ∈ ℍ` (well-determined up to `SL(2,ℤ)`). The paper's
analytic quantities: `‖Δ‖(τ)` (Petersson norm of the discriminant cusp form),
`‖η‖(τ)` (Dedekind eta), `|θ(iτ,·)|`, the Arakelov Green function `g`,
the Faltings invariant `δ(X)`, `‖dz‖`, and `‖(2π)¹²Δ(τ)dz^{⊗12}‖`.

Deep analytic facts are the named hypothesis structure `GenusOneAnalyticInput`.
-/

noncomputable section

namespace ArithCoh.Faltings.Calculus

open Filter Topology

/-- Genus-1 complex torus data from §7. -/
public structure GenusOneTorus where
  imTau : ℝ
  imTau_pos : 0 < imTau
  discNorm : ℝ
  discNorm_pos : 0 < discNorm
  etaNorm : ℝ
  etaNorm_pos : 0 < etaNorm
  qNorm : ℝ
  qNorm_pos : 0 < qNorm
  thetaAbs : ℂ → ℝ
  thetaAbs_pos : ∀ z, 0 < thetaAbs z
  greenLaplacian : ℂ → ℂ → ℝ
  faltingsDelta : ℝ
  diffNorm : ℝ
  diffNorm_pos : 0 < diffNorm
  hodgeNorm : ℝ
  hodgeNorm_pos : 0 < hodgeNorm

/-- Named analytic input for §7.
    - `greenTheta`: Lemma (a), `g(z₁,z₂) = log|θ(iτ,z₁−z₂)| − log‖η‖(τ)`;
    - `deltaFormula`: Lemma (c), `δ(X) = −log‖Δ‖(τ) − 8log(2π)`;
    - `etaDelta`: `log‖Δ‖ = 12log(2π) + 24log‖η‖`;
    - `adjunction`: Lemma (b), `log‖dz‖ = lim_{z→0}(log|z| − g(0,z))`;
    - `hodgeSection`: norm of `(2π)¹²Δ(τ)dz^{⊗12}` (Theorem 7b). -/
public structure GenusOneAnalyticInput (T : GenusOneTorus) where
  greenTheta : ∀ z₁ z₂ : ℂ, T.greenLaplacian z₁ z₂
      = Real.log (T.thetaAbs (z₁ - z₂)) - Real.log T.etaNorm
  deltaFormula : T.faltingsDelta
      = -Real.log T.discNorm - 8 * Real.log (2 * Real.pi)
  etaDelta : Real.log T.discNorm
      = 12 * Real.log (2 * Real.pi) + 24 * Real.log T.etaNorm
  adjunction : Tendsto (fun z : ℂ => Real.log ‖z‖ - T.greenLaplacian 0 z)
      (nhdsWithin 0 {0}ᶜ) (nhds (Real.log T.diffNorm))
  hodgeSection : T.hodgeNorm = (2 * Real.pi) ^ 12 * T.discNorm * T.diffNorm ^ 12

end ArithCoh.Faltings.Calculus
