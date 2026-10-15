module

public import RequestProject.Faltings.Calculus.EllipticCurves_Torus
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Ring

/-!
# Faltings "Calculus on Arithmetic Surfaces", §7: the genus-1 LEMMA

The paper's explicit formulas on `X = ℂ/(1,τ)`:
(a) `g(z₁,z₂) = log|θ(iτ,z₁−z₂)| − log‖η‖(τ)`;
(b) the metric on `Ω¹` via the adjunction formula;
(c) `δ(X) = −log‖Δ‖(τ) − 8log(2π)`.

Plus proved formal consequences: translation invariance of `g`, the `η`-form
of `δ`, and the log-norm of the Hodge section.
-/

noncomputable section

namespace ArithCoh.Faltings.Calculus

open Filter Topology

/-- Lemma (a): the Arakelov Green function via the theta function. -/
public theorem green_torus_formula (T : GenusOneTorus)
    (A : GenusOneAnalyticInput T) (z₁ z₂ : ℂ) :
    T.greenLaplacian z₁ z₂
      = Real.log (T.thetaAbs (z₁ - z₂)) - Real.log T.etaNorm :=
  A.greenTheta z₁ z₂

/-- The Green function is translation-invariant (formal consequence). -/
public theorem green_translation_invariant (T : GenusOneTorus)
    (A : GenusOneAnalyticInput T) (z₁ z₂ w : ℂ) :
    T.greenLaplacian (z₁ + w) (z₂ + w) = T.greenLaplacian z₁ z₂ := by
  rw [A.greenTheta, A.greenTheta]
  have h : (z₁ + w) - (z₂ + w) = z₁ - z₂ := by ring
  rw [h]

/-- Lemma (c): the Faltings invariant for genus 1. -/
public theorem faltings_delta_genus_one (T : GenusOneTorus)
    (A : GenusOneAnalyticInput T) :
    T.faltingsDelta = -Real.log T.discNorm - 8 * Real.log (2 * Real.pi) :=
  A.deltaFormula

/-- The `η`-form of `δ(X)`, by substituting `‖Δ‖ = (2π)¹²‖η‖²⁴`. -/
public theorem faltings_delta_via_eta (T : GenusOneTorus)
    (A : GenusOneAnalyticInput T) :
    T.faltingsDelta = -24 * Real.log T.etaNorm - 20 * Real.log (2 * Real.pi) := by
  rw [A.deltaFormula, A.etaDelta]
  ring

/-- Lemma (b): the metric on `Ω¹` via the adjunction formula
    `log‖dz‖ = lim_{z→0}(log|z| − g(0,z))`. -/
public theorem metric_on_differentials (T : GenusOneTorus)
    (A : GenusOneAnalyticInput T) :
    Tendsto (fun z : ℂ => Real.log ‖z‖ - T.greenLaplacian 0 z)
      (nhdsWithin 0 {0}ᶜ) (nhds (Real.log T.diffNorm)) :=
  A.adjunction

/-- Log-norm of the paper's Hodge section `(2π)¹²Δ(τ)dz^{⊗12}`. -/
public theorem hodge_section_log_norm (T : GenusOneTorus)
    (A : GenusOneAnalyticInput T) :
    Real.log T.hodgeNorm = 12 * Real.log (2 * Real.pi)
      + Real.log T.discNorm + 12 * Real.log T.diffNorm := by
  have h1 : ((2 * Real.pi) ^ 12 : ℝ) ≠ 0 :=
    ne_of_gt (pow_pos (by positivity) 12)
  have h2 : T.discNorm ≠ 0 := ne_of_gt T.discNorm_pos
  have h3 : (T.diffNorm ^ 12 : ℝ) ≠ 0 := ne_of_gt (pow_pos T.diffNorm_pos 12)
  rw [A.hodgeSection, Real.log_mul (mul_ne_zero h1 h2) h3,
    Real.log_mul h1 h2, Real.log_pow, Real.log_pow]
  norm_cast

end ArithCoh.Faltings.Calculus
