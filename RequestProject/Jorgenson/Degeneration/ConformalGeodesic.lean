module

public import RequestProject.Jorgenson.Degeneration.PlumbingHolomorphic
public import RequestProject.Jorgenson.Degeneration.ConformalAtlasMetric
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # The conformal geodesic equation in complex coordinates

For the metric ρ|dz|² the complex Christoffel coefficient is ∂z log ρ.
The affine-parameter geodesic equation is z''+(∂z log ρ)(z')²=0.
All derivatives below are actual real directional or curve derivatives.
-/

@[expose] public noncomputable section

open Set Topology
open scoped ContDiff

namespace ArithCoh.Jorgenson.Degeneration.Conformal

/-- Directional derivative of log density in the real vector direction v. -/
def logDensityDirectional (ρ : ℂ → ℝ) (z v : ℂ) : ℝ :=
  deriv (fun t : ℝ => Real.log (ρ (z + t • v))) 0

/-- ∂z log ρ = (∂x log ρ - i∂y log ρ)/2. -/
def christoffel (ρ : ℂ → ℝ) (z : ℂ) : ℂ :=
  ((logDensityDirectional ρ z 1 : ℂ) - Complex.I * (logDensityDirectional ρ z Complex.I : ℂ)) / 2

/-- The actual affine-parameter geodesic equation for a conformal density. -/
structure GeodesicEquation (ρ : ℂ → ℝ) (γ : ℝ → ℂ) : Prop where
  smooth : ContDiff ℝ 2 γ
  equation : ∀ t, deriv (deriv γ) t + christoffel ρ (γ t) * (deriv γ t) ^ 2 = 0

variable {M ι : Type*} [TopologicalSpace M]

/-- A global curve stays in one actual metric chart and satisfies the
standard conformal geodesic equation in that chart. -/
def AtlasMetric.GeodesicInChart {c : ι → OpenPartialHomeomorph M ℂ} (A : AtlasMetric c)
    (i : ι) (γ : ℝ → M) : Prop :=
  (∀ t, γ t ∈ (c i).source) ∧ GeodesicEquation (A.weight i) (fun t => c i (γ t))

/-- Directional derivative of log radius, without a choice of complex log. -/
theorem log_norm_directional {z : ℂ} (hz : z ≠ 0) (v : ℂ) :
    HasDerivAt (fun t : ℝ => Real.log ‖z + t • v‖) (inner ℝ z v / ‖z‖ ^ 2) 0 := by
  have hp : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
    have hv : HasDerivAt (fun t : ℝ => t • v) v 0 := by
      simpa only [id_eq, one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const v
    exact hv.const_add z
  have hn := hp.norm_sq
  have hl := (hn.log (by simpa using pow_ne_zero 2 (norm_ne_zero_iff.mpr hz))).div_const 2
  convert hl using 1
  · funext t
    rw [Real.log_pow]
    norm_num
  · simp only [zero_smul, add_zero]
    ring

end ArithCoh.Jorgenson.Degeneration.Conformal
