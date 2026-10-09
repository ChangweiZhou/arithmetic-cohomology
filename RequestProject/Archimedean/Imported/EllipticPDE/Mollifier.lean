/-
Focused port of EllipticPDE ae5e3390b889404f64f1a308f4934c72c60556d9,
lean/EllipticPdes/Analysis/Mollifier.lean. The original Apache-2.0
source and license are retained in upstream/. Only the radius family and
smooth/compact convolution producers are imported. No environment change.
-/
/-
Copyright (c) 2026 Alejandro Soto Franco. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alejandro Soto Franco
-/

module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-!
# Standard mollifiers: focused local port

The standard shrinking bump family, its radius bounds, and the smoothness and
compact-support producers for convolution are retained from the pinned source.
The unrelated supremum and thickening bounds are omitted.
-/

@[expose] public section

open MeasureTheory Metric Filter Topology Set
open scoped NNReal ENNReal Convolution Pointwise

noncomputable section

namespace EllipticPdes

section Radii

variable {E : Type*} [NormedAddCommGroup E]

/-- The `n`-th bump of the standard mollifying family of scale `r`, of outer radius
`r / (n + 1)` and inner radius half of it. -/
def mollifier {r : ℝ} (hr : 0 < r) (n : ℕ) : ContDiffBump (0 : E) where
  rIn := r / (n + 1) / 2
  rOut := r / (n + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := half_lt_self (by positivity)

/-- The outer radius of `mollifier hr n` is `r / (n + 1)`. -/
@[simp] theorem rOut_mollifier {r : ℝ} (hr : 0 < r) (n : ℕ) :
    (mollifier hr n : ContDiffBump (0 : E)).rOut = r / (n + 1) := rfl

/-- The inner radius of `mollifier hr n` is `r / (n + 1) / 2`. -/
@[simp] theorem rIn_mollifier {r : ℝ} (hr : 0 < r) (n : ℕ) :
    (mollifier hr n : ContDiffBump (0 : E)).rIn = r / (n + 1) / 2 := rfl

/-- The bumps of the standard mollifying family have outer radius at most `r`. -/
theorem rOut_mollifier_le {r : ℝ} (hr : 0 < r) (n : ℕ) :
    (mollifier hr n : ContDiffBump (0 : E)).rOut ≤ r := by
  rw [rOut_mollifier]
  exact div_le_self hr.le (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])

/-- The outer radius of a standard mollifier is at most twice its inner radius. -/
theorem rOut_mollifier_le_two_mul_rIn {r : ℝ} (hr : 0 < r) (n : ℕ) :
    (mollifier hr n : ContDiffBump (0 : E)).rOut
      ≤ 2 * (mollifier hr n : ContDiffBump (0 : E)).rIn :=
  le_of_eq (by simp only [rOut_mollifier, rIn_mollifier]; ring)

/-- The outer radii of the standard mollifying family tend to zero. -/
theorem tendsto_rOut_mollifier {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n => (mollifier hr n : ContDiffBump (0 : E)).rOut) atTop (𝓝 0) := by
  simpa [div_eq_mul_inv, mul_comm] using
    tendsto_one_div_add_atTop_nhds_zero_nat.const_mul r

end Radii

section Convolution

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [HasContDiffBump E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  [μ.IsAddHaarMeasure] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The mollification of a locally integrable function is smooth. -/
theorem contDiff_normed_convolution (ρ : ContDiffBump (0 : E)) {h : E → F}
    (hh : LocallyIntegrable h μ) :
    ContDiff ℝ (⊤ : ℕ∞) (ρ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] h) :=
  ρ.hasCompactSupport_normed.contDiff_convolution_left _ ρ.contDiff_normed hh

/-- The mollification of a compactly supported function has compact support. -/
theorem hasCompactSupport_normed_convolution (ρ : ContDiffBump (0 : E)) {h : E → F}
    (hh : HasCompactSupport h) :
    HasCompactSupport (ρ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] h) :=
  HasCompactSupport.convolution _ ρ.hasCompactSupport_normed hh


end Convolution

end EllipticPdes
