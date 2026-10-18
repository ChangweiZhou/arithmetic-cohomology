module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

set_option autoImplicit false

/-!
# Genuine Hilbert graph closure from TWO quantitative approximation rates

The Wentworth original quartic Euler-family construction yields two
distinct convergence speeds in the true Haar boundary graph:

  ||v_δ-v||² <= C δ,
  ||w_δ-w||² <= sqrt(C δ) D,

with δ>0 arbitrarily small and fixed C,D>=0. This does NOT
a priori give graph closure unless value and normal witnesses
are the SAME element at each δ.

Here is a general normed-space closure theorem with precisely
those simultaneous bounds, proved by the explicit positive
sequence δ_m = δ₀/(m+1), the genuine √ continuity at zero,
and the product topology/metric, not by an assumed graph-core
density principle.

In applications the closed target set is the inverse image of
the ORIGINAL minimal geometric DtN graph under the previously
constructed continuous real-linear Fourier+Q_geom graph map.
The theorem itself does not assume any operator is self-adjoint.

This file retains the same simultaneous-witness closure statement.
The bounded integration check status is recorded separately.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthGraphClosure

open Filter
open scoped Topology

/-- Quantitative simultaneous error witnesses with δ→0
belong to the closure of their ORIGINAL common graph set.
The second error has a slower O(δ^(1/4)) norm rate.
No independent choices of value and normal are permitted. -/
theorem mem_closure_of_two_sqrt_rates
    {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    (S : Set (E × F)) (v : E) (w : F)
    (C D δ₀ : ℝ)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hδ₀ : 0 < δ₀)
    (hWitness : ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∃ p : E × F, p ∈ S ∧
        ‖p.1 - v‖ ^ 2 ≤ C * δ ∧
        ‖p.2 - w‖ ^ 2 ≤ Real.sqrt (C * δ) * D) :
    (v, w) ∈ closure S := by
  classical
  let δ : ℕ → ℝ := fun m => δ₀ / ((m : ℝ) + 1)
  have hδPos (m : ℕ) : 0 < δ m := by
    dsimp [δ]
    positivity
  have hδLe (m : ℕ) : δ m ≤ δ₀ := by
    have hDen : (1 : ℝ) ≤ (m : ℝ) + 1 := by
      have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
      linarith
    dsimp [δ]
    exact (div_le_iff₀ (by positivity : 0 < (m : ℝ) + 1)).mpr
      (by nlinarith [mul_le_mul_of_nonneg_left hDen hδ₀.le])
  let p : ℕ → E × F := fun m =>
    Classical.choose (hWitness (δ m) (hδPos m) (hδLe m))
  have hp (m : ℕ) : p m ∈ S :=
    (Classical.choose_spec
      (hWitness (δ m) (hδPos m) (hδLe m))).1
  have hValueSq (m : ℕ) :
      ‖(p m).1 - v‖ ^ 2 ≤ C * δ m :=
    (Classical.choose_spec
      (hWitness (δ m) (hδPos m) (hδLe m))).2.1
  have hNormalSq (m : ℕ) :
      ‖(p m).2 - w‖ ^ 2 ≤ Real.sqrt (C * δ m) * D :=
    (Classical.choose_spec
      (hWitness (δ m) (hδPos m) (hδLe m))).2.2
  have hδLim : Tendsto δ atTop (𝓝 0) := by
    have ht : Tendsto
        (fun m : ℕ => 1 / ((m : ℝ) + 1))
        atTop (𝓝 (0 : ℝ)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hs := (tendsto_const_nhds (x := δ₀)).mul ht
    simpa only [δ, div_eq_mul_inv, one_mul, mul_zero] using hs
  have hRateLim : Tendsto (fun m => C * δ m)
      atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := C)).mul hδLim
    simpa only [mul_zero] using h
  have hSqrtLim : Tendsto (fun m => Real.sqrt (C * δ m))
      atTop (𝓝 0) := by
    have h := Real.continuous_sqrt.continuousAt.tendsto.comp hRateLim
    simpa only [Real.sqrt_zero] using h
  have hRate2Lim : Tendsto
      (fun m => Real.sqrt (C * δ m) * D) atTop (𝓝 0) := by
    have h := hSqrtLim.mul (tendsto_const_nhds (x := D))
    simpa only [zero_mul] using h
  have hSqrt2Lim : Tendsto
      (fun m => Real.sqrt (Real.sqrt (C * δ m) * D))
      atTop (𝓝 0) := by
    have h := Real.continuous_sqrt.continuousAt.tendsto.comp hRate2Lim
    simpa only [Real.sqrt_zero] using h
  have hValueBound (m : ℕ) :
      ‖(p m).1 - v‖ ≤ Real.sqrt (C * δ m) := by
    have hPos : 0 ≤ C * δ m := mul_nonneg hC (hδPos m).le
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hPos]
    exact hValueSq m
  have hNormalBound (m : ℕ) :
      ‖(p m).2 - w‖ ≤
        Real.sqrt (Real.sqrt (C * δ m) * D) := by
    have hPos :
        0 ≤ Real.sqrt (C * δ m) * D :=
      mul_nonneg (Real.sqrt_nonneg _) hD
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hPos]
    exact hNormalSq m
  have hValueNorm : Tendsto (fun m => ‖(p m).1 - v‖)
      atTop (𝓝 0) :=
    squeeze_zero'
      (Eventually.of_forall (fun m => norm_nonneg ((p m).1 - v)))
      (Eventually.of_forall hValueBound) hSqrtLim
  have hNormalNorm : Tendsto (fun m => ‖(p m).2 - w‖)
      atTop (𝓝 0) :=
    squeeze_zero'
      (Eventually.of_forall (fun m => norm_nonneg ((p m).2 - w)))
      (Eventually.of_forall hNormalBound) hSqrt2Lim
  have hValue : Tendsto (fun m => (p m).1) atTop (𝓝 v) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr hValueNorm
  have hNormal : Tendsto (fun m => (p m).2) atTop (𝓝 w) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr hNormalNorm
  have hPairs : Tendsto p atTop (𝓝 (v, w)) :=
    hValue.prodMk_nhds hNormal
  exact mem_closure_of_tendsto hPairs
    (Eventually.of_forall hp)

end ArithCoh.Archimedean.WentworthGraphClosure
end
