module
public import RequestProject.Jorgenson.Degeneration.SpinRadialHeatBoundedRepresentative
public import Mathlib.Analysis.InnerProductSpace.Dual

/-! # Uniform pointwise basis-square bound for the actual original heat -/
@[expose] public noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace ArithCoh.Jorgenson.Degeneration.Spin

variable (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℤ) {t : ℝ} (ht : 0 < t)

def radialModeHeatPointFunctional (x : ℝ) : RadialL2 →L[ℂ] ℂ :=
  (BoundedContinuousFunction.evalCLM ℂ x).comp (radialModeHeatToBounded ℓ hℓ n ht)

theorem radialModeHeatPointFunctional_norm (x : ℝ) :
    ‖radialModeHeatPointFunctional ℓ hℓ n ht x‖ ≤
      Real.sqrt (6 + 4 * (Real.exp (-1) / t)) := by
  refine (radialModeHeatPointFunctional ℓ hℓ n ht x).opNorm_le_bound (Real.sqrt_nonneg _) ?_
  intro u
  change ‖radialModeHeatBounded ℓ hℓ n ht u x‖ ≤ _
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (by positivity : 0 ≤ 6 + 4 * (Real.exp (-1) / t))]
  exact radialModeHeatBounded_point_sq ℓ hℓ n ht u x

def radialModeHeatPointRiesz (x : ℝ) : RadialL2 :=
  (InnerProductSpace.toDual ℂ ↥RadialL2).symm (radialModeHeatPointFunctional ℓ hℓ n ht x)

theorem radialModeHeatPointRiesz_inner (x : ℝ) (u : RadialL2) :
    ⟪radialModeHeatPointRiesz ℓ hℓ n ht x,u⟫_ℂ = radialModeHeatBounded ℓ hℓ n ht u x :=
  InnerProductSpace.toDual_symm_apply

theorem radialModeHeatPointRiesz_norm_sq (x : ℝ) :
    ‖radialModeHeatPointRiesz ℓ hℓ n ht x‖ ^ 2 ≤ 6 + 4 * (Real.exp (-1) / t) := by
  have hn := (InnerProductSpace.toDual ℂ ↥RadialL2).symm.norm_map
    (radialModeHeatPointFunctional ℓ hℓ n ht x)
  have hb := (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr
    (radialModeHeatPointFunctional_norm ℓ hℓ n ht x)
  rw [Real.sq_sqrt (by positivity : 0 ≤ 6 + 4 * (Real.exp (-1) / t))] at hb
  simpa only [radialModeHeatPointRiesz,hn] using hb

theorem radialModeHeatBounded_point_hasSum {ι : Type*}
    (b : HilbertBasis ι ℂ RadialL2) (x : ℝ) :
    HasSum (fun i => ‖radialModeHeatBounded ℓ hℓ n ht (b i) x‖ ^ 2)
      (‖radialModeHeatPointRiesz ℓ hℓ n ht x‖ ^ 2) := by
  simpa only [radialModeHeatPointRiesz_inner] using
    ArithCoh.Archimedean.complexHilbertBasis_hasSum_inner_norm_sq b
      (radialModeHeatPointRiesz ℓ hℓ n ht x)

theorem radialModeHeatBounded_point_sum_le {ι : Type*}
    (b : HilbertBasis ι ℂ RadialL2) (s : Finset ι) (x : ℝ) :
    (∑ i ∈ s, ‖radialModeHeatBounded ℓ hℓ n ht (b i) x‖ ^ 2) ≤
      6 + 4 * (Real.exp (-1) / t) := by
  have hs := radialModeHeatBounded_point_hasSum ℓ hℓ n ht b x
  have hh := hs.summable.sum_le_tsum s (fun i _ => sq_nonneg ‖radialModeHeatBounded ℓ hℓ n ht (b i) x‖)
  rw [hs.tsum_eq] at hh
  exact hh.trans (radialModeHeatPointRiesz_norm_sq ℓ hℓ n ht x)

end ArithCoh.Jorgenson.Degeneration.Spin
