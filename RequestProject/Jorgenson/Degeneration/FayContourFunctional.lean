module

public import RequestProject.Jorgenson.Surface.HolAtlasSurface
public import RequestProject.Jorgenson.Degeneration.SurfaceDifferentials
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-! # Contour integration of the fixed exterior kernel

The angular weight includes the pole-circle derivative. Integration is an actual
bounded linear functional on the Banach space of bounded continuous angular
functions; applying it to covector coefficients therefore preserves holomorphy.
-/

@[expose] public noncomputable section

open scoped BoundedContinuousFunction
open MeasureTheory

namespace ArithCoh.Jorgenson.Degeneration.Fay

abbrev AngularFunctions := ℝ →ᵇ ℂ

def weightedIntegral (m f : AngularFunctions) : ℂ :=
  ∫ t in (0 : ℝ)..(2 * Real.pi), m t * f t

theorem weightedIntegral_bound (m f : AngularFunctions) :
    ‖weightedIntegral m f‖ ≤ (2 * Real.pi * ‖m‖) * ‖f‖ := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := 2 * Real.pi) (C := ‖m‖ * ‖f‖)
    (fun t _ => (norm_mul_le (m t) (f t)).trans
      (mul_le_mul (m.norm_coe_le_norm t) (f.norm_coe_le_norm t)
        (norm_nonneg _) (norm_nonneg _)))
  simpa [weightedIntegral, abs_of_nonneg Real.pi_pos.le, mul_assoc, mul_left_comm,
    mul_comm] using h

def weightedIntegralLinear (m : AngularFunctions) : AngularFunctions →ₗ[ℂ] ℂ where
  toFun := weightedIntegral m
  map_add' f g := by
    have hf : IntervalIntegrable (fun t => m t * f t) volume 0 (2 * Real.pi) :=
      (m.continuous.mul f.continuous).intervalIntegrable _ _
    have hg : IntervalIntegrable (fun t => m t * g t) volume 0 (2 * Real.pi) :=
      (m.continuous.mul g.continuous).intervalIntegrable _ _
    simp only [weightedIntegral, BoundedContinuousFunction.coe_add, Pi.add_apply, mul_add]
    exact intervalIntegral.integral_add hf hg
  map_smul' c f := by
    simp only [weightedIntegral, BoundedContinuousFunction.coe_smul,
      smul_eq_mul, RingHom.id_apply]
    simp_rw [← mul_assoc, mul_comm (m _) c, mul_assoc]
    exact intervalIntegral.integral_const_mul c _

def weightedIntegralCLM (m : AngularFunctions) : AngularFunctions →L[ℂ] ℂ :=
  (weightedIntegralLinear m).mkContinuous (2 * Real.pi * ‖m‖)
    (weightedIntegral_bound m)

@[simp] theorem weightedIntegralCLM_apply (m f : AngularFunctions) :
    weightedIntegralCLM m f = ∫ t in (0 : ℝ)..(2 * Real.pi), m t * f t := rfl

theorem weightedIntegralCLM_norm (m : AngularFunctions) :
    ‖weightedIntegralCLM m‖ ≤ 2 * Real.pi * ‖m‖ := by
  apply LinearMap.mkContinuous_norm_le
  positivity

end ArithCoh.Jorgenson.Degeneration.Fay
