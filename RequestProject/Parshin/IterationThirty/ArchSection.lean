import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic

/-! A double zero in an actual local norm profile and continuity of its unit
produce the archimedean asymptotic. The profile's identification with primitive
chi18 in a Hodge trivialization is not assumed to have been constructed. -/
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.IterationThirty
open Filter

/-- The squared local parameter times a continuous positive metric unit. -/
def doubleZeroNorm (unit : ℝ → ℝ) (s : ℝ) : ℝ := unit s*s^2

theorem doubleZero_scaled (unit : ℝ → ℝ) {N : ℝ} (hN : N≠0) :
    N^2*doubleZeroNorm unit N⁻¹=unit N⁻¹ := by
  unfold doubleZeroNorm
  field_simp

/-- This is convergence to a positive coefficient, stronger than an O(1)
logarithmic remainder. No final arithmetic height estimate is an input. -/
theorem doubleZero_scaled_limit {unit : ℝ → ℝ} (hc : ContinuousAt unit 0)
    (N : ℕ → ℝ) (hN : ∀ n,N n≠0) (ht : Tendsto N atTop atTop) :
    Tendsto (fun n => (N n)^2*doubleZeroNorm unit (N n)⁻¹)
      atTop (nhds (unit 0)) := by
  have hi : Tendsto (fun n => (N n)⁻¹) atTop (nhds (0:ℝ)) :=
    tendsto_inv_atTop_zero.comp ht
  have hu := hc.tendsto.comp hi
  simpa only [doubleZero_scaled unit (hN _)] using hu

theorem doubleZero_log (unit : ℝ → ℝ) {N : ℝ} (hN : 0<N)
    (hu : 0<unit N⁻¹) :
    Real.log (doubleZeroNorm unit N⁻¹)+2*Real.log N=Real.log (unit N⁻¹) := by
  rw [doubleZeroNorm,Real.log_mul hu.ne' (pow_ne_zero 2 (inv_ne_zero hN.ne')),
    Real.log_pow,Real.log_inv]
  ring

/-- The corrected logarithm has an actual finite limit when the metric unit
extends positively to the smooth limiting point. -/
theorem doubleZero_log_limit {unit : ℝ → ℝ} (hc : ContinuousAt unit 0)
    (hp : 0<unit 0) (N : ℕ → ℝ) (hN : ∀ n,0<N n)
    (hu : ∀ n,0<unit (N n)⁻¹) (ht : Tendsto N atTop atTop) :
    Tendsto (fun n => Real.log (doubleZeroNorm unit (N n)⁻¹)+2*Real.log (N n))
      atTop (nhds (Real.log (unit 0))) := by
  have hi : Tendsto (fun n => (N n)⁻¹) atTop (nhds (0:ℝ)) :=
    tendsto_inv_atTop_zero.comp ht
  have hl := (Real.continuousAt_log hp.ne').tendsto.comp (hc.tendsto.comp hi)
  simpa only [doubleZero_log unit (hN _) (hu _)] using hl

end ArithCoh.Parshin.IterationThirty
