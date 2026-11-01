module

public import RequestProject.Jorgenson.Degeneration.FayPrincipalCoefficients

/-! # Cauchy coefficients commute with bounded contour functionals

Banach-valued Cauchy integration justifies taking exterior Taylor coefficients
after integrating the fixed kernel over its pole circle. Evaluation at an
angular parameter is another instance of the same proved identity.
-/

@[expose] public noncomputable section

open Set Topology Complex
open scoped BoundedContinuousFunction

namespace ArithCoh.Jorgenson.Degeneration.Fay

universe u v
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {F : Type v} [NormedAddCommGroup F] [NormedSpace ℂ F]

def vectorCircleCoefficient (f : ℂ → E) (ρ : ℝ) (n : ℕ) : E :=
  (2 * Real.pi * I : ℂ)⁻¹ • ∮ z in C(0, ρ), (z ^ (n + 1))⁻¹ • f z

@[simp] theorem vectorCircleCoefficient_scalar (f : ℂ → ℂ) (ρ : ℝ) (n : ℕ) :
    vectorCircleCoefficient f ρ n = circleCoefficient f ρ n := by
  unfold vectorCircleCoefficient circleCoefficient
  congr 1
  congr 1
  funext z
  simp [div_eq_mul_inv, mul_comm]

theorem vectorCircleCoefficient_map [CompleteSpace E] [CompleteSpace F] (L : E →L[ℂ] F) (f : ℂ → E)
    (ρ : ℝ) (hρ : 0 < ρ) (hf : ContinuousOn f (Metric.sphere 0 ρ)) (n : ℕ) :
    vectorCircleCoefficient (fun z => L (f z)) ρ n = L (vectorCircleCoefficient f ρ n) := by
  have hn (z : ℂ) (hz : z ∈ Metric.sphere (0 : ℂ) ρ) : z ≠ 0 := by
    apply norm_ne_zero_iff.mp
    have he : ‖z‖ = ρ := by simpa [Metric.mem_sphere, dist_zero_right] using hz
    rw [he]
    exact hρ.ne'
  have hc : ContinuousOn (fun z : ℂ => (z ^ (n + 1))⁻¹ • f z) (Metric.sphere 0 ρ) :=
    (((continuousOn_id.pow (n + 1)).inv₀ (fun z hz => pow_ne_zero _ (hn z hz))).smul hf)
  have hi := (hc.circleIntegrable hρ.le).out
  unfold vectorCircleCoefficient circleIntegral
  rw [L.map_smul]
  congr 1
  dsimp only
  simp_rw [← L.map_smul]
  exact L.intervalIntegral_comp_comm hi

theorem vectorCircleCoefficient_eval (f : ℂ → AngularFunctions)
    (ρ : ℝ) (hρ : 0 < ρ) (hf : ContinuousOn f (Metric.sphere 0 ρ)) (n : ℕ) (t : ℝ) :
    vectorCircleCoefficient f ρ n t = circleCoefficient (fun z => f z t) ρ n := by
  have h := vectorCircleCoefficient_map (BoundedContinuousFunction.evalCLM ℂ t) f ρ hρ hf n
  simpa only [vectorCircleCoefficient_scalar] using h.symm

end ArithCoh.Jorgenson.Degeneration.Fay
