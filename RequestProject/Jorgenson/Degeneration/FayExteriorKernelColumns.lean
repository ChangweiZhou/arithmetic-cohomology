module

public import RequestProject.Jorgenson.Degeneration.FayVectorCauchy

/-! # Cauchy columns adapted to the actual exterior differential

Taylor extraction in the exterior variable is performed first, followed by
pole-variable extraction. This order directly matches contour integration of
the Banach-valued fixed kernel and uses the same proved infinite-operator theory.
-/

@[expose] public noncomputable section

open Set Topology

namespace ArithCoh.Jorgenson.Degeneration.Fay

def exteriorKernelCoefficient (H : Fin 2 → Fin 2 → ℂ → ℂ → ℂ) (ρ : ℝ)
    (j : Fin 2) (n : ℕ) (i : CoeffIndex) : ℂ :=
  circleCoefficient (fun w => circleCoefficient (fun z => H i.1 j z w) 1 i.2) ρ (n + 1)

theorem exteriorKernelCoefficient_norm (H : Fin 2 → Fin 2 → ℂ → ℂ → ℂ)
    {ρ M : ℝ} (hρ : 0 < ρ)
    (hH : ∀ i j z, z ∈ Metric.sphere (0 : ℂ) 1 →
      ∀ w ∈ Metric.sphere (0 : ℂ) ρ, ‖H i j z w‖ ≤ M)
    (j : Fin 2) (n : ℕ) (i : CoeffIndex) :
    ‖exteriorKernelCoefficient H ρ j n i‖ ≤ M / ρ ^ (n + 1) := by
  apply circleCoefficient_norm _ hρ
  intro w hw
  simpa only [one_pow, div_one] using
    circleCoefficient_norm (fun z => H i.1 j z w) (by norm_num : (0 : ℝ) < 1)
      (fun z hz => hH i.1 j z hz w hw) i.2

def KernelColumns.ofExteriorCauchyKernel (H : Fin 2 → Fin 2 → ℂ → ℂ → ℂ)
    (ρ M : ℝ) (hρ : 0 < ρ) (hM : 0 ≤ M)
    (hH : ∀ i j z, z ∈ Metric.sphere (0 : ℂ) 1 →
      ∀ w ∈ Metric.sphere (0 : ℂ) ρ, ‖H i j z w‖ ≤ M) : KernelColumns where
  value := exteriorKernelCoefficient H ρ
  C := M / ρ
  R := ρ⁻¹
  nonneg_C := div_nonneg hM hρ.le
  nonneg_R := inv_nonneg.mpr hρ.le
  bound j n i := by
    have h := exteriorKernelCoefficient_norm H hρ hH j n i
    have he : M / ρ ^ (n + 1) = (M / ρ) * (ρ⁻¹) ^ n := by
      rw [pow_succ, inv_pow]
      field_simp [hρ.ne']
    rwa [he] at h

/-- This is the actual exterior Taylor coefficient of the integrated
regular kernel, expressed by the same fixed double-Cauchy columns. -/
theorem regularContour_circleCoefficient (H : Fin 2 → Fin 2 → ℂ → ℂ → ℂ)
    (h : Fin 2 → Fin 2 → ℂ → AngularFunctions) (a : CoeffSpace)
    (τ : ℂ) (ρ : ℝ) (hρ : 0 < ρ) (hτ : ‖τ‖ < ρ)
    (hh : ∀ i j z t, H i j z (circleMap 0 ρ t) = h i j z t)
    (hc : ∀ i j, ContinuousOn (h i j) (Metric.sphere 0 1))
    (i j : Fin 2) (k : ℕ) :
    circleCoefficient (fun z => weightedIntegralCLM (angularWeight a j τ hρ hτ) (h i j z)) 1 k =
      ∑' n, τ ^ (n + 1) * a (j, n) * exteriorKernelCoefficient H ρ j n (i, k) := by
  rw [← vectorCircleCoefficient_scalar]
  rw [vectorCircleCoefficient_map _ _ 1 (by norm_num) (hc i j)]
  have he : weightedIntegralCLM (angularWeight a j τ hρ hτ) (vectorCircleCoefficient (h i j) 1 k) =
      weightedIntegralCLM (vectorCircleCoefficient (h i j) 1 k) (angularWeight a j τ hρ hτ) := by
    apply intervalIntegral.integral_congr
    intro t ht
    exact mul_comm _ _
  rw [he]
  apply weightedIntegral_angularWeight (fun w => circleCoefficient (fun z => H i j z w) 1 k)
    (vectorCircleCoefficient (h i j) 1 k) a j τ ρ hρ hτ
  intro t
  rw [vectorCircleCoefficient_eval _ 1 (by norm_num) (hc i j)]
  congr 1
  funext z
  exact hh i j z t

end ArithCoh.Jorgenson.Degeneration.Fay
