module

public import RequestProject.Jorgenson.Degeneration.FayExteriorKernelColumns
public import RequestProject.Jorgenson.Degeneration.FayRegularReconstruction

/-! # The actual regular-kernel sewing identity

The regular contour corrections have the actual infinite operator's Taylor
coefficients. The Neumann solution therefore forces equality of holomorphic
functions, with no function-level sewing identity assumed.
-/

@[expose] public noncomputable section

open Set Topology Complex

namespace ArithCoh.Jorgenson.Degeneration.Fay

theorem circleCoefficient_add (f g : ℂ → ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (hf : DifferentiableOn ℂ f (Metric.closedBall 0 ρ))
    (hg : DifferentiableOn ℂ g (Metric.closedBall 0 ρ)) (n : ℕ) :
    circleCoefficient (fun z => f z + g z) ρ n =
      circleCoefficient f ρ n + circleCoefficient g ρ n := by
  have hpf := hf.hasFPowerSeriesOnBall (R := ⟨ρ, hρ.le⟩) hρ
  have hpg := hg.hasFPowerSeriesOnBall (R := ⟨ρ, hρ.le⟩) hρ
  have h := circleCoefficient_eq_series ρ hρ (hf.add hg)
    (hpf.hasFPowerSeriesAt.add hpg.hasFPowerSeriesAt) n
  rw [circleCoefficient_eq_cauchySeries f ρ hρ.le,
    circleCoefficient_eq_cauchySeries g ρ hρ.le]
  exact h

theorem KernelColumns.branchSeries_summable (K : KernelColumns) (a : CoeffSpace) (τ : ℂ)
    (hτ : K.R * ‖τ‖ < 1) (j : Fin 2) (i : CoeffIndex) :
    Summable (fun n => τ ^ (n + 1) * a (j, n) * K.value j n i) := by
  have hs := (summable_geometric_of_lt_one (mul_nonneg K.nonneg_R (norm_nonneg τ)) hτ).mul_left
    (‖a‖ * K.C * ‖τ‖)
  apply hs.of_norm_bounded
  intro n
  simp only [norm_mul, norm_pow]
  calc
    _ ≤ (‖τ‖ ^ (n + 1) * ‖a‖) * (K.C * K.R ^ n) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (a.norm_coe_le_norm (j, n)) (by positivity))
        (K.bound j n i) (norm_nonneg _) (by positivity)
    _ = _ := by rw [pow_succ, mul_pow]; ring

def regularKernelTail (f₀ : Fin 2 → ℂ → ℂ) (h : Fin 2 → Fin 2 → ℂ → AngularFunctions)
    (a : CoeffSpace) (τ : ℂ) (ρ : ℝ) (hρ : 0 < ρ) (hτ : ‖τ‖ < ρ) (i : Fin 2) (z : ℂ) : ℂ :=
  f₀ i z + (weightedIntegralCLM (angularWeight a 0 τ hρ hτ) (h i 0 z) +
    weightedIntegralCLM (angularWeight a 1 τ hρ hτ) (h i 1 z))

theorem regularKernelTail_holomorphic (f₀ : Fin 2 → ℂ → ℂ)
    (h : Fin 2 → Fin 2 → ℂ → AngularFunctions) (a : CoeffSpace)
    (τ : ℂ) (ρ : ℝ) (hρ : 0 < ρ) (hτ : ‖τ‖ < ρ)
    (hf₀ : ∀ i, DifferentiableOn ℂ (f₀ i) (Metric.closedBall 0 1))
    (hh : ∀ i j, DifferentiableOn ℂ (h i j) (Metric.closedBall 0 1)) (i : Fin 2) :
    DifferentiableOn ℂ (regularKernelTail f₀ h a τ ρ hρ hτ i) (Metric.closedBall 0 1) :=
  (hf₀ i).add (((weightedIntegralCLM (angularWeight a 0 τ hρ hτ)).differentiable.comp_differentiableOn
    (hh i 0)).add ((weightedIntegralCLM (angularWeight a 1 τ hρ hτ)).differentiable.comp_differentiableOn
    (hh i 1)))

theorem regularKernelTail_coefficients (H : Fin 2 → Fin 2 → ℂ → ℂ → ℂ)
    (h : Fin 2 → Fin 2 → ℂ → AngularFunctions) (f₀ : Fin 2 → ℂ → ℂ)
    (K : KernelColumns) (a₀ a : CoeffSpace) (τ : ℂ) (ρ : ℝ) (hρ : 0 < ρ) (hτ : ‖τ‖ < ρ)
    (hR : K.R * ‖τ‖ < 1)
    (hK : ∀ j n i, K.value j n i = exteriorKernelCoefficient H ρ j n i)
    (hH : ∀ i j z t, H i j z (circleMap 0 ρ t) = h i j z t)
    (hh : ∀ i j, DifferentiableOn ℂ (h i j) (Metric.closedBall 0 1))
    (hf₀ : ∀ i, DifferentiableOn ℂ (f₀ i) (Metric.closedBall 0 1))
    (hc₀ : ∀ i n, circleCoefficient (f₀ i) 1 n = a₀ (i, n)) (i : Fin 2) (n : ℕ) :
    circleCoefficient (regularKernelTail f₀ h a τ ρ hρ hτ i) 1 n =
      a₀ (i, n) + K.sewingOperator τ a (i, n) := by
  have hd (j : Fin 2) := (weightedIntegralCLM (angularWeight a j τ hρ hτ)).differentiable.comp_differentiableOn (hh i j)
  have hc := fun i j => ((hh i j).continuousOn.mono Metric.sphere_subset_closedBall)
  unfold regularKernelTail
  rw [circleCoefficient_add (f₀ i)
      (fun z => weightedIntegralCLM (angularWeight a 0 τ hρ hτ) (h i 0 z) +
        weightedIntegralCLM (angularWeight a 1 τ hρ hτ) (h i 1 z))
      1 (by norm_num) (hf₀ i) ((hd 0).add (hd 1)),
    circleCoefficient_add
      (fun z => weightedIntegralCLM (angularWeight a 0 τ hρ hτ) (h i 0 z))
      (fun z => weightedIntegralCLM (angularWeight a 1 τ hρ hτ) (h i 1 z))
      1 (by norm_num) (hd 0) (hd 1), hc₀ i n,
    regularContour_circleCoefficient H h a τ ρ hρ hτ hH hc i 0 n,
    regularContour_circleCoefficient H h a τ ρ hρ hτ hH hc i 1 n,
    K.sewingOperator_apply τ hR]
  simp_rw [← hK]
  congr 1
  rw [← (K.branchSeries_summable a τ hR 0 (i, n)).tsum_add
    (K.branchSeries_summable a τ hR 1 (i, n))]
  apply tsum_congr
  intro k
  ring

theorem solved_regularKernelTail (H : Fin 2 → Fin 2 → ℂ → ℂ → ℂ)
    (h : Fin 2 → Fin 2 → ℂ → AngularFunctions) (f₀ : Fin 2 → ℂ → ℂ)
    (K : KernelColumns) (a₀ : CoeffSpace) (τ : ℂ) (ρ : ℝ) (hρ : 0 < ρ) (hτ : ‖τ‖ < ρ)
    (hsolve : K.admissible τ)
    (hK : ∀ j n i, K.value j n i = exteriorKernelCoefficient H ρ j n i)
    (hH : ∀ i j z t, H i j z (circleMap 0 ρ t) = h i j z t)
    (hh : ∀ i j, DifferentiableOn ℂ (h i j) (Metric.closedBall 0 1))
    (hf₀ : ∀ i, DifferentiableOn ℂ (f₀ i) (Metric.closedBall 0 1))
    (hc₀ : ∀ i n, circleCoefficient (f₀ i) 1 n = a₀ (i, n))
    (i : Fin 2) {z : ℂ} (hz : ‖z‖ < 1) :
    regularKernelTail f₀ h (K.solvedCoefficients a₀ τ) τ ρ hρ hτ i z =
      coefficientFunction (K.solvedCoefficients a₀ τ) i z := by
  apply solvedRegularFunction_eq K a₀ τ hsolve i _
    (regularKernelTail_holomorphic f₀ h _ τ ρ hρ hτ hf₀ hh i) _ hz
  intro n
  exact regularKernelTail_coefficients H h f₀ K a₀ _ τ ρ hρ hτ
    (by linarith [hsolve.1]) hK hH hh hf₀ hc₀ i n

end ArithCoh.Jorgenson.Degeneration.Fay
